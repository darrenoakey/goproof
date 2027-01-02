// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/Source.scala.
package frontend

import (
	"io"
	"os"
	"path/filepath"
	"strings"

	"gobra-direct/frontend/sourcebase"
	"gobra-direct/reporting"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

type PackageInfo = sourcebase.PackageInfo

type Source interface {
	Name() string
	SourceContent() string
}

type StringSource struct {
	Content    string
	SourceName string
}

func (s StringSource) Name() string { return s.SourceName }

type FileSource struct {
	Filename string
}

func (s FileSource) Name() string { return s.Filename }

type FromFileSource struct {
	Path    *rt.Path
	Content string
	Builtin bool
}

func (s FromFileSource) Name() string { return s.Path.String() }
func (s FromFileSource) ShortName() string {
	return sourcebase.DropCurrentPath(s.Name())
}
func (s FromFileSource) Reader() io.Reader { return strings.NewReader(s.Content) }

// OpenFromFileSource mirrors FromFileSource.apply's Files.newInputStream and
// strict UTF-8 BufferedSource for the default file system.
func OpenFromFileSource(path *rt.Path, builtin bool) FromFileSource {
	if !isDefaultPath(path) {
		// The native Path API does not yet expose a general provider stream.
		// JarResource.AsSource handles the bundled resource provider separately.
		return FromFileSource{path, path.ReadString(), builtin}
	}
	resource := NewFileResource(path, builtin)
	stream := resource.AsStream()
	// A directly constructed Scala BufferedSource has no close callback.
	// Keep the existing native physical file close guard instead of leaking it.
	defer stream.Close()
	return FromFileSource{path, rt.ReadAllUTF8Strict(stream), builtin}
}
func UseFromFileSourceAsFile[T any](s FromFileSource, fn func(string) T) T {
	// Use only the basename as a suffix; a source can have an absolute path.
	file, err := os.CreateTemp("", "kiama*-"+filepath.Base(s.Name()))
	if err != nil {
		panic(err)
	}
	name := file.Name()
	_, writeErr := file.WriteString(s.Content)
	closeErr := file.Close()
	if writeErr != nil {
		panic(writeErr)
	}
	if closeErr != nil {
		panic(closeErr)
	}
	result := fn(name)
	if err := os.Remove(name); err != nil && !os.IsNotExist(err) {
		panic(err)
	}
	return result
}

// UniquePath is projectRoot.relativize(path), or path if relativize throws an IllegalArgumentException. That includes
// the ProviderMismatchException for a path of the bundled resources.
func UniquePath(path *rt.Path, projectRoot string) string {
	root := rt.NewPath(projectRoot)
	if !isDefaultPath(path) || path.IsAbsolute() != root.IsAbsolute() {
		return path.String()
	}
	if root.Equals(path) {
		return ""
	}
	if root.String() == "" {
		// UnixPath.relativize returns the child unchanged for an empty base.
		return path.String()
	}
	// UnixPath.relativize normalizes dot components before comparing names.
	// Path.Normalize is lexical and performs no filesystem access.
	names := func(p *rt.Path) []string {
		path := strings.TrimPrefix(p.Normalize().String(), "/")
		if path == "" {
			return nil
		}
		return strings.Split(path, "/")
	}
	baseNames, childNames := names(root), names(path)
	i := 0
	for i < len(baseNames) && i < len(childNames) && baseNames[i] == childNames[i] {
		i++
	}
	for _, n := range baseNames[i:] {
		if n == ".." || n == "." {
			// A remaining dot component in the base prevents relativization.
			// Source.uniquePath catches IllegalArgumentException and keeps path.
			return path.String()
		}
	}
	var relative []string
	for range baseNames[i:] {
		relative = append(relative, "..")
	}
	relative = append(relative, childNames[i:]...)
	return strings.Join(relative, "/")
}

type TransformableSource struct{ Source Source }

func (s TransformableSource) TransformContent(newContent string) Source {
	switch src := s.Source.(type) {
	case StringSource:
		return StringSource{newContent, src.Name()}
	case *StringSource:
		return StringSource{newContent, src.Name()}
	case FileSource, *FileSource:
		return FromFileSource{rt.NewPath(s.Source.Name()), newContent, false}
	case FromFileSource:
		return FromFileSource{src.Path, newContent, src.Builtin}
	case *FromFileSource:
		return FromFileSource{src.Path, newContent, src.Builtin}
	default:
		panic(util.NewLogicException("Logic error: encountered unknown source " + src.Name()))
	}
}
func (s TransformableSource) ToPath() *rt.Path {
	switch src := s.Source.(type) {
	case FileSource, *FileSource:
		return rt.NewPath(s.Source.Name())
	case FromFileSource:
		return src.Path
	case *FromFileSource:
		return src.Path
	case StringSource, *StringSource:
		// The pinned source uses ??? for StringSource.toPath.
		panic(rt.NewNotImplementedError("an implementation is missing"))
	default:
		panic(rt.NewMatchError(src))
	}
}
func (s TransformableSource) Contains(position *vpr.SourcePosition) bool {
	p, file := s.ToPath(), position.File()
	if p == nil {
		panic(rt.NewThrowableOf("java.lang.NullPointerException", ""))
	}
	// Files.isSameFile dispatches on the first path's provider.
	if !isDefaultPath(p) {
		return p.ZipPathIsSameFile(file)
	}
	// UnixFileSystemProvider.isSameFile first compares the paths, even when
	// neither path names an existing file.
	if p.Equals(file) {
		return true
	}
	if file == nil {
		panic(rt.NewThrowableOf("java.lang.NullPointerException", ""))
	}
	if !isDefaultPath(file) {
		return false
	}
	a, err := os.Stat(NewFileResource(p, false).nativePath())
	if err != nil {
		panic(newFileResourceIOException(p, err))
	}
	b, err := os.Stat(NewFileResource(file, false).nativePath())
	if err != nil {
		panic(newFileResourceIOException(file, err))
	}
	return os.SameFile(a, b)
}

// isDefaultPath tells whether path belongs to the default file system.
func isDefaultPath(path *rt.Path) bool { return path.Equals(rt.NewPath(path.String())) }

func GetPackageInfo(src Source, projectRoot string) ([]*reporting.ParserError, *PackageInfo) {
	isBuiltIn := false
	switch file := src.(type) {
	case FromFileSource:
		isBuiltIn = file.Builtin
	case *FromFileSource:
		isBuiltIn = file.Builtin
	}
	pkgName, ok := GetPackageClause(src)
	if !ok {
		pos := vpr.SourcePositionObj.Apply((TransformableSource{src}).ToPath(), 1, 1)
		return []*reporting.ParserError{reporting.NewParserError("Missing package clause", pos)}, nil
	}
	pkgPath := UniquePath((TransformableSource{src}).ToPath().ToAbsolutePath().GetParent(), projectRoot)
	return nil, sourcebase.NewPackageInfo(pkgPath, pkgName, isBuiltIn)
}

func GetPackageInfoOrCrash(src Source, projectRoot string) *PackageInfo {
	errs, info := GetPackageInfo(src, projectRoot)
	if errs == nil {
		return info
	}
	formatted := make([]string, len(errs))
	for i, e := range errs {
		formatted[i] = e.FormattedMessage()
	}
	panic(util.NewLogicException("Logic error: Creating package info failed: " + strings.Join(formatted, ", ")))
}

func (s StringSource) SourceContent() string { return s.Content }
func (s FileSource) SourceContent() string {
	// Kiama FileSource.content uses Source.fromFile, not Gobra's FromFileSource.apply.
	return rt.NewPath(s.Filename).ReadString()
}
func (s FromFileSource) SourceContent() string { return s.Content }
