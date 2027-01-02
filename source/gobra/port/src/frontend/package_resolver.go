// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/PackageResolver.scala.
// The bundled resource discovery and JarResource are translated in
// package_resolver_builtin_resources.go.
package frontend

import (
	"errors"
	"fmt"
	"io"
	"os"
	"reflect"
	"regexp"
	"strings"
	"syscall"

	parserast "gobra-direct/ast/frontend"
	"gobra-direct/viper/rt"
)

const GobraExtension = "gobra"
const GoExtension = "go"
const InputFilePattern = `(.*\.(?:` + GobraExtension + `|` + GoExtension + `))$`
const BuiltInDirectory = "builtin"
const FileURIScheme = "file"
const JarURIScheme = "jar"

var InputFileRegex = regexp.MustCompile(InputFilePattern)
var StubDirectories = []string{"stubs"}

type AbstractImport interface {
	fmt.Stringer
	abstractImport()
}
type BuiltInImport struct{}

func (BuiltInImport) String() string  { return "BuiltInImport" }
func (BuiltInImport) abstractImport() {}

type RegularImport struct{ ImportPath string }

func (i RegularImport) String() string { return i.ImportPath }
func (RegularImport) abstractImport()  {}

type AbstractPackage interface{ abstractPackage() }
type NoPackage struct{ ImportTarget RegularImport }

func (NoPackage) abstractPackage() {}

type BuiltInPackage struct{}

func (BuiltInPackage) abstractPackage() {}

type RegularPackage struct{ ID string }

func (RegularPackage) abstractPackage() {}

type ResolveSourcesResult struct {
	Source    Source
	IsBuiltin bool
}

type ResolverConfig struct {
	ProjectRoot         string
	ModuleName          string
	IncludeDirs         []string
	OnlyFilesWithHeader bool
}

// PackageResolver holds the resources loaded once by LoadPackageResolverBuiltinResources,
// corresponding to the resource vals on the Scala singleton.
type PackageResolver struct {
	BuiltInResource InputResource
	StubResources   []InputResource
	SourceHasHeader func(Source) bool
}

func (r PackageResolver) GetAbstractPackage(imp AbstractImport, c ResolverConfig) (result AbstractPackage) {
	switch i := imp.(type) {
	case BuiltInImport:
		return BuiltInPackage{}
	case RegularImport:
		path, err := r.getLookupPath(i, c)
		if err != nil {
			return NoPackage{i}
		}
		defer func() {
			if recover() != nil {
				result = NoPackage{i}
			}
		}()
		return RegularPackage{UniquePath(path.ResourcePath(), c.ProjectRoot)}
	default:
		panic("unmatched AbstractImport")
	}
}

func (r PackageResolver) ResolveSources(target AbstractImport, c ResolverConfig) ([]ResolveSourcesResult, error) {
	files, err := r.resolve(target, c)
	if err != nil {
		return nil, err
	}
	out := make([]ResolveSourcesResult, len(files))
	for i, f := range files {
		out[i] = ResolveSourcesResult{f.AsSource(), f.Builtin()}
	}
	for _, f := range files {
		f.Close()
	}
	return out, nil
}

func (r PackageResolver) resolve(target AbstractImport, c ResolverConfig) ([]InputResource, error) {
	pkgDir, err := r.getLookupPath(target, c)
	if err != nil {
		return nil, err
	}
	sourceFiles := r.GetSourceFiles(pkgDir, false, c.OnlyFilesWithHeader)
	if _, err = checkPackageClauses(sourceFiles, target); err != nil {
		for _, f := range sourceFiles {
			f.Close()
		}
		return nil, err
	}
	return sourceFiles, nil
}

func (r PackageResolver) GetQualifier(n *parserast.PImplicitQualifiedImport, c ResolverConfig) (string, error) {
	target := RegularImport{n.ImportPath()}
	pkgDir, err := r.getLookupPath(target, c)
	if err != nil {
		return "", err
	}
	sourceFiles := r.GetSourceFiles(pkgDir, false, false)
	name, err := checkPackageClauses(sourceFiles, target)
	if err != nil {
		return "", err
	}
	for _, f := range sourceFiles {
		f.Close()
	}
	return name, nil
}

func includeResources(paths []string) []InputResource {
	resources := make([]InputResource, len(paths))
	for i, p := range paths {
		resources[i] = NewFileResource(rt.NewPath(p), false)
	}
	return resources
}
func goPathResources() []InputResource {
	paths := strings.Split(os.Getenv("GOPATH"), string(os.PathListSeparator))
	var parsedPaths []*rt.Path
	for _, p := range paths {
		if p != "" {
			parsedPaths = append(parsedPaths, rt.NewPath(p))
		}
	}
	for i, p := range parsedPaths {
		parsedPaths[i] = p.Resolve("src")
	}
	var resources []InputResource
	for _, p := range parsedPaths {
		resources = append(resources, NewFileResource(p, false))
	}
	return resources
}

func (r PackageResolver) getLookupPath(target AbstractImport, c ResolverConfig) (InputResource, error) {
	module := c.ModuleName
	if module != "" && !strings.HasSuffix(module, "/") {
		module += "/"
	}
	switch t := target.(type) {
	case BuiltInImport:
		if r.BuiltInResource == nil {
			return nil, fmt.Errorf("Loading builtin package has failed")
		}
		return r.BuiltInResource, nil
	case RegularImport:
		modulePath := strings.TrimPrefix(t.ImportPath, module)
		resources := append(includeResources(c.IncludeDirs), r.StubResources...)
		resources = append(resources, goPathResources()...)
		dirs := make([]InputResource, len(resources))
		for i, resource := range resources {
			dirs[i] = resource.Resolve(modulePath)
		}
		var selected InputResource
		for _, p := range dirs {
			if p.Exists() {
				selected = p
				break
			}
		}
		for _, p := range append(resources, dirs...) {
			if !sameInputResource(p, selected) {
				p.Close()
			}
		}
		if selected == nil {
			return nil, fmt.Errorf("No existing directory found for import path '%s'", t.ImportPath)
		}
		return selected, nil
	default:
		panic("unmatched AbstractImport")
	}
}

// Java Regex.matches tests the whole path, and Java's dot excludes these
// line terminators. The unescaped dot in the test-file pattern is upstream's.
const packageResolverJavaRegexDot = `[^\n\r\x{0085}\x{2028}\x{2029}]`

var testDataDir = regexp.MustCompile(`\A` + packageResolverJavaRegexDot + `*/testdata(?:/` + packageResolverJavaRegexDot + `*)?\z`)
var testFilesEnding = regexp.MustCompile(`\A` + packageResolverJavaRegexDot + `*_test` + packageResolverJavaRegexDot + `go\z`)

func shouldIgnoreResource(r InputResource) bool {
	path := r.ResourcePath().String()
	return testFilesEnding.MatchString(path) || testDataDir.MatchString(path)
}

func (r PackageResolver) isResourceWithHeader(resource InputResource) bool {
	if resource.Builtin() {
		return true
	}
	source := resource.AsSource()
	if r.SourceHasHeader != nil {
		return r.SourceHasHeader(source)
	}
	return Header.MatchString(source.SourceContent())
}

// A Commons FilenameUtils extension cannot start before either kind of separator.
func resourceExtension(path string) string {
	dot := strings.LastIndexByte(path, '.')
	if dot > strings.LastIndexAny(path, `/\`) {
		return path[dot+1:]
	}
	return ""
}

func (r PackageResolver) GetSourceFiles(input InputResource, recursive, onlyFilesWithHeader bool) []InputResource {
	content := []InputResource{input}
	if input.IsDir() {
		content = input.ListContent()
	}
	var result []InputResource
	for _, file := range content {
		if recursive && file.IsDir() {
			result = append(result, r.GetSourceFiles(file, recursive, onlyFilesWithHeader)...)
		} else if file.IsRegular() {
			valid := resourceExtension(file.ResourcePath().String()) == GobraExtension ||
				resourceExtension(file.ResourcePath().String()) == GoExtension
			if valid && !shouldIgnoreResource(file) && !(onlyFilesWithHeader && !file.Builtin() && !r.isResourceWithHeader(file)) {
				result = append(result, file)
			}
		}
	}
	// Close all resources that are no longer needed (Scala 259-263).
	// RESIDUAL package-resolver-close-order: Scala closes them in the iteration order of the hash set
	// dirContentOrInput.toSet + input; here they are closed in listing order, input last.
	var discarded []InputResource
	for _, f := range append(content, input) {
		if !containsResource(result, f) && !containsResource(discarded, f) {
			f.Close()
			discarded = append(discarded, f)
		}
	}
	return result
}
func checkPackageClauses(files []InputResource, target AbstractImport) (string, error) {
	if len(files) == 0 {
		return "", fmt.Errorf("No files belonging to package %s found", target)
	}
	type clause struct {
		file InputResource
		name string
	}
	var failed []InputResource
	var valid []clause
	for _, f := range files {
		if pkg, ok := GetPackageClause(f.AsSource()); ok {
			valid = append(valid, clause{f, pkg})
		} else {
			failed = append(failed, f)
		}
	}
	if len(failed) != 0 {
		names := make([]string, len(failed))
		for i, f := range failed {
			names[i] = f.String()
		}
		return "", fmt.Errorf("Parsing package clause for these files has failed: %s", strings.Join(names, ", "))
	}
	var differing []clause
	for _, c := range valid {
		if c.name != valid[0].name {
			differing = append(differing, c)
		}
	}
	if len(differing) != 0 {
		foundPackages := make([]string, len(differing))
		for i, c := range differing {
			foundPackages[i] = fmt.Sprintf("%s (%s)", c.name, c.file)
		}
		return "", fmt.Errorf("Found packages %s in %s", strings.Join(foundPackages, ", "), target)
	}
	return valid[0].name, nil
}

var pkgClauseRegex = regexp.MustCompile(`(?://` + packageResolverJavaRegexDot + `*|/\*(?:` + packageResolverJavaRegexDot + `|\n)*?\*/|package[\t\n\x0B\f\r ]+([a-zA-Z_][a-zA-Z0-9_]*))`)

func GetPackageClause(src Source) (string, bool) {
	// Scala's findAllMatchIn(...).collectFirst traverses the match iterator
	// only until the first package capture. Every alternative consumes input.
	content := src.SourceContent()
	for offset := 0; offset < len(content); {
		match := pkgClauseRegex.FindStringSubmatchIndex(content[offset:])
		if match == nil {
			break
		}
		if match[2] >= 0 {
			return content[offset+match[2]:offset+match[3]], true
		}
		offset += match[1]
	}
	return "", false
}

type InputResource interface {
	fmt.Stringer
	ResourcePath() *rt.Path
	Builtin() bool
	Resolve(string) InputResource
	Exists() bool
	IsDir() bool
	IsRegular() bool
	AsStream() io.ReadCloser
	ListContent() []InputResource
	Close()
	AsSource() Source
}

func containsResource(resources []InputResource, target InputResource) bool {
	for _, resource := range resources {
		if sameInputResource(resource, target) {
			return true
		}
	}
	return false
}

// The Scala resources are case classes; their open streams do not participate
// in equality. For JAR resources the filesystem is part of the key.
func sameInputResource(a, b InputResource) bool {
	if a == nil || b == nil {
		return a == nil && b == nil
	}
	if reflect.ValueOf(a).Comparable() && reflect.ValueOf(b).Comparable() && a == b {
		return true
	}
	switch a := a.(type) {
	case *FileResource:
		b, ok := b.(*FileResource)
		return ok && a.path.Equals(b.path) && a.builtin == b.builtin
	case *JarResource:
		b, ok := b.(*JarResource)
		return ok && a.pathString == b.pathString && a.builtin == b.builtin && a.filesystem == b.filesystem
	default:
		return false
	}
}

type FileResource struct {
	path    *rt.Path
	builtin bool
	stream  *os.File
}

func NewFileResource(path *rt.Path, builtin bool) *FileResource {
	return &FileResource{path: path, builtin: builtin}
}

func (f *FileResource) ResourcePath() *rt.Path { return f.path }
func (f *FileResource) Builtin() bool          { return f.builtin }
func (f *FileResource) String() string {
	return "FileResource(" + f.path.String() + "," + fmt.Sprint(f.builtin) + ")"
}

func (f *FileResource) Resolve(component string) InputResource {
	// Upstream FileResource.resolve intentionally does not copy builtin.
	return NewFileResource(f.path.Resolve(component), false)
}

// Java's empty path names the current directory for filesystem operations,
// but its string form and the paths of its relative children stay unchanged.
func (f *FileResource) nativePath() string {
	if path := f.path.String(); path != "" {
		return path
	}
	return "."
}

func (f *FileResource) Exists() bool {
	_, err := os.Stat(f.nativePath())
	return err == nil
}
func (f *FileResource) IsDir() bool {
	s, err := os.Stat(f.nativePath())
	return err == nil && s.IsDir()
}
func (f *FileResource) IsRegular() bool {
	s, err := os.Stat(f.nativePath())
	return err == nil && s.Mode().IsRegular()
}

// newFileResourceIOException is the IOException that Files.newInputStream and
// Files.newDirectoryStream throw for a path of the default file system. As in
// the JDK's UnixException, only EACCES, ENOENT and ELOOP are treated specially.
func newFileResourceIOException(path *rt.Path, err error) *rt.IOException {
	name, message := "java.nio.file.FileSystemException", path.String()
	var errno syscall.Errno
	if !errors.As(err, &errno) {
		return &rt.IOException{Throwable: rt.NewThrowable(name, message+": "+err.Error())}
	}
	switch errno {
	case syscall.EACCES:
		name = "java.nio.file.AccessDeniedException"
	case syscall.ENOENT:
		name = "java.nio.file.NoSuchFileException"
	default:
		reason := errno.Error()
		message += ": " + strings.ToUpper(reason[:1]) + reason[1:] // strerror spelling
		if errno == syscall.ELOOP {
			message += " or unable to access attributes of symbolic link"
		}
	}
	return &rt.IOException{Throwable: rt.NewThrowable(name, message)}
}

// newDirectoryStreamIOException is newFileResourceIOException for Files.newDirectoryStream (Scala 359-362),
// which additionally reports ENOTDIR as a NotDirectoryException, whose message is the path alone.
func newDirectoryStreamIOException(path *rt.Path, err error) *rt.IOException {
	if errors.Is(err, syscall.ENOTDIR) {
		return &rt.IOException{Throwable: rt.NewThrowable("java.nio.file.NotDirectoryException", path.String())}
	}
	return newFileResourceIOException(path, err)
}

// newDirectoryIteratorException reports a failure while a directory is read.
// Its message is the cause's toString, as for every Throwable(cause).
func newDirectoryIteratorException(cause *rt.IOException) *rt.RuntimeException {
	exception := &rt.RuntimeException{Throwable: rt.NewThrowable("java.nio.file.DirectoryIteratorException", cause.Error())}
	exception.Cause = cause
	return exception
}

func (f *FileResource) AsStream() io.ReadCloser {
	stream, err := os.Open(f.nativePath())
	if err != nil {
		panic(newFileResourceIOException(f.path, err))
	}
	f.stream = stream
	return stream
}

// ListContent is FileResource.listContent (Scala 359-362). Like the JDK's directory stream, it keeps the order in
// which the operating system returns the entries.
func (f *FileResource) ListContent() []InputResource {
	file, err := os.Open(f.nativePath())
	if err != nil {
		panic(newDirectoryStreamIOException(f.path, err))
	}
	defer file.Close()
	names, err := file.Readdirnames(-1)
	if errors.Is(err, syscall.ENOTDIR) {
		// Go notices a non-directory only here; the JDK does so when it opens the stream.
		panic(newDirectoryStreamIOException(f.path, err))
	}
	if err != nil {
		panic(newDirectoryIteratorException(newFileResourceIOException(f.path, err)))
	}
	out := make([]InputResource, len(names))
	for i, name := range names {
		out[i] = NewFileResource(f.path.Resolve(name), f.builtin)
	}
	return out
}
func (f *FileResource) Close() {
	if f.stream != nil {
		if err := f.stream.Close(); err != nil && !errors.Is(err, os.ErrClosed) {
			panic(err)
		}
		f.stream = nil
	}
}
func (f *FileResource) AsSource() Source { return OpenFromFileSource(f.path, f.builtin) }
