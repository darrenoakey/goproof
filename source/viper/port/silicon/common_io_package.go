// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon-common common/src/main/scala/io/package.scala

package silicon

import (
	"strconv"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// IoPkgT is the package object of viper.silicon.common.io.
type IoPkgT struct{ _ byte }

var IoPkg = &IoPkgT{}

// ToFile writes the contents to the given file. Existing content will be overwritten.
//
// contents: The content to write.
// file: The file to which the content will be written.
func (*IoPkgT) ToFile(contents string, file *rt.Path) {
	sink := IoPkg.PrintWriter(file, true, false)

	sink.Write(contents)
	sink.Close()
}

// PrintWriter creates a java.io.PrintWriter with autoFlush enabled that writes to the given file.
// File.mkdirs() is called to ensure that the file path exists.
//
// file: Is assumed to denote a file, not a directory.
// returns: The instantiated sink.
func (*IoPkgT) PrintWriter(file *rt.Path, autoFlush bool, appendMode bool) *silver.JPrintWriter {
	pf := file.GetParent()
	if pf != nil {
		pf.MkDirs()
	}

	return silver.NewJPrintWriter(file, autoFlush, appendMode)
}

// MakeFilenameUnique returns a file name that does not exist yet, by appending a counter to the base name.
//
// file: the original file.
// targetDirectory: optional directory the unique file is placed in.
// newExtension: optional extension replacing the original one.
func (*IoPkgT) MakeFilenameUnique(file *rt.Path, targetDirectory rt.Option[*rt.Path], newExtension rt.Option[string]) *rt.Path {
	targetDirectory.Foreach(func(d *rt.Path) {
		rt.Assert(d.IsDirectory(), func() string { return "Expected a directory, but found " + rt.Str(d) })
	})

	fileStr := file.String()
	var directory string
	if d, ok := targetDirectory.Unpack(); ok {
		directory = d.String()
	} else {
		directory = ioFilenameFullPath(fileStr)
	}
	baseName := ioFilenameBaseName(fileStr)
	extension := newExtension.GetOrElse(func() string { return ioFilenameExtension(fileStr) })

	var counter int64
	uniqueBaseName := baseName
	uniqueFile := rt.NewPath(directory, uniqueBaseName+"."+extension)

	// Note: Theoretically, this loop might not terminate
	for uniqueFile.Exists() {
		counter++
		uniqueBaseName = baseName + strconv.FormatInt(counter, 10)
		uniqueFile = rt.NewPath(directory, uniqueBaseName+"."+extension)
	}

	return uniqueFile
}

// ioFilenameLastSeparator returns the index of the last path separator ('/' or '\\'), or -1.
func ioFilenameLastSeparator(f string) int {
	return max(strings.LastIndex(f, "/"), strings.LastIndex(f, "\\"))
}

// ioFilenameFullPath mirrors Apache FilenameUtils.getFullPath: the prefix up to and including the last separator.
// Without a separator, a home directory prefix ("~user") gets a trailing slash and a drive prefix ("C:") is kept.
func ioFilenameFullPath(f string) string {
	idx := ioFilenameLastSeparator(f)
	if idx < 0 {
		if strings.HasPrefix(f, "~") {
			return f + "/"
		}
		if len(f) >= 2 && f[1] == ':' && (f[0] >= 'a' && f[0] <= 'z' || f[0] >= 'A' && f[0] <= 'Z') {
			return f[:2]
		}
		return ""
	}
	return f[:idx+1]
}

// ioFilenameName mirrors Apache FilenameUtils.getName: the part after the last separator.
func ioFilenameName(f string) string {
	return f[ioFilenameLastSeparator(f)+1:]
}

// ioFilenameBaseName mirrors Apache FilenameUtils.getBaseName: the name without its extension.
func ioFilenameBaseName(f string) string {
	name := ioFilenameName(f)
	if dot := strings.LastIndex(name, "."); dot >= 0 {
		return name[:dot]
	}
	return name
}

// ioFilenameExtension mirrors Apache FilenameUtils.getExtension: the part after the last dot of the name.
func ioFilenameExtension(f string) string {
	name := ioFilenameName(f)
	if dot := strings.LastIndex(name, "."); dot >= 0 {
		return name[dot+1:]
	}
	return ""
}
