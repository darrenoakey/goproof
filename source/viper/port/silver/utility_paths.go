// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/utility/Paths.scala

package silver

import (
	"net/url"
	"os"
	"regexp"
	"strings"

	"gobra-direct/viper/rt"
)

// PathsT is the object Paths: a collection of utility methods for dealing with paths and environment variables.
type PathsT struct {
	openFileSystems []*rt.ZipFileSystem
}

var Paths = newPathsT()

// pathsEnvVarPattern is the pattern `\$\{([^\}]+)\}` used by resolveEnvVars.
var pathsEnvVarPattern = regexp.MustCompile(`\$\{([^\}]+)\}`)

func newPathsT() *PathsT {
	p := &PathsT{openFileSystems: []*rt.ZipFileSystem{}}
	p.addShutdownHookForOpenFileSystems()
	return p
}

// ResolveEnvVars resolves any environment variables that occur in a given string.  The syntax to mention environment
// variables is `${ENV}`.  Environment variables that have not been found are not replaced.
func (*PathsT) ResolveEnvVars(path string) string {
	res := path
	for _, m := range pathsEnvVarPattern.FindAllStringSubmatch(path, -1) {
		env := m[1]
		if envVal, ok := os.LookupEnv(env); ok {
			res = strings.ReplaceAll(res, m[0], envVal)
		}
	}
	return res
}

// PathFromResource creates a path from the given URL, which, for example, could have been
// obtained by calling java.lang.ClassLoader. The current implementation
// can handle URLs that point into the normal file system (file:...) or
// into a jar file (jar:...).
//
// Based on code taken from http://stackoverflow.com/a/15718001/491216.
//
// resource: The URL to turn into a path.
// returns: The path obtained from the URL.
func (p *PathsT) PathFromResource(resource *url.URL) *rt.Path {
	rt.Assert(resource != nil, func() string { return "Resource URL must not be null" })

	uri := resource

	switch uri.Scheme {
	case "file":
		return rt.NewPath(uri.Path)
	case "jar":
		uriStr := uri.String()
		separator := strings.Index(uriStr, "!/")
		entryName := uriStr[separator+2:]
		fileURI := uriStr[:separator]

		// 2013-05-03 Malte:
		// The following bit of code is quite nasty, but I wasn't able to get anything less
		// nasty to work reliably. There are two main problems:
		//
		// 1. It is not obvious when to close the file system, because several components of
		//    our tool chain keep references to path objects that in turn have references
		//    to their underlying file system. If these path objects are used (not all usages
		//    seem dangerous, though) after the underlying file system has been closed, an
		//    exception is thrown.
		//
		// 2. If the test suite is executed from an Sbt prompt then the shutdown hook of
		//    the runtime environment doesn't seem to fire and the file systems don't seem
		//    to be closed. Thus, if the tests are executed again without existing the
		//    Sbt prompt, FileSystemAlreadyExistsExceptions can be thrown because some
		//    file systems are still open.
		//
		// The list of open file systems (openFileSystems) unfortunately doesn't seem to
		// survive, otherwise it might have been possible to maintain a map from file URI
		// to file system and only create a new file system if there is no map entry for
		// the given file URI yet.
		//
		// I also tried to use a finalizer method instead of the shutdown hook, but the
		// finalizer also doesn't seem to be called if the Sbt prompt is not existed.

		return p.openFileSystem(fileURI, uriStr).GetPath(entryName)

	case "resource":
		uriStr := uri.String()
		rt.Assert(strings.HasPrefix(uriStr, "resource:/"), func() string { return "Resource URL should start with \"resource:/\"" })
		entryName := uriStr[9:]
		fileURI := "resource:/"

		// Only a GraalVM native image has a file system provider for this scheme. Elsewhere this throws the
		// AssertionError of openFileSystem, as on the JVM. Files bundled with Silicon do not come here, see
		// builtinDomainsContributorResource.
		return p.openFileSystem(fileURI, uriStr).GetPath(entryName)

	default:
		panic(rt.NewRuntimeException("Resource " + uri.String() + " of scheme " + uri.Scheme + " is not supported."))
	}
}

// openFileSystem is the try/catch/finally block that occurs in both the "jar" and the "resource" case.
func (p *PathsT) openFileSystem(fileURI string, uriStr string) *rt.ZipFileSystem {
	var fs *rt.ZipFileSystem

	return rt.TryCatch(func() *rt.ZipFileSystem {
		fs = rt.NewFileSystem(fileURI)
		p.openFileSystems = rt.Prepend(fs, p.openFileSystems)
		return fs
	}, func(e error) (*rt.ZipFileSystem, bool) {
		if _, ok := e.(*rt.FileSystemAlreadyExistsException); !ok {
			return nil, false
		}
		fs = rt.GetFileSystem(fileURI)
		rt.Assert(fs.IsOpen(), func() string { return "The reused file system is expected to still be open" })
		return fs, true
	}, func() {
		// As in Scala, a failure here replaces the exception that is under way.
		rt.Assert(fs != nil, func() string { return "Could not get hold of a file system for " + fileURI + " (from " + uriStr + ")" })
	})
}

// addShutdownHookForOpenFileSystems closes all open file systems stored in openFileSystems.
func (p *PathsT) addShutdownHookForOpenFileSystems() {
	rt.AddShutdownHook(rt.NewShutdownHook(func() {
		for _, fs := range p.openFileSystems {
			if fs.IsOpen() {
				fs.Close()
			}
		}
	}))
}

// Canonize is the canonize method: returns the canonical absolute path from a string.
// Example inputs: "/usr/local/Viper/backends", "./backends".
func (*PathsT) Canonize(someFileName string) *rt.Path {
	f := rt.NewPath(someFileName)
	if f.IsAbsolute() {
		return f
	}
	cwd, err := os.Getwd() // Java: System.getProperty("user.dir")
	if err != nil {
		panic(err)
	}
	return rt.NewPath(cwd, someFileName)
}

// IsInSubDirectory checks that the file `file` is in (or equal to) the directory `dir`.
// Requires that `dir` is well-defined, but `file` can be anything.
func (*PathsT) IsInSubDirectory(dir *rt.Path, file *rt.Path) bool {
	rt.Require(dir != nil, nil)
	rt.Require(dir.IsDirectory(), nil)

	return file != nil && (file.Equals(dir) || Paths.IsInSubDirectory(dir, file.GetParent()))
}
