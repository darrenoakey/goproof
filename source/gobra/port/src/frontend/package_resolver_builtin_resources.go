// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra frontend/PackageResolver.scala, bundled resource discovery and JarResource.
package frontend

import (
	"archive/zip"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"net/url"
	"os"
	"strings"
	"sync"

	"gobra-direct/resources"
	"gobra-direct/viper/rt"
)

// ResourceFileSystem is the file system of the bundled resources. A Go binary contains its resources, as Gobra's
// jar file does, so this is the case of getBuiltInResource in which the resource URI has the scheme "jar".
type ResourceFileSystem struct {
	name string
	// jar gives the paths their file system, which is part of path equality.
	jar *rt.ZipFileSystem
	// content has the same entries. rt.Path neither lists directories nor reads files of a zip file system.
	content fs.FS
}

// bundledResources opens the resources as a zip file system, once per process: Scala reuses the file system that
// is already open for the URI.
var bundledResources = sync.OnceValue(func() *ResourceFileSystem {
	file, err := os.CreateTemp("", "gobra-resources-*.jar")
	if err != nil {
		panic(err)
	}
	// The open file system keeps its handle; the directory entry is not needed any more.
	defer os.Remove(file.Name())
	archive := zip.NewWriter(file)
	err = archive.AddFS(resources.FS)
	if closeErr := archive.Close(); err == nil {
		err = closeErr
	}
	if closeErr := file.Close(); err == nil {
		err = closeErr
	}
	if err != nil {
		panic(err)
	}
	uri := JarURIScheme + ":" + (&url.URL{Scheme: FileURIScheme, Path: file.Name()}).String()
	return &ResourceFileSystem{name: file.Name(), jar: rt.NewFileSystem(uri), content: resources.FS}
})

func (f *ResourceFileSystem) String() string { return f.name }

// GetPath is FileSystem.getPath(name).
func (f *ResourceFileSystem) GetPath(name string) *rt.Path { return f.jar.GetPath(name) }

// entry is the name of path in the form that io/fs wants.
func (f *ResourceFileSystem) entry(path *rt.Path) string {
	if name := strings.TrimPrefix(path.ToAbsolutePath().Normalize().String(), "/"); name != "" {
		return name
	}
	return "."
}

// newInputStream is Files.newInputStream (Scala 334-338) for a path of the zip file system. Its exceptions name the
// resolved path. The JDK passes "is a directory" as the other file of the FileSystemException, hence the arrow.
func (f *ResourceFileSystem) newInputStream(path *rt.Path) io.ReadCloser {
	resolved := path.ToAbsolutePath().Normalize().String()
	info, err := fs.Stat(f.content, f.entry(path))
	if errors.Is(err, fs.ErrNotExist) {
		panic(&rt.IOException{Throwable: rt.NewThrowable("java.nio.file.NoSuchFileException", resolved)})
	}
	if err == nil && info.IsDir() {
		panic(&rt.IOException{Throwable: rt.NewThrowable("java.nio.file.FileSystemException", resolved+" -> is a directory")})
	}
	if err != nil {
		panic(rt.NewIOException(err.Error()))
	}
	stream, err := f.content.Open(f.entry(path))
	if err != nil {
		panic(rt.NewIOException(err.Error()))
	}
	return stream
}

// newDirectoryStream is Files.newDirectoryStream (Scala 371-372) for a path of the zip file system. A missing path
// is not a directory either; the exception names the path as given.
// RESIDUAL package-resolver-jar-listing-order: the JDK lists the entries in an order derived from the central
// directory of Gobra's jar file, which the build tool determines; here they are sorted by name.
func (f *ResourceFileSystem) newDirectoryStream(path *rt.Path) []*rt.Path {
	if info, err := fs.Stat(f.content, f.entry(path)); err != nil || !info.IsDir() {
		panic(&rt.IOException{Throwable: rt.NewThrowable("java.nio.file.NotDirectoryException", path.String())})
	}
	entries, err := fs.ReadDir(f.content, f.entry(path))
	if err != nil {
		panic(rt.NewIOException(err.Error()))
	}
	paths := make([]*rt.Path, len(entries))
	for i, entry := range entries {
		paths[i] = path.Resolve(entry.Name())
	}
	return paths
}

// LoadPackageResolverBuiltinResources follows original object initialization (Scala 138-139):
// builtin first, then each stub directory in order.
func LoadPackageResolverBuiltinResources(resolver PackageResolver) PackageResolver {
	resolver.BuiltInResource = getBuiltinResource(BuiltInDirectory)
	resolver.StubResources = []InputResource{}
	for _, directory := range StubDirectories {
		resolver.StubResources = append(resolver.StubResources, getBuiltinResource(directory))
	}
	return resolver
}

// getBuiltinResource is getBuiltInResource (Scala 141-162) for the scheme "jar", the only one that bundled resources
// have. For an absent resource, Scala calls toURI on null before it tests for null, so it never yields None here.
func getBuiltinResource(path string) InputResource {
	resource := NewJarResource(bundledResources(), path, true)
	if !resource.Exists() {
		panic(rt.NewThrowableOf("java.lang.NullPointerException", ""))
	}
	return resource
}

type JarResource struct {
	filesystem *ResourceFileSystem
	pathString string
	builtin    bool
	path       *rt.Path
	stream     io.ReadCloser
}

func NewJarResource(filesystem *ResourceFileSystem, pathString string, builtin bool) *JarResource {
	return &JarResource{filesystem: filesystem, pathString: pathString, builtin: builtin, path: filesystem.GetPath(pathString)}
}

func (r *JarResource) ResourcePath() *rt.Path { return r.path }
func (r *JarResource) Builtin() bool          { return r.builtin }
func (r *JarResource) Exists() bool           { return r.path.Exists() }
func (r *JarResource) IsDir() bool            { return r.path.IsDirectory() }
func (r *JarResource) IsRegular() bool        { return r.path.IsFile() }
func (r *JarResource) String() string {
	return "JarResource(" + r.filesystem.String() + "," + r.pathString + "," + fmt.Sprint(r.builtin) + ")"
}

func (r *JarResource) Resolve(component string) InputResource {
	return NewJarResource(r.filesystem, r.path.Resolve(component).String(), r.builtin)
}

func (r *JarResource) ListContent() []InputResource {
	paths := r.filesystem.newDirectoryStream(r.path)
	content := make([]InputResource, len(paths))
	for i, path := range paths {
		content[i] = NewJarResource(r.filesystem, path.String(), r.builtin)
	}
	return content
}

func (r *JarResource) AsStream() io.ReadCloser {
	input := r.filesystem.newInputStream(r.path)
	r.stream = input
	return input
}

func (r *JarResource) Close() {
	if r.stream != nil {
		if err := r.stream.Close(); err != nil {
			panic(err)
		}
		r.stream = nil
	}
}

func (r *JarResource) AsSource() Source {
	content := rt.ReadAllUTF8Strict(r.AsStream())
	// Scala constructs BufferedSource directly, without withClose. Its close()
	// is a no-op; InputResource.close retains ownership of the bundled stream.
	return FromFileSource{Path: r.path, Content: content, Builtin: r.builtin}
}
