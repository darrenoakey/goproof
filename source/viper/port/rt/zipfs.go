package rt

import (
	"archive/zip"
	"io/fs"
	"net/url"
	"strings"
	"sync"
)

// ZipFileSystem is the java.nio.file.FileSystem that the JDK provider for "jar:" URIs opens on a zip file. It is
// read-only here. Its paths are Paths that carry the file system.
type ZipFileSystem struct {
	uri    string
	mu     sync.RWMutex
	reader *zip.ReadCloser // nil after Close
}

// FileSystemAlreadyExistsException is java.nio.file.FileSystemAlreadyExistsException.
type FileSystemAlreadyExistsException struct{ Throwable }

var zipFileSystems = struct {
	mu   sync.Mutex
	open map[string]*ZipFileSystem // key: real path of the zip file
}{open: map[string]*ZipFileSystem{}}

// zipFileOfURI gives the zip file of "jar:file:/some.jar". There is no provider for any other scheme.
func zipFileOfURI(uri string) string {
	scheme, rest, _ := strings.Cut(uri, ":")
	if !strings.EqualFold(scheme, "jar") {
		panic(NewThrowableOf("java.nio.file.ProviderNotFoundException", "Provider \""+scheme+"\" not found"))
	}
	rest, _, _ = strings.Cut(rest, "!")
	u, err := url.Parse(rest)
	if err != nil || u.Scheme != "file" {
		panic(NewIllegalArgumentException("URI is not hierarchical"))
	}
	return NewPath(u.Path).ToAbsolutePath().Normalize().p
}

// NewThrowableOf builds an exception of a class that has no Go type of its own.
func NewThrowableOf(name, msg string) *Throwable {
	t := NewThrowable(name, msg)
	return &t
}

// NewFileSystem is FileSystems.newFileSystem(uri, env) with an empty env.
func NewFileSystem(uri string) *ZipFileSystem {
	file := zipFileOfURI(uri)
	zipFileSystems.mu.Lock()
	defer zipFileSystems.mu.Unlock()
	if _, ok := zipFileSystems.open[file]; ok {
		panic(&FileSystemAlreadyExistsException{NewThrowable("java.nio.file.FileSystemAlreadyExistsException", file)})
	}
	r, err := zip.OpenReader(file)
	if err != nil {
		panic(NewIOException(err.Error()))
	}
	z := &ZipFileSystem{uri: file, reader: r}
	zipFileSystems.open[file] = z
	return z
}

// GetFileSystem is FileSystems.getFileSystem(uri).
func GetFileSystem(uri string) *ZipFileSystem {
	file := zipFileOfURI(uri)
	zipFileSystems.mu.Lock()
	defer zipFileSystems.mu.Unlock()
	z, ok := zipFileSystems.open[file]
	if !ok {
		panic(NewThrowableOf("java.nio.file.FileSystemNotFoundException", file))
	}
	return z
}

// IsOpen tells whether Close has not been called yet.
func (z *ZipFileSystem) IsOpen() bool {
	z.mu.RLock()
	defer z.mu.RUnlock()
	return z.reader != nil
}

// Close closes the zip file; its paths cannot be read any more.
func (z *ZipFileSystem) Close() {
	zipFileSystems.mu.Lock()
	defer zipFileSystems.mu.Unlock()
	z.mu.Lock()
	defer z.mu.Unlock()
	if z.reader == nil {
		return
	}
	_ = z.reader.Close()
	z.reader = nil
	delete(zipFileSystems.open, z.uri)
}

// GetPath is FileSystem.getPath(name).
func (z *ZipFileSystem) GetPath(name string) *Path { return &Path{p:pathNorm(name), fs:z} }

// entry is the name of p in the form that io/fs wants.
func (z *ZipFileSystem) entry(p string) string {
	name := strings.TrimPrefix((&Path{p:"/" + p, fs:z}).Normalize().p, "/")
	if name == "" {
		return "."
	}
	return name
}

// stat serves Exists, IsDirectory and IsFile of Path. A closed file system throws ClosedFileSystemException.
func (z *ZipFileSystem) stat(p string) (fs.FileInfo, error) {
	z.mu.RLock()
	defer z.mu.RUnlock()
	return fs.Stat(z.opened(), z.entry(p))
}

func (z *ZipFileSystem) opened() *zip.ReadCloser {
	if z.reader == nil {
		panic(NewThrowableOf("java.nio.file.ClosedFileSystemException", ""))
	}
	return z.reader
}

// ZipPathIsSameFile mirrors ZipFileSystemProvider.isSameFile for paths from the
// native archive provider. The same path is accepted without an access check;
// otherwise only paths of the same filesystem are checked and compared.
func (p *Path) ZipPathIsSameFile(other *Path) bool {
	if p == nil {
		panic(NewThrowableOf("java.lang.NullPointerException", ""))
	}
	z := p.fs
	if z == nil {
		panic(NewThrowableOf("java.nio.file.ProviderMismatchException", ""))
	}
	if p.Equals(other) {
		return true
	}
	if other == nil || other.fs != z {
		return false
	}
	// As in ZipPath.isSameFile, check each path before comparing the resolved
	// names, without opening any entry or reading its file content.
	z.checkZipPathAccess(p.p)
	z.checkZipPathAccess(other.p)
	return z.entry(p.p) == z.entry(other.p)
}

// checkZipPathAccess mirrors ZipFileSystem.checkAccess's existing index lookup.
// archive/zip.Reader.File holds the loaded central-directory records. Root and
// missing intermediate directories are index nodes even without their own
// central-directory records. Do not call Open or fs.Stat, which may access an
// entry's local header and decompressor.
func (z *ZipFileSystem) checkZipPathAccess(path string) {
	z.mu.RLock()
	defer z.mu.RUnlock()
	reader := z.opened()
	name := z.entry(path)
	if name == "." {
		return
	}
	for _, file := range reader.File {
		// The JDK IndexNode prefixes the archive name with '/', removes
		// redundant slashes and removes the directory's trailing slash.
		// It does not resolve dot components in central-directory names.
		entry := strings.TrimPrefix(pathNorm("/"+file.Name), "/")
		if entry == name || strings.HasPrefix(entry, name+"/") {
			return
		}
	}
	// ZipFileSystem.checkAccess reports the filesystem's path, not the
	// missing entry's path.
	panic(&IOException{Throwable: NewThrowable("java.nio.file.NoSuchFileException", z.uri)})
}
