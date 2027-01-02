package rt

import (
	"errors"
	"io"
	"io/fs"
	"os"
	"strings"
	"syscall"
)

// Path stands for java.nio.file.Path and java.io.File on Unix. As in Java,
// construction only removes redundant and trailing slashes; "." and ".."
// survive until Normalize. fs is nil for the default file system.
type Path struct {
	p  string
	fs *ZipFileSystem
 sourceUnix *sourceUnixPathFields
}

// in is the path s of the same file system.
func (p *Path) in(s string) *Path { return &Path{p:pathNorm(s), fs:p.fs} }

func pathNorm(s string) string {
	var b strings.Builder
	for i := 0; i < len(s); i++ {
		if s[i] == '/' && i > 0 && s[i-1] == '/' {
			continue
		}
		b.WriteByte(s[i])
	}
	out := b.String()
	if len(out) > 1 {
		out = strings.TrimSuffix(out, "/")
	}
	return out
}

// NewPath is Paths.get(first, more...): empty parts are skipped.
func NewPath(parts ...string) *Path {
	var ne []string
	for _, x := range parts {
		if x != "" {
			ne = append(ne, x)
		}
	}
	return &Path{p: pathNorm(strings.Join(ne, "/"))}
}
func (p *Path) String() string {if p.sourceUnix!=nil{v,k:=SourceUnixPathString(p);if !k{panic("actual source UnixPath string unavailable")};return v};return p.p}
func (p *Path) Equals(o any) bool { q, ok := o.(*Path); return ok && q != nil && p.p == q.p && p.fs == q.fs }
func (p *Path) HashCode() int32   { return hashString(p.p) }
func (p *Path) Resolve(s string) *Path {
	o := p.in(s)
	if o.IsAbsolute() || p.p == "" {
		return o
	}
	if o.p == "" {
		return p
	}
	return p.in(p.p + "/" + o.p)
}
func (p *Path) ResolveSibling(s string) *Path {
	parent := p.GetParent()
	if parent == nil {
		return p.in(s)
	}
	return parent.Resolve(s)
}

// Normalize removes "." and resolvable ".." names lexically.
func (p *Path) Normalize() *Path {
	abs := p.IsAbsolute()
	var out []string
	for _, n := range strings.Split(p.p, "/") {
		switch {
		case n == "" || n == ".":
		case n == ".." && len(out) > 0 && out[len(out)-1] != "..":
			out = out[:len(out)-1]
		case n == ".." && abs:
		default:
			out = append(out, n)
		}
	}
	s := strings.Join(out, "/")
	if abs {
		s = "/" + s
	}
	return &Path{p:s, fs:p.fs}
}
func (p *Path) ToAbsolutePath() *Path {
	if p.IsAbsolute() {
		return p
	}
	if p.fs != nil {
		return p.in("/" + p.p)
	}
	wd, err := os.Getwd()
	if err != nil {
		panic(NewIOException(err.Error()))
	}
	return NewPath(wd).Resolve(p.p)
}

// GetFileName is nil when the path has no name component (the root).
func (p *Path) GetFileName() *Path {
 if p.sourceUnix!=nil{v,k:=SourceUnixPathFileName(p);if !k{panic("actual source UnixPath filename unavailable")};return v}
	if p.p == "/" {
		return nil
	}
	return &Path{p:p.p[strings.LastIndexByte(p.p, '/')+1:], fs:p.fs}
}

// GetParent is nil when there is no parent component.
func (p *Path) GetParent() *Path {
	i := strings.LastIndexByte(p.p, '/')
	switch {
	case i < 0 || p.p == "/":
		return nil
	case i == 0:
		return &Path{p:"/", fs:p.fs}
	}
	return &Path{p:p.p[:i], fs:p.fs}
}
func (p *Path) IsAbsolute() bool  { return strings.HasPrefix(p.p, "/") }
func (p *Path) Exists() bool      { _, err := p.stat(); return err == nil }
func (p *Path) IsDirectory() bool { fi, err := p.stat(); return err == nil && fi.IsDir() }
func (p *Path) IsFile() bool      { fi, err := p.stat(); return err == nil && fi.Mode().IsRegular() }

func (p *Path) stat() (fs.FileInfo, error) {
	if p.fs != nil {
		return p.fs.stat(p.p)
	}
	return os.Stat(p.p)
}

// FileNotFoundException is java.io.FileNotFoundException.
type FileNotFoundException struct{ Throwable }

// NewFileNotFoundException reports a failed open of path with strerror wording.
func NewFileNotFoundException(path string, err error) *FileNotFoundException {
	reason := err.Error()
	var pe *fs.PathError
	if errors.As(err, &pe) {
		reason = pe.Err.Error()
	}
	var no syscall.Errno
	if errors.As(err, &no) {
		reason = no.Error()
		reason = strings.ToUpper(reason[:1]) + reason[1:] // strerror spelling
	}
	return &FileNotFoundException{NewThrowable("java.io.FileNotFoundException", path + " (" + reason + ")")}
}

// ReadString is Source.fromFile(path.toFile).mkString: UTF-8, malformed input
// is reported. It panics with *FileNotFoundException when the file cannot be
// opened and *IOException on any other failure.
func (p *Path) ReadString() string {
	if p.fs != nil {
		// upstream, path.toFile
		panic(NewThrowableOf("java.lang.UnsupportedOperationException", ""))
	}
	f, err := os.Open(p.p)
	if err != nil {
		panic(NewFileNotFoundException(p.p, err))
	}
	defer f.Close()
	if fi, err := f.Stat(); err == nil && fi.IsDir() {
		panic(NewFileNotFoundException(p.p, syscall.EISDIR))
	}
	b, err := io.ReadAll(f)
	if err != nil {
		panic(NewIOException(err.Error()))
	}
	if n := malformedUTF8(b); n != 0 {
		panic(NewMalformedInputException(n))
	}
	return string(b)
}
func (p *Path) WriteString(s string) {
	if err := os.WriteFile(p.p, []byte(s), 0o666); err != nil {
		panic(NewFileNotFoundException(p.p, err))
	}
}
func (p *Path) MkDirs() bool {
	if p.Exists() {
		return false
	}
	return os.MkdirAll(p.p, 0o755) == nil
}

// ReadAll drains r, panicking with *IOException on failure.
func ReadAll(r io.Reader) string {
	b, err := io.ReadAll(r)
	if err != nil {
		panic(NewIOException(err.Error()))
	}
	return string(b)
}

// ReadAllUTF8Strict drains r and decodes UTF-8 with the existing JDK REPORT
// malformed-input carrier. It does not take ownership of or close r. As with
// ReadAll, a read failure is reported before decoding the accumulated bytes.
func ReadAllUTF8Strict(r io.Reader) string {
	b, err := io.ReadAll(r)
	if err != nil {
		panic(NewIOException(err.Error()))
	}
	if n := malformedUTF8(b); n != 0 {
		panic(NewMalformedInputException(n))
	}
	return string(b)
}
