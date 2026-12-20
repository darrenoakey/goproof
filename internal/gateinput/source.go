package gateinput

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
)

// Target is the exact build configuration whose file selection is proved. The
// same values drive `go build` in the gate, so the prover never sees a file set
// the compiler would not.
type Target struct {
	GOOS   string
	GOARCH string
	Tags   []string
}

func (t Target) Env() []string {
	env := os.Environ()
	// GOFLAGS could inject extra -tags behind the caller's back; selection must
	// come only from the explicit Target.
	return append(env, "GOOS="+t.GOOS, "GOARCH="+t.GOARCH, "GOFLAGS=")
}

func (t Target) TagArg() string { return strings.Join(t.Tags, ",") }

// FuncInfo is one top-level function or method in the build-selected files.
type FuncInfo struct {
	Key       string // "F" or "T.M"
	File      string // base name
	Marker    string // obligation ID from a goproof:obligation line
	Contract  []string
	HasBody   bool
	DeclStart int // byte offset of doc comment (or func keyword)
	DeclEnd   int
	BodyStart int // offset of '{'
	BodyEnd   int // offset just past '}'
	StartLine int
	EndLine   int
}

// Source is the build-selected view of one package.
type Source struct {
	Dir          string
	Name         string
	CgoEnabled   string
	GoVersion    string
	ForeignFiles bool
	Files        map[string][]byte
	Order        []string
	Funcs        map[string]*FuncInfo
	PackageSpec  []string // spec lines outside function docs and bodies
}

var markerRE = regexp.MustCompile(`goproof:obligation\s+(\S+)`)

// specLine reports the normalized spec text of a `// @` comment line.
func specLine(text string) (string, bool) {
	if !strings.HasPrefix(text, "//") {
		return "", false
	}
	body := strings.TrimSpace(strings.TrimPrefix(text, "//"))
	if !strings.HasPrefix(body, "@") {
		return "", false
	}
	return strings.Join(strings.Fields(strings.TrimPrefix(body, "@")), " "), true
}

type selection struct {
	name, dir, cgo, version string
	files                   []string
	foreign                 bool
}

func goList(dir string, t Target) (selection, error) {
	cmd := exec.Command("go", "list", "-json", "-tags", t.TagArg(), ".")
	cmd.Dir, cmd.Env = dir, t.Env()
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return selection{}, fmt.Errorf("go list: %v: %s", err, strings.TrimSpace(stderr.String()))
	}
	var p struct {
		Dir                                                                                  string
		Name                                                                                 string
		GoFiles                                                                              []string
		CgoFiles                                                                             []string
		CFiles, CXXFiles, MFiles, HFiles, FFiles, SFiles, SwigFiles, SwigCXXFiles, SysoFiles []string
		Error                                                                                *struct{ Err string }
		Module                                                                               *struct{ GoVersion string }
	}
	if err := json.Unmarshal(out, &p); err != nil {
		return selection{}, fmt.Errorf("go list output: %v", err)
	}
	if p.Error != nil {
		return selection{}, fmt.Errorf("go list: %s", p.Error.Err)
	}
	if len(p.CgoFiles) > 0 {
		return selection{}, fmt.Errorf("unsupported: cgo files %v", p.CgoFiles)
	}
	env := exec.Command("go", "env", "CGO_ENABLED")
	env.Dir, env.Env = dir, t.Env()
	cgoOut, err := env.Output()
	if err != nil {
		return selection{}, fmt.Errorf("go env: %v", err)
	}
	foreign := len(p.CFiles)+len(p.CXXFiles)+len(p.MFiles)+len(p.HFiles)+len(p.FFiles)+len(p.SFiles)+len(p.SwigFiles)+len(p.SwigCXXFiles)+len(p.SysoFiles) != 0
	v := ""
	if p.Module != nil {
		v = p.Module.GoVersion
	}
	return selection{name: p.Name, dir: p.Dir, cgo: strings.TrimSpace(string(cgoOut)), version: v, files: p.GoFiles, foreign: foreign}, nil
}

// LoadSource reads exactly the files `go build` would compile for t.
func LoadSource(dir string, t Target) (*Source, error) {
	selected, err := goList(dir, t)
	if err != nil {
		return nil, err
	}
	src := &Source{Dir: selected.dir, Name: selected.name, CgoEnabled: selected.cgo, GoVersion: selected.version, ForeignFiles: selected.foreign, Files: map[string][]byte{}, Funcs: map[string]*FuncInfo{}}
	files := selected.files
	sort.Strings(files)
	fset := token.NewFileSet()
	for _, f := range files {
		data, err := os.ReadFile(filepath.Join(src.Dir, f))
		if err != nil {
			return nil, err
		}
		src.Files[f], src.Order = data, append(src.Order, f)
		if err := src.scan(fset, f, data); err != nil {
			return nil, err
		}
	}
	return src, nil
}

func recvName(fd *ast.FuncDecl) (string, error) {
	if fd.Recv == nil || len(fd.Recv.List) == 0 {
		return "", nil
	}
	e := fd.Recv.List[0].Type
	if s, ok := e.(*ast.StarExpr); ok {
		e = s.X
	}
	id, ok := e.(*ast.Ident)
	if !ok {
		return "", fmt.Errorf("unsupported receiver in %s (generic receivers are not supported)", fd.Name.Name)
	}
	return id.Name, nil
}

func (s *Source) scan(fset *token.FileSet, name string, data []byte) error {
	file, err := parser.ParseFile(fset, name, data, parser.ParseComments)
	if err != nil {
		return err
	}
	tf := fset.File(file.Pos())
	off := func(p token.Pos) int { return tf.Offset(p) }
	owned := map[*ast.CommentGroup]bool{}
	type span struct{ a, b int }
	var bodies []span
	for _, d := range file.Decls {
		fd, ok := d.(*ast.FuncDecl)
		if !ok {
			continue
		}
		if fd.Type.TypeParams != nil {
			return fmt.Errorf("unsupported: generic function %s", fd.Name.Name)
		}
		recv, err := recvName(fd)
		if err != nil {
			return err
		}
		key := fd.Name.Name
		if recv != "" {
			key = recv + "." + key
		}
		if key == "init" || key == "_" {
			if fd.Doc != nil {
				for _, c := range fd.Doc.List {
					if _, ok := specLine(c.Text); ok {
						return fmt.Errorf("unsupported: contract on %s", key)
					}
				}
			}
			key = fmt.Sprintf("%s@%s:%d", key, name, tf.Line(fd.Pos()))
		}
		if _, dup := s.Funcs[key]; dup {
			return fmt.Errorf("duplicate function %s", key)
		}
		fi := &FuncInfo{Key: key, File: name, DeclStart: off(fd.Pos()), DeclEnd: off(fd.End()),
			StartLine: tf.Line(fd.Pos()), EndLine: tf.Line(fd.End())}
		if fd.Doc != nil {
			owned[fd.Doc] = true
			fi.DeclStart = off(fd.Doc.Pos())
			for _, c := range fd.Doc.List {
				if m := markerRE.FindStringSubmatch(c.Text); m != nil {
					if fi.Marker != "" {
						return fmt.Errorf("%s has two obligation markers", key)
					}
					fi.Marker = m[1]
				}
				if l, ok := specLine(c.Text); ok {
					fi.Contract = append(fi.Contract, l)
				}
			}
		}
		if fd.Body != nil {
			fi.HasBody = true
			fi.BodyStart, fi.BodyEnd = off(fd.Body.Lbrace), off(fd.Body.Rbrace)+1
			bodies = append(bodies, span{fi.BodyStart, fi.BodyEnd})
		}
		s.Funcs[key] = fi
	}
	for _, cg := range file.Comments {
		if owned[cg] {
			continue
		}
		inBody := false
		for _, b := range bodies {
			if off(cg.Pos()) >= b.a && off(cg.End()) <= b.b {
				inBody = true
			}
		}
		for _, c := range cg.List {
			if strings.HasPrefix(c.Text, "/*@") {
				return fmt.Errorf("unsupported: block-comment spec in %s", name)
			}
			if markerRE.MatchString(c.Text) && !inBody {
				return fmt.Errorf("obligation marker in %s is not attached to a function doc comment", name)
			}
			if l, ok := specLine(c.Text); ok && !inBody {
				s.PackageSpec = append(s.PackageSpec, l)
			}
		}
	}
	return nil
}

func hashLines(lines []string) string {
	h := sha256.Sum256([]byte(strings.Join(lines, "\n")))
	return hex.EncodeToString(h[:])
}

func FileSHA(path string) (string, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return "", err
	}
	h := sha256.Sum256(data)
	return hex.EncodeToString(h[:]), nil
}
