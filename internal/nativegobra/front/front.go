// Package front lowers a restricted scalar Go package with Gobra contracts to
// path-sensitive, checked-integer verification conditions. It performs no
// proving. Unsupported source is returned as an error, never a partial proof.
//
// The fragment includes Boolean and Go integer values (including defined
// types), local scalar assignments, branches and returns. Each function needs
// a postcondition and named scalar results. Contracts may contain comparisons,
// Boolean connectives and right-associative implication; postconditions see
// entry arguments and returned results. The only supported import is time, for
// which the running Go toolchain provides types and constants. Loops, ordinary
// calls, heap state, and unrecognized Gobra annotations are rejected.
//
// Executable integer arithmetic must fit the Go type, even when Go itself
// would wrap. Postcondition arithmetic must also be shown to fit to justify
// its finite logical model; failures of those checks are not Go failures.
// Requires clauses cannot assume the result of potentially wrapping arithmetic.
package front

import (
	"fmt"
	"go/ast"
	"go/build"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
)

// Expr is an immutable, typed term. Width 0 denotes Boolean; otherwise Width
// is 8, 16, 32 or 64 and Signed selects two's-complement signed interpretation.
// Constants store low-order Bits, including 0/1 for Boolean. Variable names
// are unique within a function. Other operators use Args in source order.
//
// Arithmetic add/sub/mul/neg and conv return finite-width values. Separate
// *fits predicates assert that the mathematical result is representable;
// convfits takes a source expression and a zero constant of the target shape.
// Comparisons use the operand shape, including Signed, not the result shape.
type Expr struct {
	Op     string
	Width  int
	Signed bool
	Bits   uint64
	Name   string
	Args   []*Expr
}

// Goal.Condition includes the implication from its execution/evaluation path.
// It must be true under all of the enclosing function's assumptions.
type Goal struct {
	Condition *Expr
	Reason    string
	Position  token.Position
	// ModelBoundary checks whether finite terms represent the values of
	// logical expressions. A failure is not a source-level counterexample.
	ModelBoundary bool
}

type Function struct {
	Name        string
	Position    token.Position
	Inputs      []*Expr
	Assumptions []*Expr
	Goals       []Goal
}

type Program struct {
	Package   string
	Files     []string
	Functions []Function
}

// Load selects ordinary host Go files under the running toolchain's default
// build context, with no user build tags. Use LoadFiles for an already selected
// source snapshot (including a build with custom tags).
func Load(dir string) (*Program, error) {
	ctx := build.Default
	ctx.BuildTags = nil
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, err
	}
	files := make(map[string][]byte)
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		match, err := ctx.MatchFile(dir, name)
		if err != nil {
			return nil, err
		}
		if match {
			files[name], err = os.ReadFile(filepath.Join(dir, name))
			if err != nil {
				return nil, err
			}
		}
	}
	return LoadFilesForArch(files, ctx.GOARCH)
}

// LoadFiles consumes the given exact (already build-selected) basename-to-bytes
// snapshot for the host architecture. It never reloads project source from disk.
func LoadFiles(files map[string][]byte) (*Program, error) {
	return LoadFilesForArch(files, runtime.GOARCH)
}

// LoadFilesForArch is LoadFiles for an explicit architecture. Only 64-bit-int
// architectures are supported; Go type checking and contract checking must agree
// on the sizes of architecture-dependent integer constants and expressions.
func LoadFilesForArch(files map[string][]byte, arch string) (*Program, error) {
	if len(files) == 0 {
		return nil, fmt.Errorf("native front: no selected Go files")
	}
	sizes := types.SizesFor("gc", arch)
	if sizes == nil || sizes.Sizeof(types.Typ[types.Int]) != 8 {
		return nil, fmt.Errorf("native front: unsupported architecture %q (64-bit int required)", arch)
	}
	fnames := make([]string, 0, len(files))
	for name := range files {
		if filepath.Base(name) != name || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") || strings.HasPrefix(name, ".") || strings.HasPrefix(name, "_") {
			return nil, fmt.Errorf("native front: invalid selected filename %q", name)
		}
		fnames = append(fnames, name)
	}
	sort.Strings(fnames)
	fset := token.NewFileSet()
	asts := make([]*ast.File, 0, len(fnames))
	for _, name := range fnames {
		file, err := parser.ParseFile(fset, name, files[name], parser.ParseComments|parser.SkipObjectResolution)
		if err != nil {
			return nil, err
		}
		if err := validateFile(fset, file); err != nil {
			return nil, err
		}
		asts = append(asts, file)
	}
	info := typeInfo()
	cfg := types.Config{Sizes: sizes, Importer: importer.ForCompiler(fset, "gc", lookupPublicStd)}
	pkg, err := cfg.Check("nativefront/"+asts[0].Name.Name, fset, asts, info)
	if err != nil {
		return nil, err
	}
	p := &Program{Package: pkg.Name(), Files: fnames}
	for _, file := range asts {
		for _, decl := range file.Decls {
			switch d := decl.(type) {
			case *ast.GenDecl:
				if err := validateDecl(fset, info, d); err != nil {
					return nil, err
				}
			case *ast.FuncDecl:
				f, err := lowerFunction(fset, pkg, info, d)
				if err != nil {
					return nil, err
				}
				p.Functions = append(p.Functions, f)
			}
		}
	}
	if len(p.Functions) == 0 {
		return nil, fmt.Errorf("native front: no functions with checked contracts")
	}
	return p, nil
}

func typeInfo() *types.Info {
	return &types.Info{Types: make(map[ast.Expr]types.TypeAndValue), Uses: make(map[*ast.Ident]types.Object), Defs: make(map[*ast.Ident]types.Object)}
}

func unsupported(p token.Position, format string, args ...any) error {
	return fmt.Errorf("%s: native front: %s", p, fmt.Sprintf(format, args...))
}

// Use actual Go export data, never a hand-modeled time package. Only scalar
// constants and explicit type conversions can be used by the lowerer.
func lookupPublicStd(path string) (io.ReadCloser, error) {
	if path != "time" {
		return nil, fmt.Errorf("unsupported import %q", path)
	}
	// Running in GOROOT, with an explicit local toolchain and no module or
	// user flags, keeps export lookup independent of the input snapshot.
	cmd := exec.Command(filepath.Join(runtime.GOROOT(), "bin", "go"), "list", "-p=1", "-export", "-f", "{{.Export}}", "time")
	cmd.Dir = runtime.GOROOT()
	cmd.Env = append(os.Environ(), "GOENV=off", "GOFLAGS=", "GOWORK=off", "GO111MODULE=off", "GOTOOLCHAIN=local", "GOOS="+runtime.GOOS, "GOARCH="+runtime.GOARCH, "CGO_ENABLED=0")
	out, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("load Go time export data: %w", err)
	}
	return os.Open(strings.TrimSpace(string(out)))
}

func validateFile(fset *token.FileSet, file *ast.File) error {
	attached := make(map[*ast.CommentGroup]bool)
	for _, decl := range file.Decls {
		if d, ok := decl.(*ast.FuncDecl); ok && d.Doc != nil {
			attached[d.Doc] = true
		}
	}
	for _, group := range file.Comments {
		for _, c := range group.List {
			pos := fset.PositionFor(c.Pos(), false)
			text := c.Text
			if strings.HasPrefix(text, "//line ") || strings.HasPrefix(text, "/*line ") ||
				(strings.HasPrefix(text, "//go:") && !strings.HasPrefix(text, "//go:build ")) {
				return unsupported(pos, "unsupported Go directive %q", text)
			}
			if strings.HasPrefix(text, "/*") && strings.Contains(text, "@") {
				return unsupported(pos, "block annotations are not supported")
			}
			if _, isSpec := specText(text); isSpec && !attached[group] {
				return unsupported(pos, "annotation outside a function contract")
			}
		}
	}
	for _, im := range file.Imports {
		path, _ := strconv.Unquote(im.Path.Value)
		if path != "time" || (im.Name != nil && (im.Name.Name == "." || im.Name.Name == "_")) {
			return unsupported(fset.PositionFor(im.Pos(), false), "unsupported import %s", im.Path.Value)
		}
	}
	return nil
}

func validateDecl(fset *token.FileSet, info *types.Info, decl *ast.GenDecl) error {
	pos := fset.PositionFor(decl.Pos(), false)
	switch decl.Tok {
	case token.IMPORT:
		return nil
	case token.TYPE:
		for _, spec := range decl.Specs {
			ts := spec.(*ast.TypeSpec)
			if ts.TypeParams != nil {
				return unsupported(pos, "generic types are not supported")
			}
			if _, ok := scalar(info.Defs[ts.Name].Type()); !ok {
				return unsupported(pos, "non-scalar type %q", ts.Name.Name)
			}
		}
	case token.CONST:
		for _, spec := range decl.Specs {
			vs := spec.(*ast.ValueSpec)
			for _, name := range vs.Names {
				if _, ok := scalar(info.Defs[name].Type()); !ok {
					return unsupported(pos, "non-scalar constant %q", name.Name)
				}
			}
			for _, ex := range vs.Values {
				if err := validateConst(info, ex); err != nil {
					return unsupported(fset.PositionFor(ex.Pos(), false), "%v", err)
				}
			}
		}
	default:
		return unsupported(pos, "unsupported package declaration %s", decl.Tok)
	}
	return nil
}
