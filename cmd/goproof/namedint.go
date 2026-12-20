package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"os"
	"os/exec"
	"sort"
	"strings"
)

// namedIntPolicy enters every cache key. Gobra v26.09 --overflow checks
// arithmetic and narrowing conversions on the predeclared integer types but
// NOT on defined integer types such as time.Duration
// (docs/SOUNDNESS.md). In the staged copy only,
// every such operation is rewritten to the same operation on the underlying
// basic type: e.g. `d * 2` becomes `time.Duration(int64(d) * int64(2))`. Go
// gives both forms identical results (same width, same two's-complement
// wraparound), and Gobra checks the basic-typed form. A shape that cannot be
// rewritten faithfully refuses the obligation; it is never proved unchecked.
const namedIntPolicy = "named-int=rewrite-v1"

// Typed is the go/types view of the build-selected package.
type Typed struct {
	fset  *token.FileSet
	files map[string]*ast.File
	info  *types.Info
	pkg   *types.Package
	imp   types.Importer
	sizes types.Sizes
}

type importerFunc func(path string) (*types.Package, error)

func (f importerFunc) Import(path string) (*types.Package, error) { return f(path) }

// exportImporter resolves imports from the export data `go list -export`
// produces for exactly this target, so typing matches the build.
func exportImporter(fset *token.FileSet, dir string, t Target) (types.Importer, error) {
	cmd := exec.Command("go", "list", "-e", "-export", "-deps", "-tags", t.tagArg(), "-json=ImportPath,Export,ImportMap", ".")
	cmd.Dir, cmd.Env = dir, t.env()
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("go list -export: %v: %s", err, strings.TrimSpace(stderr.String()))
	}
	exports := map[string]string{}
	var importMap map[string]string
	dec := json.NewDecoder(bytes.NewReader(out))
	for dec.More() {
		var p struct {
			ImportPath string
			Export     string
			ImportMap  map[string]string
		}
		if err := dec.Decode(&p); err != nil {
			return nil, fmt.Errorf("go list -export output: %v", err)
		}
		if p.Export != "" {
			exports[p.ImportPath] = p.Export
		}
		importMap = p.ImportMap // -deps lists the root package last
	}
	gc := importer.ForCompiler(fset, "gc", func(path string) (io.ReadCloser, error) {
		f, ok := exports[path]
		if !ok {
			return nil, fmt.Errorf("no export data for %q", path)
		}
		return os.Open(f)
	})
	return importerFunc(func(path string) (*types.Package, error) {
		if m, ok := importMap[path]; ok {
			path = m
		}
		return gc.Import(path)
	}), nil
}

// ignorableTypeError lists go/types complaints that staging itself causes
// (bodies of other functions are blanked) and that Gobra tolerates.
func ignorableTypeError(msg string) bool {
	return strings.Contains(msg, "declared and not used") || strings.Contains(msg, "imported and not used")
}

func checkFiles(fset *token.FileSet, name string, imp types.Importer, sizes types.Sizes, order []string, data map[string][]byte, staged bool) (*Typed, error) {
	ty := &Typed{fset: fset, files: map[string]*ast.File{}, imp: imp, sizes: sizes,
		info: &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{},
			Uses: map[*ast.Ident]types.Object{}, Scopes: map[ast.Node]*types.Scope{}}}
	var list []*ast.File
	for _, f := range order {
		file, err := parser.ParseFile(fset, f, data[f], parser.ParseComments)
		if err != nil {
			return nil, err
		}
		ty.files[f] = file
		list = append(list, file)
	}
	var errs []string
	conf := types.Config{Importer: imp, Sizes: sizes, Error: func(err error) {
		if !staged || !ignorableTypeError(err.Error()) {
			errs = append(errs, err.Error())
		}
	}}
	ty.pkg, _ = conf.Check(name, fset, list, ty.info)
	if len(errs) > 0 {
		return nil, fmt.Errorf("type check: %s", strings.Join(errs[:min(3, len(errs))], "; "))
	}
	return ty, nil
}

// TypeCheck types the build-selected files for target t.
func TypeCheck(src *Source, t Target) (*Typed, error) {
	fset := token.NewFileSet()
	imp, err := exportImporter(fset, src.Dir, t)
	if err != nil {
		return nil, err
	}
	sizes := types.SizesFor("gc", t.GOARCH)
	if sizes == nil {
		return nil, fmt.Errorf("no type sizes for GOARCH %s", t.GOARCH)
	}
	return checkFiles(fset, src.Name, imp, sizes, src.Order, src.Files, false)
}

type edit struct {
	at, end int
	text    string
	cat     int // 0 close, 1 open/replace
	depth   int
	seq     int
}

func applyEdits(data []byte, edits []edit) []byte {
	sort.SliceStable(edits, func(i, j int) bool {
		a, b := edits[i], edits[j]
		if a.at != b.at {
			return a.at < b.at
		}
		if a.cat != b.cat {
			return a.cat < b.cat
		}
		if a.cat == 0 && a.depth != b.depth {
			return a.depth > b.depth // innermost closes first
		}
		if a.cat == 1 && a.depth != b.depth {
			return a.depth < b.depth // outermost opens first
		}
		return a.seq < b.seq
	})
	var out bytes.Buffer
	cursor := 0
	for _, e := range edits {
		out.Write(data[cursor:e.at])
		out.WriteString(e.text)
		cursor = max(e.at, e.end)
	}
	out.Write(data[cursor:])
	return out.Bytes()
}

func isNamedInt(t types.Type) (*types.Named, *types.Basic, bool) {
	n, ok := types.Unalias(t).(*types.Named)
	if !ok {
		return nil, nil, false
	}
	b, ok := n.Underlying().(*types.Basic)
	if !ok || b.Info()&types.IsInteger == 0 {
		return nil, nil, false
	}
	return n, b, true
}

func basicInt(t types.Type) (*types.Basic, bool) {
	if t == nil {
		return nil, false
	}
	b, ok := types.Unalias(t).(*types.Basic)
	return b, ok && b.Info()&types.IsInteger != 0 && b.Info()&types.IsUntyped == 0
}

func arithOp(op token.Token) bool {
	switch op {
	case token.ADD, token.SUB, token.MUL, token.QUO, token.REM, token.SHL:
		return true
	}
	return false
}

var opAssign = map[token.Token]string{token.ADD_ASSIGN: "+", token.SUB_ASSIGN: "-", token.MUL_ASSIGN: "*",
	token.QUO_ASSIGN: "/", token.REM_ASSIGN: "%", token.SHL_ASSIGN: "<<"}

type rewriter struct {
	ty     *Typed
	file   *ast.File
	tf     *token.File
	data   []byte
	edits  []edit
	guards int
	refuse []string
}

func (r *rewriter) off(p token.Pos) int { return r.tf.Offset(p) }

func (r *rewriter) add(at, end int, text string, cat, depth int) {
	r.edits = append(r.edits, edit{at: at, end: end, text: text, cat: cat, depth: depth, seq: len(r.edits)})
}

func (r *rewriter) refusef(n ast.Node, format string, a ...any) {
	r.refuse = append(r.refuse, fmt.Sprintf("%s:%d: %s", r.tf.Name(), r.tf.Line(n.Pos()), fmt.Sprintf(format, a...)))
}

func (r *rewriter) scopeAt(pos token.Pos) *types.Scope {
	if s := r.ty.pkg.Scope().Innermost(pos); s != nil {
		return s
	}
	return r.ty.pkg.Scope()
}

// spell returns source spellings of the named type and its underlying basic
// type that resolve, at pos, to exactly those types.
func (r *rewriter) spell(n *types.Named, b *types.Basic, pos token.Pos) (string, string, error) {
	sc := r.scopeAt(pos)
	if _, o := sc.LookupParent(b.Name(), pos); o != types.Universe.Lookup(b.Name()) {
		return "", "", fmt.Errorf("basic type name %s is shadowed", b.Name())
	}
	if n.TypeArgs().Len() > 0 {
		return "", "", fmt.Errorf("generic named type %s", n)
	}
	obj := n.Obj()
	if obj.Pkg() == r.ty.pkg {
		if _, o := sc.LookupParent(obj.Name(), pos); o != obj {
			return "", "", fmt.Errorf("type name %s is shadowed", obj.Name())
		}
		return obj.Name(), b.Name(), nil
	}
	for _, spec := range r.file.Imports {
		name := ""
		if spec.Name != nil {
			name = spec.Name.Name
		} else if obj.Pkg() != nil {
			name = obj.Pkg().Name()
		}
		if name == "" || name == "_" || name == "." {
			continue
		}
		if _, o := sc.LookupParent(name, pos); o != nil {
			if pn, ok := o.(*types.PkgName); ok && pn.Imported() == obj.Pkg() {
				return name + "." + obj.Name(), b.Name(), nil
			}
		}
	}
	return "", "", fmt.Errorf("type %s is not nameable in this file", n)
}

func pure(e ast.Expr) bool {
	switch x := e.(type) {
	case *ast.Ident:
		return x.Name != "_"
	case *ast.ParenExpr:
		return pure(x.X)
	case *ast.StarExpr:
		return pure(x.X)
	case *ast.SelectorExpr:
		return pure(x.X)
	case *ast.IndexExpr:
		switch x.Index.(type) {
		case *ast.Ident, *ast.BasicLit:
			return pure(x.X)
		}
	}
	return false
}

func (r *rewriter) text(e ast.Node) (string, bool) {
	s := string(r.data[r.off(e.Pos()):r.off(e.End())])
	return s, !strings.Contains(s, "\n")
}

// walk rewrites every non-constant arithmetic operation and narrowing
// conversion on a defined integer type inside root.
func (r *rewriter) walk(root ast.Node) {
	info := r.ty.info
	depth := 0
	ast.Inspect(root, func(n ast.Node) bool {
		if n == nil {
			depth--
			return true
		}
		depth++
		d := depth
		if e, ok := n.(ast.Expr); ok {
			if tv, ok := info.Types[e]; ok && tv.Value != nil {
				depth-- // constant: compile-time checked, nothing inside to rewrite
				return false
			}
		}
		switch x := n.(type) {
		case *ast.BinaryExpr:
			nt, b, ok := isNamedInt(info.Types[x].Type)
			if !ok || !arithOp(x.Op) {
				break
			}
			T, U, err := r.spell(nt, b, x.Pos())
			if err != nil {
				r.refusef(x, "%v", err)
				break
			}
			r.add(r.off(x.X.Pos()), r.off(x.X.Pos()), T+"("+U+"(", 1, d)
			r.add(r.off(x.X.End()), r.off(x.X.End()), ")", 0, d)
			if x.Op == token.SHL {
				r.add(r.off(x.Y.Pos()), r.off(x.Y.Pos()), "(", 1, d)
			} else {
				r.add(r.off(x.Y.Pos()), r.off(x.Y.Pos()), U+"(", 1, d)
			}
			r.add(r.off(x.Y.End()), r.off(x.Y.End()), "))", 0, d)
			r.guards++
		case *ast.UnaryExpr:
			nt, b, ok := isNamedInt(info.Types[x].Type)
			if !ok || x.Op != token.SUB {
				break
			}
			T, U, err := r.spell(nt, b, x.Pos())
			if err != nil {
				r.refusef(x, "%v", err)
				break
			}
			r.add(r.off(x.OpPos), r.off(x.OpPos)+1, T+"(-"+U+"(", 1, d)
			r.add(r.off(x.X.End()), r.off(x.X.End()), "))", 0, d)
			r.guards++
		case *ast.AssignStmt:
			op, isOp := opAssign[x.Tok]
			if !isOp || len(x.Lhs) != 1 || len(x.Rhs) != 1 {
				break
			}
			nt, b, ok := isNamedInt(info.Types[x.Lhs[0]].Type)
			if !ok {
				break
			}
			lhs, oneLine := r.text(x.Lhs[0])
			if !pure(x.Lhs[0]) || !oneLine {
				r.refusef(x, "compound assignment to %s: left side is not a side-effect-free single-line operand", nt)
				break
			}
			T, U, err := r.spell(nt, b, x.Pos())
			if err != nil {
				r.refusef(x, "%v", err)
				break
			}
			rhsOpen := U + "("
			if x.Tok == token.SHL_ASSIGN {
				rhsOpen = "("
			}
			// Replace from the operator up to the right side, so `s *= 3`
			// becomes `s = T(U(s) * U(3))` with no stray whitespace.
			r.add(r.off(x.TokPos), r.off(x.Rhs[0].Pos()), "= "+T+"("+U+"("+lhs+") "+op+" "+rhsOpen, 1, d)
			r.add(r.off(x.Rhs[0].End()), r.off(x.Rhs[0].End()), "))", 0, d)
			r.guards++
		case *ast.IncDecStmt:
			nt, b, ok := isNamedInt(info.Types[x.X].Type)
			if !ok {
				break
			}
			lhs, oneLine := r.text(x.X)
			if !pure(x.X) || !oneLine {
				r.refusef(x, "%s on %s: operand is not side-effect-free", x.Tok, nt)
				break
			}
			T, U, err := r.spell(nt, b, x.Pos())
			if err != nil {
				r.refusef(x, "%v", err)
				break
			}
			op := "+"
			if x.Tok == token.DEC {
				op = "-"
			}
			tok := r.off(x.TokPos)
			r.add(tok, tok+2, " = "+T+"("+U+"("+lhs+") "+op+" 1)", 1, d)
			r.guards++
		case *ast.CallExpr:
			if len(x.Args) != 1 || !info.Types[x.Fun].IsType() {
				break
			}
			arg := x.Args[0]
			atv := info.Types[arg]
			if atv.Value != nil {
				break // constant conversion: compile-time checked
			}
			target := info.Types[x].Type
			if nt, b, ok := isNamedInt(target); ok {
				if ab, ok := basicInt(atv.Type); ok && types.Identical(ab, b) {
					break // same basic representation: cannot overflow
				}
				an, ab, argNamed := isNamedInt(atv.Type)
				_, argBasic := basicInt(atv.Type)
				if !argNamed && !argBasic {
					r.refusef(x, "conversion to %s from non-integer %s", nt, atv.Type)
					break
				}
				if argNamed && types.Identical(ab, b) {
					break // same underlying representation: cannot overflow
				}
				_, U, err := r.spell(nt, b, x.Pos())
				if err != nil {
					r.refusef(x, "%v", err)
					break
				}
				open, closeText := U+"(", ")"
				if argNamed {
					// named -> named: first to the source's own basic type
					// (identity), then a checked basic narrowing conversion.
					_, AU, err := r.spell(an, ab, x.Pos())
					if err != nil {
						r.refusef(x, "%v", err)
						break
					}
					open, closeText = U+"("+AU+"(", "))"
				}
				r.add(r.off(arg.Pos()), r.off(arg.Pos()), open, 1, d)
				r.add(r.off(arg.End()), r.off(arg.End()), closeText, 0, d)
				r.guards++
			} else if tb, ok := basicInt(target); ok {
				an, ab, argNamed := isNamedInt(atv.Type)
				if !argNamed || types.Identical(ab, tb) {
					break
				}
				_, U, err := r.spell(an, ab, x.Pos())
				if err != nil {
					r.refusef(x, "%v", err)
					break
				}
				r.add(r.off(arg.Pos()), r.off(arg.Pos()), U+"(", 1, d)
				r.add(r.off(arg.End()), r.off(arg.End()), ")", 0, d)
				r.guards++
			}
		}
		return true
	})
}

// guardRoots returns the target function's declaration and every package-level
// var declaration of file (initializers are kept, and proved, by staging).
func guardRoots(file *ast.File, tf *token.File, fi *FuncInfo) []ast.Node {
	var roots []ast.Node
	for _, d := range file.Decls {
		switch x := d.(type) {
		case *ast.FuncDecl:
			if fi != nil && x.Body != nil && tf.Offset(x.Body.Lbrace) == fi.BodyStart {
				roots = append(roots, x)
			}
		case *ast.GenDecl:
			if x.Tok == token.VAR {
				roots = append(roots, x)
			}
		}
	}
	return roots
}

// guardEdits computes the named-integer rewrite for one file of the original
// source. fi is the target (nil when the file does not hold it).
func (ty *Typed) guardEdits(name string, data []byte, fi *FuncInfo) ([]edit, int, []string) {
	file := ty.files[name]
	tf := ty.fset.File(file.Pos())
	r := &rewriter{ty: ty, file: file, tf: tf, data: data}
	for _, root := range guardRoots(file, tf, fi) {
		r.walk(root)
	}
	return r.edits, r.guards, r.refuse
}

// verifyStaged re-types the staged package and re-runs the detector on it:
// the staged Go must type-check and contain no unguarded named-integer
// operation, or the obligation fails closed.
func (ty *Typed) verifyStaged(src *Source, staged map[string][]byte, target string) error {
	fset := token.NewFileSet()
	sty, err := checkFiles(fset, src.Name, ty.imp, ty.sizes, src.Order, staged, true)
	if err != nil {
		return fmt.Errorf("staged copy: %v", err)
	}
	fi := src.Funcs[target]
	for _, f := range src.Order {
		file := sty.files[f]
		tf := fset.File(file.Pos())
		r := &rewriter{ty: sty, file: file, tf: tf, data: staged[f]}
		for _, d := range file.Decls {
			switch x := d.(type) {
			case *ast.FuncDecl:
				if f == fi.File && x.Body != nil && x.Name.Name == lastComponent(target) {
					r.walk(x)
				}
			case *ast.GenDecl:
				if x.Tok == token.VAR {
					r.walk(x)
				}
			}
		}
		if r.guards > 0 || len(r.refuse) > 0 {
			return fmt.Errorf("staged copy still holds %d unguarded named-integer operation(s) %v", r.guards, r.refuse)
		}
	}
	return nil
}
