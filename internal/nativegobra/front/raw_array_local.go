package front

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"strconv"
	"strings"

	"github.com/darrenoakey/goproof/internal/guard"
)

// This lane admits straight-line fixed int array *values*: a fresh local
// bound to a literal or zero value, a constant-index store or read, and
// by-value copies. It is selected by source shape only. Shared (`@`/`share`)
// arrays and pointwise permissions are refused here; the ownership rows of
// the pinned matrix stay for a dedicated permission lane.
func rawArrayLocalStart(ts []rawToken) bool {
	arrayType := false
	for i := 0; i+3 < len(ts); i++ {
		if ts[i].tok == token.LBRACK && ts[i+1].tok == token.INT && ts[i+2].tok == token.RBRACK && ts[i+3].tok == token.IDENT && ts[i+3].lit == "int" {
			arrayType = true
		}
	}
	if !arrayType {
		return false
	}
	for i, t := range ts {
		switch {
		case t.tok == token.ILLEGAL, t.tok == token.IDENT && gobraReservedWord(t.lit):
			return false
		case t.tok == token.VAR:
			return true
		case t.tok == token.IDENT && (t.lit == "requires" || t.lit == "ensures"):
			// A contract clause alone must NOT select this lane: a file whose
			// only array use is a symbolic read (`n := a[i]`) may carry a
			// `requires` and still belong to the mathematical array lane.
			// Defer the decision; only an array binding or store below
			// claims the file.
			continue
		case t.tok == token.ASSIGN:
			// A plain `=` store (`a[0] = 1`, `x = a`) is a local-lane
			// operation: it writes a by-value array the lane owns.
			return true
		case t.tok == token.DEFINE:
			// A `:=` claims this lane only when it binds a WHOLE array
			// (`x := a` or `x := [N]int{...}`). A define from a cell read
			// (`n := a[i]`, including a parenthesized literal being indexed)
			// is a symbolic read, which the mathematical array lane proves;
			// claiming it here would route it away from the lane that
			// handles it. The distinction is the operator: `=` is a store
			// (this lane), `:=` reading a cell is the math lane.
			if definesWholeArray(ts, i) {
				return true
			}
		}
	}
	return false
}

// definesWholeArray reports whether the `:=` at ts[i] is followed by an array
// value: an array-literal type `[N]int{...}` or a bare name that is not
// immediately indexed. A following `[` that is a constant index means a cell
// read, not an array binding. Indexing the slice directly avoids comparing
// position structs, which is fragile when two tokens share an offset.
func definesWholeArray(ts []rawToken, i int) bool {
	if i+1 >= len(ts) {
		return false
	}
	next := ts[i+1]
	// `[N]int{...}` literal: `[` then INT then `]`.
	if next.tok == token.LBRACK {
		return i+3 < len(ts) && ts[i+2].tok == token.RBRACK
	}
	if next.tok != token.IDENT {
		return false
	}
	// A bare name is a whole-array binding unless it is indexed straight
	// away (`a[i]`), which is a cell read.
	if i+2 < len(ts) && ts[i+2].tok == token.LBRACK {
		return false
	}
	return true
}

const maxLocalArray = 1024

// gobraReservedWord lists annotation-level keywords that belong to other
// native lanes; their presence means this lane must not claim the file.
func gobraReservedWord(s string) bool {
	switch s {
	case "share", "acc", "seq", "ghost", "invariant", "forall", "exists", "pure", "decreases", "old", "assert":
		return true
	}
	return false
}

type localAnnotation struct {
	kind string
	arg  string
	pos  token.Position
}

// rawArrayLocalReads lifts `requires`/`ensures`/`assert` clauses out of the
// Go text, preserving their source offsets. It is a text rewrite of the
// in-memory snapshot only; the original file is never touched.
func rawArrayLocalReads(src []byte, ts []rawToken) ([]byte, []localAnnotation, error) {
	body := bytes.Clone(src)
	var out []localAnnotation
	depth := 0
	for i := 0; i < len(ts); i++ {
		t := ts[i]
		if t.tok != token.IDENT || (t.lit != "requires" && t.lit != "ensures" && t.lit != "assert") {
			switch t.tok {
			case token.LBRACE:
				depth++
			case token.RBRACE:
				depth--
			}
			continue
		}
		isAssert := t.lit == "assert"
		if (isAssert && depth < 1) || (!isAssert && (depth != 0 || i == 0 || ts[i-1].tok != token.SEMICOLON)) {
			return nil, nil, unsupported(t.pos, "misplaced %s clause", t.lit)
		}
		start := t.pos.Offset + len(t.lit)
		end := start
		j := i + 1
		for ; ts[j].tok != token.SEMICOLON && ts[j].tok != token.RBRACE && ts[j].tok != token.EOF; j++ {
			x := ts[j]
			if x.pos.Line != t.pos.Line || x.tok == token.ILLEGAL {
				return nil, nil, unsupported(x.pos, "unsupported token in raw %s clause", t.lit)
			}
			end = x.pos.Offset + len(x.tok.String())
			if x.tok == token.IDENT || x.tok == token.INT {
				end = x.pos.Offset + len(x.lit)
			}
		}
		if end == start {
			return nil, nil, unsupported(t.pos, "%s requires an expression", t.lit)
		}
		if !isAssert && ts[j].tok != token.SEMICOLON {
			return nil, nil, unsupported(t.pos, "raw contract must end in a statement separator")
		}
		out = append(out, localAnnotation{kind: t.lit, arg: strings.TrimSpace(string(src[start:end])), pos: t.pos})
		for k := t.pos.Offset; k < end; k++ {
			body[k] = ' '
		}
		if isAssert {
			body[t.pos.Offset] = '0'
		} else if ts[j].lit == ";" {
			body[ts[j].pos.Offset] = ' '
		}
		i = j - 1
		continue
	}
	return body, out, nil
}

func loadRawArrayLocals(name string, src []byte, ts []rawToken, opts RawOptions, width int, arch string) (*Program, error) {
	if opts.Overflow || opts.Int32 {
		return nil, unsupported(ts[0].pos, "raw array locals require default mathematical mode")
	}
	body, annotations, err := rawArrayLocalReads(src, ts)
	if err != nil {
		return nil, err
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, name, body, parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	pos := func(p token.Pos) token.Position { return fset.PositionFor(p, false) }
	if len(file.Decls) == 0 || len(file.Decls) > 32 {
		return nil, unsupported(pos(file.Pos()), "array local function count outside admitted range")
	}
	for _, d := range file.Decls {
		if _, ok := d.(*ast.FuncDecl); !ok {
			return nil, unsupported(pos(d.Pos()), "only function declarations are supported with array locals")
		}
	}
	// Go must not report "declared and not used" for a local that is read
	// only by an assertion. Mark exactly those reads, then restore.
	type saved struct {
		block *ast.BlockStmt
		list  []ast.Stmt
	}
	snapshot := func(l []ast.Stmt) []ast.Stmt { return append([]ast.Stmt(nil), l...) }
	var restore []saved
	undo := func() {
		for _, r := range restore {
			r.block.List = r.list
		}
	}
	assertionAt := map[int]localAnnotation{}
	for _, q := range annotations {
		if q.kind == "assert" {
			assertionAt[q.pos.Offset] = q
		}
	}
	ast.Inspect(file, func(n ast.Node) bool {
		if fn, ok := n.(*ast.FuncDecl); ok && fn.Body != nil && fn.Type.Results != nil {
			// Gobra allows a bare `return` for named results; Go requires
			// the names. Rewrite for type-checking only, then restore.
			for i, st := range fn.Body.List {
				if r, ok := st.(*ast.ReturnStmt); ok && len(r.Results) == 0 {
					restore = append(restore, saved{fn.Body, snapshot(fn.Body.List)})
					results := make([]ast.Expr, fn.Type.Results.NumFields())
					for k, f := range fn.Type.Results.List {
						for _, nm := range f.Names {
							results[k] = &ast.Ident{Name: nm.Name, NamePos: r.Pos()}
						}
					}
					fn.Body.List = append([]ast.Stmt{}, fn.Body.List...)
					fn.Body.List[i] = &ast.ReturnStmt{Return: r.Pos(), Results: results}
				}
			}
			// A named-result body that falls off its end needs a final
			// return for Go; Gobra treats it as the implicit return.
			if len(fn.Body.List) == 0 || !endsWithReturn(fn.Body.List[len(fn.Body.List)-1]) {
				results := make([]ast.Expr, fn.Type.Results.NumFields())
				for k, f := range fn.Type.Results.List {
					for _, nm := range f.Names {
						results[k] = &ast.Ident{Name: nm.Name, NamePos: fn.Body.Rbrace}
					}
				}
				restore = append(restore, saved{fn.Body, snapshot(fn.Body.List)})
				fn.Body.List = append(fn.Body.List, &ast.ReturnStmt{Return: fn.Body.Rbrace, Results: results})
			}
		}
		blk, ok := n.(*ast.BlockStmt)
		if !ok {
			return true
		}
		for i, st := range blk.List {
			ex, ok := st.(*ast.ExprStmt)
			if !ok {
				continue
			}
			lit, ok := ex.X.(*ast.BasicLit)
			at := pos(ex.Pos())
			q, marked := assertionAt[at.Offset]
			if !ok || !marked || lit.Value != "0" {
				continue
			}
			names := assertionNames(q.arg)
			if len(names) == 0 {
				continue
			}
			restore = append(restore, saved{blk, snapshot(blk.List)})
			lhs := make([]ast.Expr, len(names))
			rhs := make([]ast.Expr, len(names))
			for k, nm := range names {
				lhs[k] = &ast.Ident{Name: "_", NamePos: st.Pos()}
				rhs[k] = &ast.Ident{Name: nm, NamePos: st.Pos()}
			}
			blk.List[i] = &ast.AssignStmt{Lhs: lhs, Tok: token.ASSIGN, TokPos: st.Pos(), Rhs: rhs}
		}
		return true
	})
	info := typeInfo()
	cfg := types.Config{GoVersion: "go1.23", Sizes: types.SizesFor("gc", arch)}
	pkg, err := cfg.Check("nativegobra/"+file.Name.Name, fset, []*ast.File{file}, info)
	undo()
	if err != nil {
		return nil, err
	}
	decls := map[types.Object]*calleeDecl{}
	for _, d := range file.Decls {
		fn := d.(*ast.FuncDecl)
		site := pos(fn.Pos())
		decls[info.Defs[fn.Name]] = &calleeDecl{clauses: annotationsBetween(annotations, site.Offset, int(fn.End())), info: info}
	}
	p := &Program{Package: file.Name.Name, Files: []string{name}}
	for _, d := range file.Decls {
		fn := d.(*ast.FuncDecl)
		site := pos(fn.Pos())
		contracts := annotationsBetween(annotations, site.Offset, int(fn.End()))
		f, err := lowerArrayLocalFunction(fn, contracts, assertionAt, info, pkg, fset, width, decls)
		if err != nil {
			return nil, err
		}
		p.Functions = append(p.Functions, f)
	}
	for offset := range assertionAt {
		return nil, unsupported(fset.PositionFor(fset.File(token.Pos(0)).Pos(offset), false), "assertion is not a statement in a supported function")
	}
	if len(p.Functions) == 0 {
		return nil, unsupported(pos(file.Pos()), "no functions to verify")
	}
	return p, nil
}

// annotationsBetween returns the clauses attached immediately before a
// function declaration and the assertions inside its body.
func annotationsBetween(all []localAnnotation, start, end int) []localAnnotation {
	var out []localAnnotation
	for _, q := range all {
		if q.kind != "assert" && q.pos.Offset < start {
			out = append(out, q)
		} else if q.kind == "assert" && q.pos.Offset > start && q.pos.Offset < end {
			out = append(out, q)
		}
	}
	return out
}

// assertionNames lists the Go identifiers an assertion reads, so Go's
// unused-local check sees the same reads the verifier will check.
func assertionNames(arg string) []string {
	x, err := parser.ParseExpr(arg)
	if err != nil {
		return nil
	}
	var out []string
	ast.Inspect(x, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && !gobraReservedWord(id.Name) && id.Name != "len" && id.Name != "cap" {
			out = append(out, id.Name)
		}
		return true
	})
	return out
}

func lowerArrayLocalFunction(fn *ast.FuncDecl, contracts []localAnnotation, assertions map[int]localAnnotation, info *types.Info, pkg *types.Package, fset *token.FileSet, width int, decls map[types.Object]*calleeDecl) (Function, error) {
	pos := func(p token.Pos) token.Position { return fset.PositionFor(p, false) }
	fail := func(p token.Pos, format string, a ...any) (Function, error) {
		return Function{}, unsupported(pos(p), format, a...)
	}
	if fn.Recv != nil || fn.Body == nil || fn.Type.TypeParams != nil || fn.Name.Name == "init" || fn.Name.Name == "_" {
		return fail(fn.Pos(), "array locals require an ordinary body-bearing function")
	}
	sig, ok := info.Defs[fn.Name].Type().(*types.Signature)
	if !ok || sig.Variadic() {
		return fail(fn.Pos(), "variadic functions are unsupported")
	}
	f := Function{Name: fn.Name.Name, Position: pos(fn.Pos()), Mathematical: true}
	st := &arrayLocalState{f: &f, fset: fset, info: info, cells: map[types.Object][]*Expr{}, scalars: map[types.Object]*Expr{}, results: sig.Results(), width: width, decls: decls, pkg: pkg, scopePos: fn.Body.Lbrace}
	for i := 0; i < sig.Params().Len(); i++ {
		v := sig.Params().At(i)
		if !validQuantName(v.Name()) {
			return fail(v.Pos(), "parameters need stable names")
		}
		if a, ok := v.Type().(*types.Array); ok && a.Elem() == types.Typ[types.Int] {
			if _, err := st.freshCells(v, a.Len()); err != nil {
				return Function{}, err
			}
			continue
		}
		if v.Type() == types.Typ[types.Int] {
			x := initializerVariable(v.Name())
			f.Inputs = append(f.Inputs, x)
			st.scalars[v] = x
			continue
		}
		return fail(v.Pos(), "unsupported parameter type %s", v.Type())
	}
	for i := 0; i < sig.Results().Len(); i++ {
		v := sig.Results().At(i)
		if !validQuantName(v.Name()) {
			return fail(v.Pos(), "array results need stable names")
		}
		if err := st.zeroCells(v, arrayLength(v.Type())); err != nil {
			return Function{}, err
		}
	}
	entry := st.snapshot()
	// `requires` names parameters at entry; lower those now, before the
	// body rebinds anything.
	var ensures []localAnnotation
	for _, q := range contracts {
		switch q.kind {
		case "requires":
			y, err := st.clause(q, entry)
			if err != nil {
				return Function{}, err
			}
			f.Assumptions = append(f.Assumptions, y)
		case "ensures":
			ensures = append(ensures, q)
		}
	}
	if err := st.stmts(fn.Body.List, assertions); err != nil {
		return Function{}, err
	}
	// `ensures` names results (and parameters) as bound at return; the
	// state now holds those bindings.
	for _, q := range ensures {
		y, err := st.clause(q, nil)
		if err != nil {
			return Function{}, err
		}
		f.Goals = append(f.Goals, Goal{Condition: y, Reason: "postcondition", Position: q.pos})
	}
	if len(f.Goals) == 0 {
		return fail(fn.Pos(), "array local function has no verification conditions")
	}
	return f, nil
}

func arrayLength(t types.Type) int64 {
	if a, ok := t.(*types.Array); ok {
		return a.Len()
	}
	return 0
}

// arrayLocalState is the current by-value binding environment of one
// function. cells maps an array variable to its element terms and scalars
// maps int variables to their terms. Bindings are replaced, never mutated.
type arrayLocalState struct {
	f              *Function
	fset           *token.FileSet
	info           *types.Info
	cells          map[types.Object][]*Expr
	scalars        map[types.Object]*Expr
	results        *types.Tuple
	width          int
	decls          map[types.Object]*calleeDecl
	lastCallResult *callResult
	pkg            *types.Package
	scopePos       token.Pos
}

// snapshot records the entry binding of every parameter, which contracts
// continue to name after the body has rebound the variables.
func (s *arrayLocalState) snapshot() *arrayLocalState {
	out := *s
	out.cells = make(map[types.Object][]*Expr, len(s.cells))
	for k, v := range s.cells {
		out.cells[k] = v
	}
	out.scalars = make(map[types.Object]*Expr, len(s.scalars))
	for k, v := range s.scalars {
		out.scalars[k] = v
	}
	return &out
}

func (s *arrayLocalState) position(p token.Pos) token.Position { return s.fset.PositionFor(p, false) }

func (s *arrayLocalState) fail(p token.Pos, format string, a ...any) error {
	return unsupported(s.position(p), format, a...)
}

// zeroCells binds a fresh zero-filled by-value array (a new result or
// `var x [N]int`). It is an immutable constant binding, not solver input.
func (s *arrayLocalState) zeroCells(v types.Object, n int64) error {
	if n < 1 || n > maxLocalArray {
		return s.fail(v.Pos(), "array %s length %d is outside 1..%d", v.Name(), n, maxLocalArray)
	}
	xs := make([]*Expr, n)
	for i := range xs {
		xs[i] = initializerNumber(0)
	}
	s.cells[v] = xs
	return nil
}

// freshCells declares N independent unconstrained cells for an input array.
func (s *arrayLocalState) freshCells(v types.Object, n int64) ([]*Expr, error) {
	if n < 1 || n > maxRawArray {
		return nil, s.fail(v.Pos(), "array %s length %d is outside 1..%d", v.Name(), n, maxRawArray)
	}
	xs := make([]*Expr, n)
	for i := range xs {
		xs[i] = initializerVariable(v.Name() + "#" + strconv.Itoa(i))
		s.f.Inputs = append(s.f.Inputs, xs[i])
	}
	s.cells[v] = xs
	return xs, nil
}

func (s *arrayLocalState) literalCells(lit *ast.CompositeLit, n int64) ([]*Expr, error) {
	if int64(len(lit.Elts)) != n {
		return nil, s.fail(lit.Pos(), "array literal must have exactly %d positional elements", n)
	}
	xs := make([]*Expr, n)
	for i, el := range lit.Elts {
		if _, keyed := el.(*ast.KeyValueExpr); keyed {
			return nil, s.fail(el.Pos(), "keyed array literal is unsupported")
		}
		v, err := s.valueTerm(el)
		if err != nil {
			return nil, err
		}
		xs[i] = v
	}
	return xs, nil
}

// valueTerm lowers a scalar int term: literal, named scalar, or cell read.
func (s *arrayLocalState) valueTerm(e ast.Expr) (*Expr, error) {
	if n, ok := initializerIntLiteral(e); ok {
		return initializerNumber(n), nil
	}
	if idx, ok := ast.Unparen(e).(*ast.IndexExpr); ok {
		cells, at, err := s.cellsAt(idx)
		if err != nil {
			return nil, err
		}
		return cells[at], nil
	}
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return nil, s.fail(e.Pos(), "unsupported array value expression %T", ast.Unparen(e))
	}
	if v, ok := s.scalars[s.info.Uses[id]]; ok {
		return v, nil
	}
	return nil, s.fail(e.Pos(), "unsupported array value name %q", id.Name)
}

// cellsAt resolves `x[k]` with a constant k and records a bounds
// obligation, so an out-of-range constant is a checked failure.
func (s *arrayLocalState) cellsAt(idx *ast.IndexExpr) ([]*Expr, int64, error) {
	id, ok := ast.Unparen(idx.X).(*ast.Ident)
	if !ok {
		return nil, 0, s.fail(idx.Pos(), "indexed base must be a named array local")
	}
	cells := s.cells[s.info.Uses[id]]
	if len(cells) == 0 {
		return nil, 0, s.fail(idx.Pos(), "%q is not a bound array local", id.Name)
	}
	n, ok := initializerIntLiteral(idx.Index)
	if !ok {
		return nil, 0, s.fail(idx.Index.Pos(), "array local index must be an integer constant")
	}
	s.recordBounds(n, int64(len(cells)), idx.Pos())
	if n < 0 || n >= int64(len(cells)) {
		// The bounds goal above is already false for this constant; return
		// a zero term so the surrounding expression still lowers.
		return []*Expr{initializerNumber(0)}, 0, nil
	}
	return cells, n, nil
}

func (s *arrayLocalState) recordBounds(n, length int64, at token.Pos) {
	index, limit := initializerNumber(n), initializerNumber(length)
	s.f.Goals = append(s.f.Goals, Goal{
		Condition: and(boolean("ge", index, initializerNumber(0)), boolean("lt", index, limit)),
		Reason:    "array index bounds", Position: s.position(at),
	})
}

// store performs `x[k] = v`: the whole binding is replaced by an updated
// by-value copy; no aliasing is possible because bindings are values.
func (s *arrayLocalState) store(idx *ast.IndexExpr, rhs ast.Expr) error {
	cells, at, err := s.cellsAt(idx)
	if err != nil {
		return err
	}
	v, err := s.valueTerm(rhs)
	if err != nil {
		return err
	}
	next := append([]*Expr(nil), cells...)
	next[at] = v
	id := ast.Unparen(idx.X).(*ast.Ident)
	s.cells[s.info.Uses[id]] = next
	return nil
}

// bind assigns a whole array value (literal, same-length array, or scalar).
func (s *arrayLocalState) bind(v types.Object, rhs ast.Expr) error {
	if a, ok := v.Type().(*types.Array); ok && a.Elem() == types.Typ[types.Int] {
		if lit, ok := ast.Unparen(rhs).(*ast.CompositeLit); ok {
			cells, err := s.literalCells(lit, a.Len())
			if err != nil {
				return err
			}
			s.cells[v] = cells
			return nil
		}
		if id, ok := ast.Unparen(rhs).(*ast.Ident); ok {
			if src := s.cells[s.info.Uses[id]]; int64(len(src)) == a.Len() {
				s.cells[v] = append([]*Expr(nil), src...)
				return nil
			}
		}
		return s.fail(rhs.Pos(), "array assignment needs an array literal or same-length array value")
	}
	if v.Type() == types.Typ[types.Int] {
		x, err := s.valueTerm(rhs)
		if err != nil {
			return err
		}
		s.scalars[v] = x
		return nil
	}
	return s.fail(v.Pos(), "unsupported assignment type %s", v.Type())
}

func (s *arrayLocalState) stmts(list []ast.Stmt, assertions map[int]localAnnotation) error {
	for i, st := range list {
		switch x := st.(type) {
		case *ast.DeclStmt:
			d, ok := x.Decl.(*ast.GenDecl)
			if !ok || d.Tok != token.VAR || len(d.Specs) != 1 {
				return s.fail(st.Pos(), "only single local declarations are supported with array locals")
			}
			v := d.Specs[0].(*ast.ValueSpec)
			if len(v.Names) != 1 || len(v.Values) > 1 {
				return s.fail(st.Pos(), "array local declaration needs one name and at most one value")
			}
			obj, ok := s.info.Defs[v.Names[0]].(*types.Var)
			if !ok || !validQuantName(v.Names[0].Name) {
				return s.fail(st.Pos(), "array local needs a stable name")
			}
			if a, ok := obj.Type().(*types.Array); ok && a.Elem() == types.Typ[types.Int] {
				if len(v.Values) == 1 {
					if err := s.bind(obj, v.Values[0]); err != nil {
						return err
					}
				} else if err := s.zeroCells(obj, a.Len()); err != nil {
					return err
				}
				continue
			}
			if obj.Type() == types.Typ[types.Int] {
				x := initializerVariable(v.Names[0].Name)
				s.f.Inputs = append(s.f.Inputs, x)
				s.scalars[obj] = x
				continue
			}
			return s.fail(st.Pos(), "unsupported local type %s", obj.Type())
		case *ast.AssignStmt:
			if x.Tok != token.ASSIGN && x.Tok != token.DEFINE {
				return s.fail(st.Pos(), "compound assignment is unsupported with array locals")
			}
			if len(x.Lhs) != 1 || len(x.Rhs) != 1 {
				return s.fail(st.Pos(), "parallel assignment is unsupported with array locals")
			}
			if idx, ok := ast.Unparen(x.Lhs[0]).(*ast.IndexExpr); ok {
				if x.Tok != token.ASSIGN {
					return s.fail(st.Pos(), "indexed declaration is invalid")
				}
				if err := s.store(idx, x.Rhs[0]); err != nil {
					return err
				}
				continue
			}
			id := ast.Unparen(x.Lhs[0]).(*ast.Ident)
			obj := s.info.Uses[id]
			if x.Tok == token.DEFINE {
				obj = s.info.Defs[id]
			}
			v, ok := obj.(*types.Var)
			if !ok {
				return s.fail(st.Pos(), "assignment target is not a variable")
			}
			if err := s.bind(v, x.Rhs[0]); err != nil {
				return err
			}
		case *ast.EmptyStmt, *ast.ExprStmt:
			// An assertion marker is a lone `0` expression statement. Any
			// other bare expression is not a supported statement here.
			at := s.position(st.Pos()).Offset
			if q, ok := assertions[at]; ok {
				delete(assertions, at)
				if err := s.assertion(q); err != nil {
					return err
				}
				continue
			}
			// Not a marker: a statement-level call to a local function.
			ex, isExpr := st.(*ast.ExprStmt)
			if !isExpr {
				return s.fail(st.Pos(), "empty statement is unsupported")
			}
			call, isCall := ast.Unparen(ex.X).(*ast.CallExpr)
			if !isCall {
				return s.fail(st.Pos(), "unsupported statement %T with array locals", st)
			}
			if err := s.call(call); err != nil {
				return err
			}
		case *ast.ReturnStmt:
			if len(x.Results) != 0 && len(x.Results) != s.results.Len() {
				return s.fail(st.Pos(), "return arity mismatch")
			}
			for k, r := range x.Results {
				if err := s.bind(s.results.At(k), r); err != nil {
					return err
				}
			}
			if i != len(list)-1 {
				return s.fail(st.Pos(), "statements after return are unsupported")
			}
		default:
			return s.fail(st.Pos(), "unsupported statement %T with array locals", st)
		}
	}
	return nil
}

// call handles a statement-level call to a function declared in the same
// file. The callee is verified separately (its own goals); here its
// contract is used modularly: requires are checked, ensures are assumed.
// Array arguments are passed by value, so the callee cannot alias the
// caller's binding.
func (s *arrayLocalState) call(call *ast.CallExpr) error {
	id, ok := ast.Unparen(call.Fun).(*ast.Ident)
	if !ok || call.Ellipsis.IsValid() {
		return s.fail(call.Pos(), "only direct calls are supported with array locals")
	}
	fn, ok := s.info.Uses[id].(*types.Func)
	if !ok || fn.Pkg() == nil {
		return s.fail(call.Pos(), "%q is not a function", id.Name)
	}
	sig := fn.Type().(*types.Signature)
	if sig.Variadic() || sig.Results().Len() > 1 || len(call.Args) != sig.Params().Len() {
		return s.fail(call.Pos(), "only calls with at most one result and matching arguments are supported")
	}
	// Resolve argument terms against the *caller's* current bindings.
	args := map[types.Object]*Expr{}
	argCells := map[types.Object][]*Expr{}
	for i, a := range call.Args {
		v := sig.Params().At(i)
		if arr, ok := v.Type().(*types.Array); ok && arr.Elem() == types.Typ[types.Int] {
			src, err := s.arrayValue(a, arr.Len())
			if err != nil {
				return err
			}
			argCells[v] = src
			continue
		}
		if v.Type() == types.Typ[types.Int] {
			t, err := s.valueTerm(a)
			if err != nil {
				return err
			}
			args[v] = t
			continue
		}
		return s.fail(a.Pos(), "unsupported argument type %s", v.Type())
	}
	decl := s.decls[fn]
	if decl == nil {
		// A callee with no declaration here has no contract we can use.
		return s.fail(call.Pos(), "callee %q has no declaration in this file", id.Name)
	}
	// Bind the callee result to fresh cells, check its requires, and
	// assume its ensures for the caller only. The callee body is proved
	// separately; Dependencies records that this caller needs it.
	// Read a result slot only through the production guard: a void callee
	// has an empty result tuple, and indexing it is the nil dereference
	// this guard exists to prevent.
	index, ok := guard.ResultIndex(sig.Results().Len())
	var res *types.Var
	if ok {
		res = sig.Results().At(index)
	}
	var resultCells []*Expr
	if res != nil {
		if a, ok := res.Type().(*types.Array); ok && a.Elem() == types.Typ[types.Int] {
			for i := int64(0); i < a.Len(); i++ {
				resultCells = append(resultCells, initializerVariable(res.Name()+"#"+strconv.Itoa(int(i))))
			}
		} else if res.Type() == types.Typ[types.Int] {
			resultCells = []*Expr{initializerVariable(res.Name())}
		} else {
			return s.fail(call.Pos(), "unsupported callee result type %s", res.Type())
		}
	}
	scalars := map[string]*Expr{}
	cells := map[string][]*Expr{}
	for i, a := range call.Args {
		v := sig.Params().At(i)
		if arr, ok := v.Type().(*types.Array); ok && arr.Elem() == types.Typ[types.Int] {
			src, err := s.arrayValue(a, arr.Len())
			if err != nil {
				return err
			}
			cells[v.Name()] = src
			continue
		}
		t, err := s.valueTerm(a)
		if err != nil {
			return err
		}
		scalars[v.Name()] = t
	}
	if res != nil {
		if len(resultCells) == 1 && resultCells[0].Width == 0 {
			scalars[res.Name()] = resultCells[0]
		} else {
			cells[res.Name()] = resultCells
		}
	}
	for _, q := range decl.clauses {
		x, err := parser.ParseExpr(q.arg)
		if err != nil {
			return unsupported(q.pos, "callee clause syntax: %v", err)
		}
		y, err := lowerLocalClauseExpr(x, scalars, cells, s.width)
		if err != nil {
			return unsupported(q.pos, "callee clause: %v", err)
		}
		if q.kind == "requires" {
			s.f.Goals = append(s.f.Goals, Goal{Condition: y, Reason: "callee precondition: " + id.Name, Position: s.position(call.Pos()), Callee: id.Name})
			continue
		}
		// The ensures is a premise for this caller only once the callee is
		// itself proved; the Prover enforces that via Dependencies.
		s.f.Assumptions = append(s.f.Assumptions, y)
	}
	if res != nil {
		s.f.Dependencies = append(s.f.Dependencies, id.Name)
		if len(resultCells) == 1 && resultCells[0].Width == 0 {
			s.scalars[res] = resultCells[0]
			s.lastCallResult = &callResult{scalar: resultCells[0]}
		} else {
			s.cells[res] = resultCells
			s.lastCallResult = &callResult{cells: resultCells}
		}
	} else {
		s.lastCallResult = nil
	}
	return nil
}

// callResult is the value a just-lowered call bound, so `x := f(...)`
// can alias the defined name to it.
type callResult struct {
	scalar *Expr
	cells  []*Expr
}

// arrayValue reads an argument that must be an array of exactly n cells.
func (s *arrayLocalState) arrayValue(a ast.Expr, n int64) ([]*Expr, error) {
	if lit, ok := ast.Unparen(a).(*ast.CompositeLit); ok {
		return s.literalCells(lit, n)
	}
	if id, ok := ast.Unparen(a).(*ast.Ident); ok {
		if src := s.cells[s.info.Uses[id]]; int64(len(src)) == n {
			return append([]*Expr(nil), src...), nil
		}
	}
	return nil, s.fail(a.Pos(), "array argument must be a literal or same-length array value")
}

// calleeDecl is the parsed contract of a function in the same file.
type calleeDecl struct {
	clauses []localAnnotation
	info    *types.Info
}

// clause lowers a contract clause. `entry` supplies the parameter bindings a
// `requires` names; `ensures` and `assert` see the current bindings.
//
// The clause is re-parsed from source text, so its AST carries positions
// from a fresh FileSet and `types.CheckExpr` could not resolve locals in
// the function's scope. Instead of re-checking, we lower the expression
// directly against the *file's* type information: every identifier in the
// clause text is also an identifier in the file (it names a parameter, a
// local, or a builtin), so we resolve each by name to the object the file
// already typed. This keeps positions and object identity exact.
func (s *arrayLocalState) clause(q localAnnotation, entry *arrayLocalState) (*Expr, error) {
	x, err := parser.ParseExpr(q.arg)
	if err != nil {
		return nil, unsupported(q.pos, "array contract syntax: %v", err)
	}
	target := s
	if q.kind == "requires" && entry != nil {
		target = entry
	}
	// Resolve clause identifiers to the file's objects by name, restricted
	// to what the clause may name: parameters and body locals of this
	// function. A name the function does not bind is a genuine error.
	byName := map[types.Object]*Expr{}
	for o, v := range target.scalars {
		byName[o] = v
	}
	_ = byName
	// Build an evaluation whose `values` and `arrays` are keyed by the
	// objects the clause will resolve to. Because the clause AST is not in
	// `info.Uses`, we lower it with a name-keyed resolver instead.
	terms := map[string]*Expr{}
	for o, v := range target.scalars {
		terms[o.Name()] = v
	}
	cells := map[string][]*Expr{}
	for o, xs := range target.cells {
		cells[o.Name()] = xs
	}
	y, err := lowerLocalClauseExpr(x, terms, cells, s.width)
	if err != nil {
		return nil, unsupported(q.pos, "array contract: %v", err)
	}
	return y, nil
}

// lowerLocalClauseArray resolves a whole array by name for equality; ok is
// false when the expression is not a named array (so equality falls back to
// scalar comparison).
func lowerLocalClauseArray(e ast.Expr, cells map[string][]*Expr) ([]*Expr, bool) {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return nil, false
	}
	xs := cells[id.Name]
	return xs, len(xs) > 0
}

// lowerLocalClauseExpr lowers a Boolean clause over named scalars, array
// cells at constant indices, and integer literals, using mathematical
// (unbounded) arithmetic. It resolves names through the supplied maps, so
// it never depends on type-checker object identity for re-parsed text.
func lowerLocalClauseExpr(e ast.Expr, scalars map[string]*Expr, cells map[string][]*Expr, width int) (*Expr, error) {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		switch x.Name {
		case "true":
			return truth(true), nil
		case "false":
			return truth(false), nil
		}
		if v, ok := scalars[x.Name]; ok {
			return v, nil
		}
		// A bare array name: yield its first cell so a whole-array
		// equality (which resolves both arrays by name before recursing)
		// can proceed. Any other use of a bare array fails the shape
		// check rather than being silently treated as one cell.
		if xs := cells[x.Name]; len(xs) > 0 {
			return xs[0], nil
		}
		return nil, fmt.Errorf("undefined name %q", x.Name)
	case *ast.BasicLit:
		if n, ok := initializerIntLiteral(x); ok {
			return initializerNumber(n), nil
		}
		return nil, fmt.Errorf("unsupported literal %s", x.Value)
	case *ast.IndexExpr:
		id, ok := ast.Unparen(x.X).(*ast.Ident)
		if !ok {
			return nil, fmt.Errorf("indexed base must be a named array")
		}
		xs := cells[id.Name]
		if len(xs) == 0 {
			return nil, fmt.Errorf("undefined array %q", id.Name)
		}
		n, ok := initializerIntLiteral(x.Index)
		if !ok {
			return nil, fmt.Errorf("array index must be an integer constant")
		}
		if n < 0 || n >= int64(len(xs)) {
			return nil, fmt.Errorf("array index %d is out of bounds for %s", n, id.Name)
		}
		return xs[n], nil
	case *ast.UnaryExpr:
		a, err := lowerLocalClauseExpr(x.X, scalars, cells, width)
		if err != nil {
			return nil, err
		}
		switch x.Op {
		case token.NOT:
			if a.Width != 0 {
				return nil, fmt.Errorf("! needs a Boolean operand")
			}
			return not(a), nil
		case token.SUB:
			if a.Width == 0 {
				return nil, fmt.Errorf("unary - needs an integer operand")
			}
			return &Expr{Op: "neg", Width: width, Signed: true, Exact: true, Args: []*Expr{a}}, nil
		}
		return nil, fmt.Errorf("unsupported unary operator %s", x.Op)
	case *ast.BinaryExpr:
		op := binaryOps[x.Op]
		if op == "" {
			return nil, fmt.Errorf("unsupported binary operator %s", x.Op)
		}
		// Whole-array equality must be resolved before either operand is
		// lowered as a scalar, so an array name never collapses to a cell.
		if op == "eq" || op == "ne" {
			ay, aok := lowerLocalClauseArray(x.X, cells)
			by, bok := lowerLocalClauseArray(x.Y, cells)
			if aok || bok {
				if !aok || !bok {
					return nil, fmt.Errorf("array equality needs two arrays")
				}
				if len(ay) != len(by) {
					return nil, fmt.Errorf("array equality needs equal lengths")
				}
				y := truth(true)
				for i := range ay {
					y = and(y, boolean("eq", ay[i], by[i]))
				}
				if op == "ne" {
					y = not(y)
				}
				return y, nil
			}
		}
		a, err := lowerLocalClauseExpr(x.X, scalars, cells, width)
		if err != nil {
			return nil, err
		}
		b, err := lowerLocalClauseExpr(x.Y, scalars, cells, width)
		if err != nil {
			return nil, err
		}
		if a.Width != b.Width {
			return nil, fmt.Errorf("operand shape mismatch for %s", x.Op)
		}
		arith := op == "add" || op == "sub" || op == "mul"
		if arith {
			if a.Width == 0 {
				return nil, fmt.Errorf("%s needs integer operands", op)
			}
			return &Expr{Op: op, Width: width, Signed: true, Exact: true, Args: []*Expr{a, b}}, nil
		}
		if a.Width != 0 && op != "eq" && op != "ne" && op != "lt" && op != "le" && op != "gt" && op != "ge" {
			return nil, fmt.Errorf("%s needs Boolean operands", op)
		}
		return boolean(op, a, b), nil
	case *ast.CallExpr:
		// `len(a)` / `cap(a)` on a fixed array is its static length.
		id, ok := x.Fun.(*ast.Ident)
		if !ok || (id.Name != "len" && id.Name != "cap") || len(x.Args) != 1 || x.Ellipsis.IsValid() {
			if ok && (id.Name == "acc" || id.Name == "old") {
				return nil, fmt.Errorf("permissions and old-state reads are outside the by-value array lane")
			}
			return nil, fmt.Errorf("unsupported call in array clause")
		}
		arg, ok := ast.Unparen(x.Args[0]).(*ast.Ident)
		if !ok {
			return nil, fmt.Errorf("%s needs a named array", id.Name)
		}
		xs := cells[arg.Name]
		if len(xs) == 0 {
			return nil, fmt.Errorf("undefined array %q", arg.Name)
		}
		return initializerNumber(int64(len(xs))), nil
	}
	return nil, fmt.Errorf("unsupported clause expression %T", ast.Unparen(e))
}

func (s *arrayLocalState) assertion(q localAnnotation) error {
	y, err := s.clause(q, nil)
	if err != nil {
		return err
	}
	s.f.Goals = append(s.f.Goals, Goal{Condition: y, Reason: "assertion", Position: q.pos})
	return nil
}

// endsWithReturn reports whether a statement is a `return` at this level
// (a block or if-statement ending in return does not count: Go still
// requires a trailing return for named results).
func endsWithReturn(st ast.Stmt) bool {
	_, ok := st.(*ast.ReturnStmt)
	return ok
}
