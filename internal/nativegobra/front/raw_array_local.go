package front

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"github.com/darrenoakey/goproof/internal/guard"
)

// This lane admits straight-line fixed int array *values*, nested to any
// depth: a fresh local bound to a literal or zero value, a constant-index
// store or read, by-value copies, and calls to functions in the same file. It is selected by source shape only. Shared (`@`/`share`)
// arrays and pointwise permissions are refused here; the ownership rows of
// the pinned matrix stay for a dedicated permission lane.
func rawArrayLocalStart(ts []rawToken) bool {
	arrays := arrayNames(ts)
	for i, t := range ts {
		switch {
		case t.tok == token.ILLEGAL, t.tok == token.IDENT && gobraReservedWord(t.lit):
			return false
		case t.tok == token.VAR:
			return true
		case t.tok == token.ASSIGN && i > 0 && ts[i-1].tok == token.RBRACK:
			return true // a cell store writes a by-value array this lane owns
		case t.tok == token.ASSIGN, t.tok == token.DEFINE:
			// Only a whole-array value claims the lane. A scalar assignment
			// (`r = 0`) or a cell read (`n := a[i]`) belongs to the
			// mathematical array lane, as does a contract clause alone.
			if wholeArrayValue(ts, i+1, arrays) {
				return true
			}
		}
	}
	return false
}

// arrayTypeAt reports whether `[N]int` starts at ts[i].
func arrayTypeAt(ts []rawToken, i int) bool {
	return i+3 < len(ts) && ts[i].tok == token.LBRACK && ts[i+1].tok == token.INT && ts[i+2].tok == token.RBRACK && ts[i+3].tok == token.IDENT && ts[i+3].lit == "int"
}

// arrayNames collects the names a source declares with a fixed array type
// (`a [2]int`, `a, b [2]int`). Locals bound by `:=` need no entry: binding a
// whole array already claims the lane.
func arrayNames(ts []rawToken) map[string]bool {
	names := make(map[string]bool)
	for i := range ts {
		if !arrayTypeAt(ts, i) {
			continue
		}
		for j := i - 1; j >= 0 && ts[j].tok == token.IDENT; j -= 2 {
			names[ts[j].lit] = true
			if j == 0 || ts[j-1].tok != token.COMMA {
				break
			}
		}
	}
	return names
}

// wholeArrayValue reports whether the expression at ts[i] is an array value,
// an `[N]int{...}` literal or a declared array name, and not a cell of one.
func wholeArrayValue(ts []rawToken, i int, arrays map[string]bool) bool {
	if i >= len(ts) {
		return false
	}
	end := i
	if arrayTypeAt(ts, i) {
		end = i + 4
		for depth := 0; end < len(ts); end++ {
			if ts[end].tok == token.LBRACE {
				depth++
			} else if ts[end].tok == token.RBRACE {
				depth--
			}
			if depth == 0 {
				break
			}
		}
	} else if ts[i].tok != token.IDENT || !arrays[ts[i].lit] {
		return false
	}
	return end+1 >= len(ts) || ts[end+1].tok != token.LBRACK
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
		// Newest first: each snapshot of a block includes the earlier edits.
		for _, r := range slices.Backward(restore) {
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
	_, err = cfg.Check("nativegobra/"+file.Name.Name, fset, []*ast.File{file}, info)
	undo()
	if err != nil {
		return nil, err
	}
	decls, err := attachContracts(file, annotations, info, pos)
	if err != nil {
		return nil, err
	}
	p := &Program{Package: file.Name.Name, Files: []string{name}}
	for _, d := range file.Decls {
		fn := d.(*ast.FuncDecl)
		f, err := lowerArrayLocalFunction(fn, assertionAt, info, fset, width, decls)
		if err != nil {
			return nil, err
		}
		p.Functions = append(p.Functions, f)
	}
	for _, q := range assertionAt {
		return nil, unsupported(q.pos, "assertion is not a statement in a supported function")
	}
	if len(p.Functions) == 0 {
		return nil, unsupported(pos(file.Pos()), "no functions to verify")
	}
	return p, nil
}

// attachContracts gives each declaration only the clauses written directly
// before it. A clause that belongs to no declaration is an error, never a
// silently dropped or borrowed obligation.
func attachContracts(file *ast.File, all []localAnnotation, info *types.Info, pos func(token.Pos) token.Position) (map[types.Object][]localAnnotation, error) {
	out := make(map[types.Object][]localAnnotation, len(file.Decls))
	next := 0
	for _, d := range file.Decls {
		fn := d.(*ast.FuncDecl)
		start, end := pos(fn.Pos()).Offset, pos(fn.End()).Offset
		var own []localAnnotation
		for ; next < len(all) && all[next].pos.Offset < end; next++ {
			q := all[next]
			if q.kind == "assert" {
				continue // checked where it stands in the body, never a contract
			}
			if q.pos.Offset >= start {
				return nil, unsupported(q.pos, "%s clause inside a declaration", q.kind)
			}
			own = append(own, q)
		}
		out[info.Defs[fn.Name]] = own
	}
	if next < len(all) {
		return nil, unsupported(all[next].pos, "%s clause has no function declaration", all[next].kind)
	}
	return out, nil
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

func lowerArrayLocalFunction(fn *ast.FuncDecl, assertions map[int]localAnnotation, info *types.Info, fset *token.FileSet, width int, decls map[types.Object][]localAnnotation) (Function, error) {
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
	st := &arrayLocalState{f: &f, fset: fset, info: info, values: map[types.Object]localValue{}, sig: sig, assumed: truth(true), width: width, decls: decls}
	for i := 0; i < sig.Params().Len(); i++ {
		v := sig.Params().At(i)
		if !validQuantName(v.Name()) {
			return fail(v.Pos(), "parameters need stable names")
		}
		x, err := st.freshInput(v)
		if err != nil {
			return Function{}, err
		}
		st.values[v] = x
	}
	for i := 0; i < sig.Results().Len(); i++ {
		v := sig.Results().At(i)
		if !validQuantName(v.Name()) {
			return fail(v.Pos(), "array results need stable names")
		}
		x, err := st.zero(v)
		if err != nil {
			return Function{}, err
		}
		st.values[v] = x
	}
	// Contracts name the immutable input parameters. The body works on local
	// copies, so a store to a parameter is invisible to `ensures`.
	entry := localNames{}
	for i := 0; i < sig.Params().Len(); i++ {
		entry.add(st, sig.Params().At(i))
	}
	var ensures []localAnnotation
	for _, q := range decls[info.Defs[fn.Name]] {
		if q.kind == "ensures" {
			ensures = append(ensures, q)
			continue
		}
		y, err := entry.lower(q, width)
		if err != nil {
			return Function{}, err
		}
		f.Assumptions = append(f.Assumptions, y)
	}
	if err := st.stmts(fn.Body.List, assertions); err != nil {
		return Function{}, err
	}
	for i := 0; i < sig.Results().Len(); i++ {
		entry.add(st, sig.Results().At(i))
	}
	for _, q := range ensures {
		y, err := entry.lower(q, width)
		if err != nil {
			return Function{}, err
		}
		st.goal(y, "postcondition", q.pos, "")
	}
	if len(f.Goals) == 0 {
		return fail(fn.Pos(), "array local function has no verification conditions")
	}
	return f, nil
}

// localValue is an int or a fixed array of values, with its int cells laid
// out flat in index order. Cells are never mutated, so slices may be shared.
type localValue struct {
	typ   types.Type
	cells []*Expr
}

// localCells is the number of int cells in t, or 0 when t is unsupported.
func localCells(t types.Type) int64 {
	if t == types.Typ[types.Int] {
		return 1
	}
	a, ok := t.(*types.Array)
	if !ok || a.Len() < 1 || a.Len() > maxLocalArray {
		return 0
	}
	n := localCells(a.Elem()) * a.Len()
	if n > maxLocalArray {
		return 0
	}
	return n
}

// at selects element n of an array value.
func (v localValue) at(n int64) localValue {
	elem := v.typ.(*types.Array).Elem()
	size := localCells(elem)
	return localValue{elem, v.cells[n*size : (n+1)*size]}
}

// arrayLocalState is the current by-value binding environment of one
// function. Bindings are replaced, never mutated.
type arrayLocalState struct {
	f       *Function
	fset    *token.FileSet
	info    *types.Info
	values  map[types.Object]localValue
	sig     *types.Signature
	width   int
	decls   map[types.Object][]localAnnotation
	assumed *Expr // callee postconditions established before this point
}

// goal records an obligation under exactly the callee postconditions that
// precede it. They are not function-wide assumptions: a call's own `ensures`
// must never help discharge its `requires` or anything earlier.
func (s *arrayLocalState) goal(y *Expr, reason string, at token.Position, callee string) {
	s.f.Goals = append(s.f.Goals, Goal{Condition: implies(s.assumed, y), Reason: reason, Position: at, Callee: callee})
}

// localNames is what one clause may mention, by source name.
type localNames map[string]localValue

// add binds a variable's current value in s.
func (n localNames) add(s *arrayLocalState, v types.Object) {
	if x, ok := s.values[v]; ok {
		n[v.Name()] = x
	}
}

func (n localNames) lower(q localAnnotation, width int) (*Expr, error) {
	x, err := parser.ParseExpr(q.arg)
	if err != nil {
		return nil, unsupported(q.pos, "array contract syntax: %v", err)
	}
	y, err := lowerLocalClauseExpr(x, n, width)
	if err != nil {
		return nil, unsupported(q.pos, "array contract: %v", err)
	}
	if y.Width != 0 {
		return nil, unsupported(q.pos, "%s needs a Boolean expression", q.kind)
	}
	return y, nil
}

func (s *arrayLocalState) position(p token.Pos) token.Position { return s.fset.PositionFor(p, false) }

func (s *arrayLocalState) fail(p token.Pos, format string, a ...any) error {
	return unsupported(s.position(p), format, a...)
}

// zero is the initial value of a result or an uninitialized local.
func (s *arrayLocalState) zero(v types.Object) (localValue, error) {
	n := localCells(v.Type())
	if n == 0 {
		return localValue{}, s.fail(v.Pos(), "%s has unsupported type %s", v.Name(), v.Type())
	}
	xs := make([]*Expr, n)
	for i := range xs {
		xs[i] = initializerNumber(0)
	}
	return localValue{v.Type(), xs}, nil
}

// freshInput declares unconstrained cells for a parameter.
func (s *arrayLocalState) freshInput(v types.Object) (localValue, error) {
	n := localCells(v.Type())
	if n == 0 || n > maxRawArray {
		return localValue{}, s.fail(v.Pos(), "parameter %s has unsupported type %s", v.Name(), v.Type())
	}
	xs := make([]*Expr, n)
	for i := range xs {
		name := v.Name()
		if v.Type() != types.Typ[types.Int] {
			name += "#" + strconv.Itoa(i)
		}
		xs[i] = initializerVariable(name)
	}
	s.f.Inputs = append(s.f.Inputs, xs...)
	return localValue{v.Type(), xs}, nil
}

// value lowers an expression of type t: an int literal, a named value, a
// constant-index selection, an array literal, or a call.
func (s *arrayLocalState) value(e ast.Expr, t types.Type) (localValue, error) {
	var out localValue
	var err error
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		v, ok := s.values[s.info.Uses[x]]
		if !ok {
			return out, s.fail(e.Pos(), "unsupported array value name %q", x.Name)
		}
		out = v
	case *ast.IndexExpr:
		out, err = s.selected(x)
	case *ast.CompositeLit:
		out, err = s.literal(x)
	case *ast.CallExpr:
		var ok bool
		if out, ok, err = s.call(x); err == nil && !ok {
			err = s.fail(e.Pos(), "call has no value")
		}
	default:
		n, ok := initializerIntLiteral(e)
		if !ok {
			return out, s.fail(e.Pos(), "unsupported array value expression %T", x)
		}
		out = localValue{types.Typ[types.Int], []*Expr{initializerNumber(n)}}
	}
	if err == nil && !types.Identical(out.typ, t) {
		err = s.fail(e.Pos(), "value of type %s where %s is needed", out.typ, t)
	}
	return out, err
}

func (s *arrayLocalState) literal(lit *ast.CompositeLit) (localValue, error) {
	t := s.info.TypeOf(lit)
	a, ok := t.(*types.Array)
	if !ok || localCells(t) == 0 {
		return localValue{}, s.fail(lit.Pos(), "unsupported literal type %s", t)
	}
	if int64(len(lit.Elts)) != a.Len() {
		return localValue{}, s.fail(lit.Pos(), "array literal must have exactly %d positional elements", a.Len())
	}
	out := localValue{typ: t}
	for _, el := range lit.Elts {
		if _, keyed := el.(*ast.KeyValueExpr); keyed {
			return localValue{}, s.fail(el.Pos(), "keyed array literal is unsupported")
		}
		v, err := s.value(el, a.Elem())
		if err != nil {
			return localValue{}, err
		}
		out.cells = append(out.cells, v.cells...)
	}
	return out, nil
}

// selected reads `x[k]` with a constant k and records a bounds obligation.
func (s *arrayLocalState) selected(idx *ast.IndexExpr) (localValue, error) {
	base, err := s.value(idx.X, s.info.TypeOf(idx.X))
	if err != nil {
		return localValue{}, err
	}
	n, err := s.index(idx, base.typ)
	if err != nil {
		return localValue{}, err
	}
	return base.at(n), nil
}

func (s *arrayLocalState) index(idx *ast.IndexExpr, base types.Type) (int64, error) {
	a, ok := base.(*types.Array)
	if !ok {
		return 0, s.fail(idx.Pos(), "indexed base must be an array")
	}
	n, ok := initializerIntLiteral(idx.Index)
	if !ok {
		return 0, s.fail(idx.Index.Pos(), "array local index must be an integer constant")
	}
	if n < 0 || n >= a.Len() {
		return 0, s.fail(idx.Index.Pos(), "constant index %d is outside [0:%d]", n, a.Len())
	}
	s.recordBounds(n, a.Len(), idx.Pos())
	return n, nil
}

func (s *arrayLocalState) recordBounds(n, length int64, at token.Pos) {
	index, limit := initializerNumber(n), initializerNumber(length)
	s.goal(and(boolean("ge", index, initializerNumber(0)), boolean("lt", index, limit)), "array index bounds", s.position(at), "")
}

// store performs `x[i][j] = v`: the whole binding is replaced by an updated
// by-value copy; no aliasing is possible because bindings are values.
func (s *arrayLocalState) store(target *ast.IndexExpr, rhs ast.Expr) error {
	var path []*ast.IndexExpr
	root := ast.Expr(target)
	for {
		idx, ok := ast.Unparen(root).(*ast.IndexExpr)
		if !ok {
			break
		}
		path = append(path, idx)
		root = idx.X
	}
	id, ok := ast.Unparen(root).(*ast.Ident)
	if !ok {
		return s.fail(target.Pos(), "assignment target must be a named array")
	}
	obj := s.info.Uses[id]
	old, ok := s.values[obj]
	if !ok {
		return s.fail(target.Pos(), "%q is not a bound array local", id.Name)
	}
	typ, offset := old.typ, int64(0)
	for _, idx := range slices.Backward(path) {
		n, err := s.index(idx, typ)
		if err != nil {
			return err
		}
		typ = typ.(*types.Array).Elem()
		offset += n * localCells(typ)
	}
	v, err := s.value(rhs, typ)
	if err != nil {
		return err
	}
	cells := slices.Clone(old.cells)
	copy(cells[offset:], v.cells)
	s.values[obj] = localValue{old.typ, cells}
	return nil
}

func (s *arrayLocalState) bind(v types.Object, rhs ast.Expr) error {
	x, err := s.value(rhs, v.Type())
	if err != nil {
		return err
	}
	s.values[v] = x
	return nil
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
			if len(v.Values) == 1 {
				if err := s.bind(obj, v.Values[0]); err != nil {
					return err
				}
				continue
			}
			fresh, err := s.zero(obj)
			if err != nil {
				return err
			}
			s.values[obj] = fresh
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
			if _, _, err := s.call(call); err != nil {
				return err
			}
		case *ast.ReturnStmt:
			if len(x.Results) != 0 && len(x.Results) != s.sig.Results().Len() {
				return s.fail(st.Pos(), "return arity mismatch")
			}
			// Every operand is read before any result is assigned.
			next := make([]localValue, len(x.Results))
			for k, r := range x.Results {
				v, err := s.value(r, s.sig.Results().At(k).Type())
				if err != nil {
					return err
				}
				next[k] = v
			}
			for k, v := range next {
				s.values[s.sig.Results().At(k)] = v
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

// call lowers a call to a function declared in the same file and returns its
// single result, if it has one. The callee is verified separately; here its
// requires are checked and its ensures are assumed from this point on. Array
// arguments are passed by value, so the callee cannot alias the caller's
// binding.
func (s *arrayLocalState) call(call *ast.CallExpr) (result localValue, hasResult bool, err error) {
	id, ok := ast.Unparen(call.Fun).(*ast.Ident)
	if !ok || call.Ellipsis.IsValid() {
		return result, false, s.fail(call.Pos(), "only direct calls are supported with array locals")
	}
	fn, ok := s.info.Uses[id].(*types.Func)
	if !ok || fn.Pkg() == nil {
		return result, false, s.fail(call.Pos(), "%q is not a function", id.Name)
	}
	sig := fn.Type().(*types.Signature)
	if sig.Variadic() || sig.Results().Len() > 1 || len(call.Args) != sig.Params().Len() {
		return result, false, s.fail(call.Pos(), "only calls with at most one result and matching arguments are supported")
	}
	clauses, ok := s.decls[fn]
	if !ok {
		return result, false, s.fail(call.Pos(), "callee %q has no declaration in this file", id.Name)
	}
	names := localNames{}
	for i, a := range call.Args {
		v := sig.Params().At(i)
		x, err := s.value(a, v.Type())
		if err != nil {
			return result, false, err
		}
		names[v.Name()] = x
	}
	for _, q := range clauses {
		if q.kind != "requires" {
			continue
		}
		y, err := names.lower(q, s.width)
		if err != nil {
			return result, false, err
		}
		s.goal(y, "callee precondition: "+id.Name, s.position(call.Pos()), id.Name)
	}
	// Read a result slot only through the production guard: a void callee
	// has an empty result tuple, and indexing it is the nil dereference
	// this guard exists to prevent.
	if index, ok := guard.ResultIndex(sig.Results().Len()); ok {
		res := sig.Results().At(index)
		if result, err = s.freshResult(call, id.Name, res.Type()); err != nil {
			return result, false, err
		}
		names[res.Name()], hasResult = result, true
	}
	// The body is proved separately; the Prover refuses this caller's proof
	// until it is, whether or not the callee returns a value.
	s.f.Dependencies = append(s.f.Dependencies, id.Name)
	for _, q := range clauses {
		if q.kind != "ensures" {
			continue
		}
		y, err := names.lower(q, s.width)
		if err != nil {
			return result, false, err
		}
		s.assumed = and(s.assumed, y)
	}
	return result, hasResult, nil
}

// freshResult declares unconstrained cells for one call. The names are unique
// per call, so two calls can never share or contradict each other's result.
func (s *arrayLocalState) freshResult(call *ast.CallExpr, callee string, t types.Type) (localValue, error) {
	n := localCells(t)
	if n == 0 || n > maxRawArray {
		return localValue{}, s.fail(call.Pos(), "unsupported callee result type %s", t)
	}
	base := fmt.Sprintf("$call%d:%s#", len(s.f.CallResults)+1, callee)
	xs := make([]*Expr, n)
	for i := range xs {
		xs[i] = initializerVariable(base + strconv.Itoa(i))
	}
	s.f.CallResults = append(s.f.CallResults, xs...)
	return localValue{t, xs}, nil
}

// lowerLocalClauseValue resolves a name or a constant-index selection to its
// value; ok is false when the expression has another shape.
func lowerLocalClauseValue(e ast.Expr, names localNames) (v localValue, ok bool, err error) {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		v, ok = names[x.Name]
		return v, ok, nil
	case *ast.IndexExpr:
		base, ok, err := lowerLocalClauseValue(x.X, names)
		if err != nil {
			return v, false, err
		}
		if !ok {
			return v, false, fmt.Errorf("indexed base must be a known array")
		}
		a, ok := base.typ.(*types.Array)
		if !ok {
			return v, false, fmt.Errorf("indexed base is not an array")
		}
		n, ok := initializerIntLiteral(x.Index)
		if !ok {
			return v, false, fmt.Errorf("array index must be an integer constant")
		}
		if n < 0 || n >= a.Len() {
			return v, false, fmt.Errorf("array index %d is out of bounds for length %d", n, a.Len())
		}
		return base.at(n), true, nil
	}
	return v, false, nil
}

// lowerLocalClauseExpr lowers a Boolean clause over named scalars, array
// cells at constant indices, and integer literals, using mathematical
// (unbounded) arithmetic. It resolves names through the supplied maps, so
// it never depends on type-checker object identity for re-parsed text.
func lowerLocalClauseExpr(e ast.Expr, names localNames, width int) (*Expr, error) {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		switch x.Name {
		case "true":
			return truth(true), nil
		case "false":
			return truth(false), nil
		}
		if _, ok := names[x.Name]; !ok {
			return nil, fmt.Errorf("undefined name %q", x.Name)
		}
		return lowerLocalClauseInt(x, names)
	case *ast.BasicLit:
		if n, ok := initializerIntLiteral(x); ok {
			return initializerNumber(n), nil
		}
		return nil, fmt.Errorf("unsupported literal %s", x.Value)
	case *ast.IndexExpr:
		return lowerLocalClauseInt(x, names)
	case *ast.UnaryExpr:
		a, err := lowerLocalClauseExpr(x.X, names, width)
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
			ay, aok, err := lowerLocalClauseValue(x.X, names)
			if err != nil {
				return nil, err
			}
			by, bok, err := lowerLocalClauseValue(x.Y, names)
			if err != nil {
				return nil, err
			}
			if aok && ay.typ != types.Typ[types.Int] || bok && by.typ != types.Typ[types.Int] {
				if !aok || !bok || !types.Identical(ay.typ, by.typ) {
					return nil, fmt.Errorf("array equality needs two arrays of one type")
				}
				y := truth(true)
				for i := range ay.cells {
					y = and(y, boolean("eq", ay.cells[i], by.cells[i]))
				}
				if op == "ne" {
					y = not(y)
				}
				return y, nil
			}
		}
		a, err := lowerLocalClauseExpr(x.X, names, width)
		if err != nil {
			return nil, err
		}
		b, err := lowerLocalClauseExpr(x.Y, names, width)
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
		arg, ok, err := lowerLocalClauseValue(x.Args[0], names)
		if err != nil {
			return nil, err
		}
		a, isArray := arg.typ.(*types.Array)
		if !ok || !isArray {
			return nil, fmt.Errorf("%s needs a known array", id.Name)
		}
		return initializerNumber(a.Len()), nil
	}
	return nil, fmt.Errorf("unsupported clause expression %T", ast.Unparen(e))
}

// lowerLocalClauseInt lowers a selection that must denote one integer.
func lowerLocalClauseInt(e ast.Expr, names localNames) (*Expr, error) {
	v, ok, err := lowerLocalClauseValue(e, names)
	if err != nil {
		return nil, err
	}
	if !ok || v.typ != types.Typ[types.Int] {
		return nil, fmt.Errorf("an array is only supported in an equality")
	}
	return v.cells[0], nil
}

func (s *arrayLocalState) assertion(q localAnnotation) error {
	now := localNames{}
	for v := range s.values {
		now.add(s, v)
	}
	y, err := now.lower(q, s.width)
	if err != nil {
		return err
	}
	s.goal(y, "assertion", q.pos, "")
	return nil
}

// endsWithReturn reports whether a statement is a `return` at this level
// (a block or if-statement ending in return does not count: Go still
// requires a trailing return for named results).
func endsWithReturn(st ast.Stmt) bool {
	_, ok := st.(*ast.ReturnStmt)
	return ok
}
