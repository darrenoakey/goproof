package front

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"math/big"
	"slices"

	"github.com/darrenoakey/goproof/internal/nativegobra/heap"
)

// This lane admits straight-line functions over *int cells whose contracts use
// `perm` values: ghost parameters and variables, writePerm, noPerm, perm(e),
// fractions, and linear arithmetic. As in Gobra, `/` between integers is a
// fraction where a permission is expected and truncates everywhere else.
//
// A permission is an exact rational linear form over the ghost parameters. For
// the solver, parameter p is P/D with one shared integer D >= 1. A comparison
// of forms is then a homogeneous integer one, which has a solution exactly
// when the rational one does. Cell contents are not modelled: a value read
// from a cell may be stored or returned, and any other use is refused.

func rawPermStart(ts []rawToken) bool {
	return slices.ContainsFunc(ts, func(t rawToken) bool {
		return t.tok == token.IDENT && (t.lit == "perm" || t.lit == "writePerm" || t.lit == "noPerm")
	})
}

const maxPermNames = 3 // pointers, and ghost parameters, per function

// permForm is coefficients of the ghost parameters, after a constant at 0.
type permForm []*big.Rat

func (a permForm) combine(b permForm, k *big.Rat) permForm {
	out := make(permForm, len(a))
	for i := range a {
		out[i] = new(big.Rat).Add(a[i], new(big.Rat).Mul(k, b[i]))
	}
	return out
}

func (a permForm) scale(k *big.Rat) permForm {
	out := make(permForm, len(a))
	for i := range a {
		out[i] = new(big.Rat).Mul(k, a[i])
	}
	return out
}

type permKind int

const (
	permInt   permKind = iota + 1 // a known integer
	permValue                     // a permission
	permCell                      // an integer that is not modelled
)

type permTerm struct {
	kind permKind
	typ  string // integer type name, "" when untyped
	n    *big.Int
	form permForm
}

type permLane struct {
	fset      *token.FileSet
	ghosts    map[int]token.Position // `ghost`, by the offset of the next token
	contracts map[*ast.FuncDecl][]localAnnotation
	asserts   map[int]localAnnotation
	pure      map[string]*ast.FuncDecl
	used      map[int]bool // offsets of the ghost marks and assertions lowered
}

func (l *permLane) fail(p token.Pos, format string, a ...any) error {
	return unsupported(l.fset.PositionFor(p, false), format, a...)
}

func loadRawPerm(name string, src []byte, ts []rawToken, opts RawOptions) (*Program, error) {
	if opts.Overflow || opts.Int32 {
		return nil, unsupported(ts[0].pos, "perm values require default mathematical mode")
	}
	body, clauses, sharing, err := rawArrayLocalReads(src, ts)
	if err != nil {
		return nil, err
	}
	for _, at := range sharing.marked {
		return nil, unsupported(at, "shared variables are unsupported with perm values")
	}
	for _, names := range sharing.params {
		return nil, unsupported(names[0].pos, "shared parameters are unsupported with perm values")
	}
	l := &permLane{ghosts: map[int]token.Position{}, asserts: map[int]localAnnotation{}, pure: map[string]*ast.FuncDecl{}, used: map[int]bool{}}
	pure := map[int]bool{}
	for i, t := range ts {
		if t.tok != token.IDENT || body[t.pos.Offset] == ' ' || t.lit != "ghost" && t.lit != "pure" {
			continue // blanked tokens belong to a clause
		}
		next := ts[i+1]
		blank(body, t)
		if t.lit == "ghost" {
			if next.tok == token.IDENT && next.lit == "pure" {
				next = ts[i+2]
				pure[next.pos.Offset] = true
			}
			l.ghosts[next.pos.Offset] = t.pos
		} else if i == 0 || ts[i-1].lit != "ghost" || next.tok != token.FUNC {
			return nil, unsupported(t.pos, "only `ghost pure func` is supported")
		}
	}
	l.fset = token.NewFileSet()
	file, err := parser.ParseFile(l.fset, name, body, parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	if len(file.Decls) == 0 || len(file.Decls) > 32 {
		return nil, l.fail(file.Pos(), "function count outside admitted range")
	}
	seen := map[string]bool{}
	for _, d := range file.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || fn.Recv != nil || fn.Body == nil || fn.Type.TypeParams != nil || !validQuantName(fn.Name.Name) || seen[fn.Name.Name] {
			return nil, l.fail(d.Pos(), "perm values need ordinary, distinctly named functions")
		}
		seen[fn.Name.Name] = true
		if at := l.fset.PositionFor(fn.Pos(), false).Offset; pure[at] {
			l.pure[fn.Name.Name] = fn
			l.used[at] = true
		}
	}
	for _, q := range clauses {
		if q.kind == "assert" {
			l.asserts[q.pos.Offset] = q
		}
	}
	if l.contracts, err = clausesByFunction(file, clauses, func(p token.Pos) token.Position { return l.fset.PositionFor(p, false) }); err != nil {
		return nil, err
	}
	p := &Program{Package: file.Name.Name, Files: []string{name}}
	for _, d := range file.Decls {
		f, err := l.lower(d.(*ast.FuncDecl), seen)
		if err != nil {
			return nil, err
		}
		p.Functions = append(p.Functions, f)
	}
	for next, at := range l.ghosts {
		if !l.used[next] {
			return nil, unsupported(at, "unsupported use of ghost")
		}
	}
	for at, q := range l.asserts {
		if !l.used[at] {
			return nil, unsupported(q.pos, "assertion is not a statement in a supported function")
		}
	}
	return p, nil
}

// permFunction lowers one function. It is run once per aliasing of the pointers.
type permFunction struct {
	*permLane
	fn       *ast.FuncDecl
	reserved map[string]bool // names a local may not take
	pointers map[string]int
	params   []string // ghost perm parameters, in order
	scaled   []*Expr  // D, then the numerator of each parameter
	vars     map[string]permTerm
	calls    []string
	tooWide  bool // some comparison was not expressible; the function is refused

	cells []int // cell of each pointer, 0 for nil
	held  map[int]permForm
	path  *Expr // everything `requires` has said so far
	goals []Goal
}

func (l *permLane) lower(fn *ast.FuncDecl, functions map[string]bool) (Function, error) {
	at := l.fset.PositionFor(fn.Pos(), false)
	f := Function{Name: fn.Name.Name, Position: at, Mathematical: true}
	s := &permFunction{permLane: l, fn: fn, reserved: functions, pointers: map[string]int{}}
	inputs, err := s.signature()
	if err != nil {
		return f, err
	}
	d := initializerVariable("(common denominator)")
	s.scaled = []*Expr{d}
	for _, p := range s.params {
		s.scaled = append(s.scaled, initializerVariable(p+" (numerator)"))
	}
	var cells []*Expr
	for _, name := range inputs {
		cells = append(cells, initializerVariable(name+" (cell, 0 is nil)"))
	}
	f.Inputs = slices.Concat(cells, s.scaled)
	for _, layout := range heap.Layouts(len(cells)) {
		c := Case{Assumptions: []*Expr{boolean("ge", d, initializerNumber(1))}}
		for i, cell := range cells {
			c.Assumptions = append(c.Assumptions, boolean("eq", cell, initializerNumber(int64(layout.References[i]))))
		}
		s.cells, s.path, s.held = layout.References, truth(true), map[int]permForm{}
		s.vars, s.goals = map[string]permTerm{}, nil
		if c.Entry, err = s.run(); err != nil {
			return f, err
		}
		if c.Goals = s.goals; len(c.Goals) == 0 {
			c.Goals = []Goal{{Condition: truth(true), Reason: "permission postcondition", Position: at}}
		}
		f.Cases = append(f.Cases, c)
	}
	if s.tooWide {
		return f, l.fail(fn.Pos(), "permission arithmetic exceeds the admitted coefficient size")
	}
	f.Dependencies = s.calls
	return f, nil
}

// signature admits *int pointers, int values, ghost perm values, and at most
// one unnamed int result. A ghost pure function takes nothing.
func (s *permFunction) signature() (pointers []string, err error) {
	names := map[string]bool{}
	for _, field := range s.fn.Type.Params.List {
		at := s.fset.PositionFor(field.Pos(), false).Offset
		_, ghost := s.ghosts[at]
		s.used[at] = s.used[at] || ghost
		star, isPointer := field.Type.(*ast.StarExpr)
		base := field.Type
		if isPointer {
			base = star.X
		}
		isPerm := identNamed(base, "perm")
		if !isPerm && !identNamed(base, "int") || isPerm && isPointer || isPerm != ghost || len(field.Names) == 0 {
			return nil, s.fail(field.Pos(), "parameters must be *int, int, or ghost perm")
		}
		for _, id := range field.Names {
			if !validQuantName(id.Name) || names[id.Name] || s.reserved[id.Name] {
				return nil, s.fail(id.Pos(), "parameters need distinct stable names")
			}
			names[id.Name] = true
			switch {
			case isPointer:
				s.pointers[id.Name] = len(pointers)
				pointers = append(pointers, id.Name)
			case isPerm:
				s.params = append(s.params, id.Name)
			}
		}
	}
	if len(pointers) > maxPermNames || len(s.params) > maxPermNames {
		return nil, s.fail(s.fn.Pos(), "too many pointer or perm parameters")
	}
	want, results := "int", s.fn.Type.Results
	if s.pure[s.fn.Name.Name] != nil {
		want = "perm"
		if len(names) != 0 || results == nil || len(s.contracts[s.fn]) != 0 {
			return nil, s.fail(s.fn.Pos(), "a ghost pure function must take nothing, return perm, and have no contract")
		}
	}
	if results != nil && (len(results.List) != 1 || len(results.List[0].Names) != 0 || !identNamed(results.List[0].Type, want)) {
		return nil, s.fail(results.Pos(), "the result must be one unnamed %s", want)
	}
	return pointers, nil
}

func identNamed(e ast.Expr, name string) bool {
	id, ok := e.(*ast.Ident)
	return ok && id.Name == name
}

// run executes the function for one aliasing and returns its entry condition.
func (s *permFunction) run() (*Expr, error) {
	for i, name := range s.params {
		form := s.constant(new(big.Rat))
		form[i+1].SetInt64(1)
		s.vars[name] = permTerm{kind: permValue, form: form}
	}
	for _, field := range s.fn.Type.Params.List {
		if identNamed(field.Type, "int") {
			for _, id := range field.Names {
				s.vars[id.Name] = permTerm{kind: permCell, typ: "int"}
			}
		}
	}
	clauses := s.contracts[s.fn]
	for _, q := range clauses {
		if q.kind == "requires" {
			if err := s.clause(q); err != nil {
				return nil, err
			}
		}
	}
	entry := s.path
	if s.pure[s.fn.Name.Name] != nil {
		_, err := s.pureResult(s.fn)
		return entry, err
	}
	list := s.fn.Body.List
	for i, st := range list {
		if r, ok := st.(*ast.ReturnStmt); ok {
			if i != len(list)-1 {
				return nil, s.fail(st.Pos(), "statements after return are unsupported")
			}
			if (len(r.Results) == 1) != (s.fn.Type.Results != nil) || len(r.Results) > 1 {
				return nil, s.fail(st.Pos(), "return arity mismatch")
			}
			for _, e := range r.Results {
				if err := s.stored(e, st.Pos()); err != nil {
					return nil, err
				}
			}
			break
		}
		if i == len(list)-1 && s.fn.Type.Results != nil {
			return nil, s.fail(st.Pos(), "missing return")
		}
		if err := s.statement(st); err != nil {
			return nil, err
		}
	}
	if len(list) == 0 && s.fn.Type.Results != nil {
		return nil, s.fail(s.fn.Pos(), "missing return")
	}
	// Contracts name parameters only. Parameters never change in this subset;
	// locals must not be visible.
	for name := range s.vars {
		if !s.isParameter(name) {
			delete(s.vars, name)
		}
	}
	for _, q := range clauses {
		if q.kind == "ensures" {
			if err := s.clause(q); err != nil {
				return nil, err
			}
		}
	}
	return entry, nil
}

func (s *permFunction) isParameter(name string) bool {
	for _, field := range s.fn.Type.Params.List {
		if slices.ContainsFunc(field.Names, func(id *ast.Ident) bool { return id.Name == name }) {
			return true
		}
	}
	return false
}

// goal records one obligation under what requires has said so far. There is no
// branching, so every aliasing records the same obligations in the same order.
func (s *permFunction) goal(y *Expr, reason string, at token.Position) {
	s.goals = append(s.goals, Goal{Condition: implies(s.path, y), Reason: reason, Position: at})
}

// clause takes the conjuncts of one contract clause in order. `requires` adds
// to what is held and known. `ensures` gives permission away.
func (s *permFunction) clause(q localAnnotation) error {
	x, err := parser.ParseExpr(q.arg)
	if err != nil {
		return unsupported(q.pos, "contract syntax: %v", err)
	}
	var walk func(e ast.Expr) error
	walk = func(e ast.Expr) error {
		e = ast.Unparen(e)
		if b, ok := e.(*ast.BinaryExpr); ok && b.Op == token.LAND {
			if err := walk(b.X); err != nil {
				return err
			}
			return walk(b.Y)
		}
		call, ok := e.(*ast.CallExpr)
		if !ok || !identNamed(call.Fun, "acc") {
			y, err := s.pureBool(e)
			if err != nil {
				return unsupported(q.pos, "contract: %v", err)
			}
			if q.kind == "requires" {
				s.path = and(s.path, y)
			} else {
				s.goal(y, "permission postcondition", q.pos)
			}
			return nil
		}
		cell, amount, err := s.access(call)
		if err != nil {
			return unsupported(q.pos, "contract: %v", err)
		}
		zero, one := s.constant(new(big.Rat)), s.constant(big.NewRat(1, 1))
		known := s.compare("ge", amount, zero)
		s.goal(known, "contract is not well-formed: negative permission", q.pos)
		if q.kind == "requires" {
			s.held[cell] = s.holding(cell).combine(amount, big.NewRat(1, 1))
			limit := one
			if cell == 0 {
				limit = zero
			}
			s.path = and(and(s.path, known), s.compare("le", s.held[cell], limit))
			return nil
		}
		s.goal(s.compare("le", amount, s.holding(cell)), "permission postcondition acc exceeds held permission", q.pos)
		s.held[cell] = s.holding(cell).combine(amount, big.NewRat(-1, 1))
		return nil
	}
	return walk(x)
}

func (s *permFunction) access(call *ast.CallExpr) (int, permForm, error) {
	if len(call.Args) < 1 || len(call.Args) > 2 || call.Ellipsis.IsValid() {
		return 0, nil, fmt.Errorf("expected acc(pointer) or acc(pointer, amount)")
	}
	id, ok := ast.Unparen(call.Args[0]).(*ast.Ident)
	if !ok {
		return 0, nil, fmt.Errorf("acc needs a pointer parameter")
	}
	i, ok := s.pointers[id.Name]
	if !ok {
		return 0, nil, fmt.Errorf("acc needs a pointer parameter")
	}
	if len(call.Args) == 1 {
		return s.cells[i], s.constant(big.NewRat(1, 1)), nil
	}
	amount, err := s.permission(call.Args[1])
	return s.cells[i], amount, err
}

func (s *permFunction) holding(cell int) permForm {
	if h := s.held[cell]; h != nil {
		return h
	}
	return s.constant(new(big.Rat))
}

func (s *permFunction) statement(st ast.Stmt) error {
	switch x := st.(type) {
	case *ast.ExprStmt:
		at := s.fset.PositionFor(st.Pos(), false).Offset
		q, ok := s.asserts[at]
		if !ok {
			return s.fail(st.Pos(), "unsupported statement with perm values")
		}
		s.used[at] = true
		e, err := parser.ParseExpr(q.arg)
		if err != nil {
			return unsupported(q.pos, "assertion syntax: %v", err)
		}
		y, err := s.pureBool(e)
		if err != nil {
			return unsupported(q.pos, "assertion: %v", err)
		}
		s.goal(y, "assertion", q.pos)
		return nil
	case *ast.AssignStmt:
		if len(x.Lhs) != 1 || len(x.Rhs) != 1 {
			return s.fail(st.Pos(), "parallel assignment is unsupported with perm values")
		}
		if star, ok := x.Lhs[0].(*ast.StarExpr); ok && x.Tok == token.ASSIGN {
			if err := s.stored(x.Rhs[0], st.Pos()); err != nil {
				return err
			}
			cell, err := s.pointer(star)
			if err != nil {
				return err
			}
			s.goal(s.compare("ge", s.holding(cell), s.constant(big.NewRat(1, 1))), "heap write needs full permission", s.fset.PositionFor(st.Pos(), false))
			return nil
		}
		id, ok := x.Lhs[0].(*ast.Ident)
		if !ok || x.Tok != token.DEFINE {
			return s.fail(st.Pos(), "only := and stores through a pointer are supported with perm values")
		}
		if star, ok := ast.Unparen(x.Rhs[0]).(*ast.StarExpr); ok {
			if err := s.readable(star, st.Pos()); err != nil {
				return err
			}
			return s.define(id, permTerm{kind: permCell, typ: "int"})
		}
		v, err := s.term(x.Rhs[0])
		if err != nil {
			return s.fail(x.Rhs[0].Pos(), "%v", err)
		}
		if v.kind == permInt && v.typ == "" {
			v.typ = "int"
		}
		return s.define(id, v)
	case *ast.DeclStmt:
		at := s.fset.PositionFor(st.Pos(), false).Offset
		d, ok := x.Decl.(*ast.GenDecl)
		if _, ghost := s.ghosts[at]; !ghost || !ok || d.Tok != token.VAR || d.Lparen.IsValid() {
			return s.fail(st.Pos(), "only `ghost var x perm = e` declarations are supported")
		}
		s.used[at] = true
		v := d.Specs[0].(*ast.ValueSpec)
		if len(v.Names) != 1 || len(v.Values) != 1 || !identNamed(v.Type, "perm") {
			return s.fail(st.Pos(), "only `ghost var x perm = e` declarations are supported")
		}
		form, err := s.expected(v.Values[0])
		if err != nil {
			return s.fail(v.Values[0].Pos(), "%v", err)
		}
		return s.define(v.Names[0], permTerm{kind: permValue, form: form})
	}
	return s.fail(st.Pos(), "unsupported statement %T with perm values", st)
}

func (s *permFunction) define(id *ast.Ident, v permTerm) error {
	_, taken := s.vars[id.Name]
	_, pointer := s.pointers[id.Name]
	if taken || pointer || s.reserved[id.Name] || !validQuantName(id.Name) {
		return s.fail(id.Pos(), "locals need new stable names")
	}
	s.vars[id.Name] = v
	return nil
}

func (s *permFunction) pointer(star *ast.StarExpr) (int, error) {
	if id, ok := ast.Unparen(star.X).(*ast.Ident); ok {
		if i, ok := s.pointers[id.Name]; ok {
			return s.cells[i], nil
		}
	}
	return 0, s.fail(star.Pos(), "only pointer parameters can be dereferenced")
}

func (s *permFunction) readable(star *ast.StarExpr, at token.Pos) error {
	cell, err := s.pointer(star)
	if err != nil {
		return err
	}
	s.goal(s.compare("gt", s.holding(cell), s.constant(new(big.Rat))), "heap read needs positive permission", s.fset.PositionFor(at, false))
	return nil
}

// stored checks an int that is written to a cell or returned.
func (s *permFunction) stored(e ast.Expr, at token.Pos) error {
	e = ast.Unparen(e)
	if star, ok := e.(*ast.StarExpr); ok {
		return s.readable(star, at)
	}
	if id, ok := e.(*ast.Ident); ok && s.vars[id.Name].kind == permCell {
		return nil
	}
	v, err := s.term(e)
	if err != nil {
		return s.fail(e.Pos(), "%v", err)
	}
	if v.kind != permInt || v.typ != "" && v.typ != "int" {
		return s.fail(e.Pos(), "an int value is needed here")
	}
	return nil
}

func (s *permFunction) constant(c *big.Rat) permForm {
	out := make(permForm, len(s.params)+1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	out[0].Set(c)
	return out
}

// compare states `a op b` over the scaled integers. Multiplying by the shared
// denominator, which is at least 1, does not change the relation.
func (s *permFunction) compare(op string, a, b permForm) *Expr {
	d := a.combine(b, big.NewRat(-1, 1))
	lcm := big.NewInt(1)
	for _, c := range d {
		g := new(big.Int).GCD(nil, nil, lcm, c.Denom())
		lcm.Mul(lcm, new(big.Int).Div(c.Denom(), g))
	}
	symbolic := false
	var sum *Expr
	for i, c := range d {
		n := new(big.Int).Mul(c.Num(), new(big.Int).Div(lcm, c.Denom()))
		if n.BitLen() > 40 {
			s.tooWide = true
			return truth(false)
		}
		if n.Sign() == 0 {
			continue
		}
		symbolic = symbolic || i > 0
		part := &Expr{Op: "mul", Width: 64, Signed: true, Exact: true, Args: []*Expr{initializerNumber(n.Int64()), s.scaled[i]}}
		if sum == nil {
			sum = part
		} else {
			sum = &Expr{Op: "add", Width: 64, Signed: true, Exact: true, Args: []*Expr{sum, part}}
		}
	}
	if !symbolic {
		return truth(ordered(op, d[0].Sign()))
	}
	return boolean(op, sum, initializerNumber(0))
}

// ordered decides `x op 0` from the sign of x.
func ordered(op string, sign int) bool {
	switch op {
	case "eq":
		return sign == 0
	case "ne":
		return sign != 0
	case "lt":
		return sign < 0
	case "le":
		return sign <= 0
	case "gt":
		return sign > 0
	default: // ge
		return sign >= 0
	}
}

// pureBool lowers a condition over permissions and known integers. If either
// side of a comparison is a permission, both are read as permissions.
func (s *permFunction) pureBool(e ast.Expr) (*Expr, error) {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		if x.Name == "true" || x.Name == "false" {
			return truth(x.Name == "true"), nil
		}
	case *ast.UnaryExpr:
		if x.Op == token.NOT {
			y, err := s.pureBool(x.X)
			if err != nil {
				return nil, err
			}
			return not(y), nil
		}
	case *ast.BinaryExpr:
		switch x.Op {
		case token.LAND, token.LOR:
			a, err := s.pureBool(x.X)
			if err != nil {
				return nil, err
			}
			b, err := s.pureBool(x.Y)
			if err != nil {
				return nil, err
			}
			if x.Op == token.LAND {
				return and(a, b), nil
			}
			return not(and(not(a), not(b))), nil
		case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
			op := binaryOps[x.Op]
			a, atyp, err := s.kindOf(x.X)
			if err != nil {
				return nil, err
			}
			b, btyp, err := s.kindOf(x.Y)
			if err != nil {
				return nil, err
			}
			if a == permInt && b == permInt {
				if _, err := mergeIntTypes(atyp, btyp); err != nil {
					return nil, err
				}
				m, err := s.integer(x.X)
				if err != nil {
					return nil, err
				}
				n, err := s.integer(x.Y)
				if err != nil {
					return nil, err
				}
				return truth(ordered(op, m.Cmp(n))), nil
			}
			m, err := s.permission(x.X)
			if err != nil {
				return nil, err
			}
			n, err := s.permission(x.Y)
			if err != nil {
				return nil, err
			}
			return s.compare(op, m, n), nil
		}
	}
	return nil, fmt.Errorf("unsupported condition")
}

func mergeIntTypes(a, b string) (string, error) {
	if a == "" || a == b {
		return b, nil
	}
	if b == "" {
		return a, nil
	}
	return "", fmt.Errorf("mismatched integer types %s and %s", a, b)
}

// kindOf is the type an expression has on its own, before any context.
func (s *permFunction) kindOf(e ast.Expr) (permKind, string, error) {
	switch x := ast.Unparen(e).(type) {
	case *ast.BasicLit:
		if x.Kind == token.INT {
			return permInt, "", nil
		}
	case *ast.Ident:
		if x.Name == "writePerm" || x.Name == "noPerm" {
			return permValue, "", nil
		}
		v, ok := s.vars[x.Name]
		if !ok {
			return 0, "", fmt.Errorf("undefined or unsupported name %q", x.Name)
		}
		if v.kind == permCell {
			return 0, "", fmt.Errorf("the value of %q is not modelled", x.Name)
		}
		return v.kind, v.typ, nil
	case *ast.CallExpr:
		id, ok := x.Fun.(*ast.Ident)
		if !ok || x.Ellipsis.IsValid() {
			break
		}
		if id.Name == "perm" && len(x.Args) == 1 {
			return permValue, "", nil
		}
		if _, ok := permIntRanges[id.Name]; ok && len(x.Args) == 1 {
			return permInt, id.Name, nil
		}
		if s.pure[id.Name] != nil && len(x.Args) == 0 {
			return permValue, "", nil
		}
	case *ast.BinaryExpr:
		if x.Op != token.ADD && x.Op != token.SUB && x.Op != token.MUL && x.Op != token.QUO {
			break
		}
		a, atyp, err := s.kindOf(x.X)
		if err != nil {
			return 0, "", err
		}
		b, btyp, err := s.kindOf(x.Y)
		if err != nil {
			return 0, "", err
		}
		if a == permValue || b == permValue {
			return permValue, "", nil
		}
		typ, err := mergeIntTypes(atyp, btyp)
		return permInt, typ, err
	}
	return 0, "", fmt.Errorf("unsupported expression in permission arithmetic")
}

// permIntRanges is the bit width of each integer conversion, negative when
// signed. Values are also limited to nine digits.
var permIntRanges = map[string]int{"int": -64, "int8": -8, "int16": -16, "int32": -32, "int64": -64, "uint": 64, "uint8": 8, "uint16": 16, "uint32": 32, "uint64": 64}

func fitsInt(n *big.Int, typ string) bool {
	if n.CmpAbs(big.NewInt(1_000_000_000)) >= 0 {
		return false
	}
	w := permIntRanges[typ]
	switch {
	case w == 0: // untyped
		return true
	case w > 0:
		return n.Sign() >= 0 && n.BitLen() <= w
	case n.Sign() < 0:
		return new(big.Int).Not(n).BitLen() < -w
	default:
		return n.BitLen() < -w
	}
}

func (s *permFunction) term(e ast.Expr) (permTerm, error) {
	kind, typ, err := s.kindOf(e)
	if err != nil {
		return permTerm{}, err
	}
	if kind == permValue {
		form, err := s.permission(e)
		return permTerm{kind: kind, form: form}, err
	}
	n, err := s.integer(e)
	return permTerm{kind: kind, typ: typ, n: n}, err
}

// integer evaluates a known integer. Division truncates.
func (s *permFunction) integer(e ast.Expr) (*big.Int, error) {
	kind, typ, err := s.kindOf(e)
	if err != nil {
		return nil, err
	}
	if kind != permInt {
		return nil, fmt.Errorf("an integer is needed here")
	}
	var n *big.Int
	switch x := ast.Unparen(e).(type) {
	case *ast.BasicLit:
		if !rawConstantLiteral(x.Value) || len(x.Value) > 9 {
			return nil, fmt.Errorf("unsupported integer literal %s", x.Value)
		}
		n, _ = new(big.Int).SetString(x.Value, 0)
	case *ast.Ident:
		n = s.vars[x.Name].n
	case *ast.CallExpr:
		if _, ok := ast.Unparen(x.Args[0]).(*ast.BasicLit); !ok {
			return nil, fmt.Errorf("only literals can be converted to %s", typ)
		}
		if n, err = s.integer(x.Args[0]); err != nil {
			return nil, err
		}
	case *ast.BinaryExpr:
		a, err := s.integer(x.X)
		if err != nil {
			return nil, err
		}
		b, err := s.integer(x.Y)
		if err != nil {
			return nil, err
		}
		switch x.Op {
		case token.ADD:
			n = new(big.Int).Add(a, b)
		case token.SUB:
			n = new(big.Int).Sub(a, b)
		case token.MUL:
			n = new(big.Int).Mul(a, b)
		default:
			if a.Sign() < 0 || b.Sign() <= 0 {
				return nil, fmt.Errorf("integer division needs a known positive divisor and no negative dividend")
			}
			n = new(big.Int).Quo(a, b)
		}
	}
	if n == nil || !fitsInt(n, typ) {
		return nil, fmt.Errorf("integer outside the admitted range")
	}
	return n, nil
}

// expected reads an initializer or result whose declared type is perm. A bare
// integer there takes another route through Gobra, so it is refused.
func (s *permFunction) expected(e ast.Expr) (permForm, error) {
	kind, _, err := s.kindOf(e)
	if err != nil {
		return nil, err
	}
	if _, ok := ast.Unparen(e).(*ast.BinaryExpr); !ok && kind != permValue {
		return nil, fmt.Errorf("a bare integer is unsupported where perm is declared")
	}
	return s.permission(e)
}

// permission reads an expression where Gobra expects a permission.
func (s *permFunction) permission(e ast.Expr) (permForm, error) {
	kind, _, err := s.kindOf(e)
	if err != nil {
		return nil, err
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		switch {
		case x.Name == "writePerm":
			return s.constant(big.NewRat(1, 1)), nil
		case x.Name == "noPerm":
			return s.constant(new(big.Rat)), nil
		case kind == permValue:
			return s.vars[x.Name].form, nil
		}
	case *ast.CallExpr:
		id := x.Fun.(*ast.Ident)
		if id.Name == "perm" {
			return s.permission(x.Args[0])
		}
		if fn := s.pure[id.Name]; fn != nil {
			return s.pureResult(fn)
		}
	case *ast.BinaryExpr:
		switch x.Op {
		case token.QUO:
			b, err := s.integer(x.Y)
			if err != nil {
				return nil, err
			}
			if b.Sign() <= 0 {
				return nil, fmt.Errorf("a permission divisor must be known and positive")
			}
			if left, _, err := s.kindOf(x.X); err != nil {
				return nil, err
			} else if left == permInt { // a fraction of two integers
				a, err := s.integer(x.X)
				if err != nil {
					return nil, err
				}
				return s.constant(new(big.Rat).SetFrac(a, b)), nil
			}
			a, err := s.permission(x.X)
			if err != nil {
				return nil, err
			}
			return a.scale(new(big.Rat).SetFrac(big.NewInt(1), b)), nil
		case token.MUL:
			a, err := s.integer(x.X)
			if err != nil {
				return nil, fmt.Errorf("the left factor of a permission: %w", err)
			}
			b, err := s.permission(x.Y)
			if err != nil {
				return nil, err
			}
			return b.scale(new(big.Rat).SetInt(a)), nil
		}
		a, err := s.permission(x.X)
		if err != nil {
			return nil, err
		}
		b, err := s.permission(x.Y)
		if err != nil {
			return nil, err
		}
		if x.Op == token.SUB {
			return a.combine(b, big.NewRat(-1, 1)), nil
		}
		return a.combine(b, big.NewRat(1, 1)), nil
	}
	n, err := s.integer(e)
	if err != nil {
		return nil, err
	}
	return s.constant(new(big.Rat).SetInt(n)), nil
}

// pureResult is the constant a ghost pure function returns. Gobra exposes the
// body of a pure function to its callers; the function is still a dependency.
func (s *permFunction) pureResult(fn *ast.FuncDecl) (permForm, error) {
	if s.fn != fn {
		if s.pure[s.fn.Name.Name] != nil {
			return nil, fmt.Errorf("calls inside a ghost pure function are unsupported")
		}
		if !slices.Contains(s.calls, fn.Name.Name) {
			s.calls = append(s.calls, fn.Name.Name)
		}
	}
	if len(fn.Body.List) == 1 {
		if r, ok := fn.Body.List[0].(*ast.ReturnStmt); ok && len(r.Results) == 1 {
			body := *s
			body.fn, body.vars = fn, map[string]permTerm{}
			if calls(r.Results[0], s.pure) {
				return nil, fmt.Errorf("calls inside a ghost pure function are unsupported")
			}
			return body.expected(r.Results[0])
		}
	}
	return nil, fmt.Errorf("a ghost pure function must be a single return")
}

func calls(e ast.Expr, pure map[string]*ast.FuncDecl) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		if c, ok := n.(*ast.CallExpr); ok {
			id, ok := c.Fun.(*ast.Ident)
			found = found || !ok || pure[id.Name] != nil
		}
		return true
	})
	return found
}
