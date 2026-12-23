package front

import (
	"go/ast"
	"go/token"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Pattern matching. GhostMiscTyping.scala:52-66, GhostExprTyping.scala:154-164,
// GhostStmtTyping.scala:39-45, Desugar.scala:4371-4418 and AdtEncoding.scala:368-600
// of v26.09.
//
// The first case that fits is taken. In an expression, default and case _ are the
// same and come last wherever they stand; in a statement they fit in their place.
// If no case may fit, the error is match_error, at the match.

func init() {
	feAddTyping("matches", feTyping{
		Exprs: map[string]func(*feCheck, *feScope, ast.Expr) *feType{
			"form:match": thMatchType,
			// thPattern reads ?v in its places. Anywhere else it has no meaning.
			"form:?name": func(c *feCheck, _ *feScope, e ast.Expr) *feType {
				c.refuse(e.Pos(), "?name outside a pattern")
				return feUnknown
			},
		},
		Stmts: map[string]func(*feCheck, *feScope, ast.Stmt){"stmt:match": thMatchStmtType},
	})
	feAddLowering("matches", feLowering{
		Values: map[string]func(*jumpRun, ast.Expr, jumpState) any{"form:match": thMatchValue},
		Stmts:  map[string]func(*jumpRun, ast.Stmt, jumpState, func(jumpState)){"stmt:match": thMatchStmt},
		Writes: map[string]func(*feCheck, ast.Stmt) ([]string, bool){"stmt:match": thMatchWrites},
	})
}

// ---- typing

func thWildcard(e ast.Expr) bool {
	id, ok := feUnparen(e).(*ast.Ident)
	return ok && id.Name == "_"
}

// thPattern types a pattern in the place of a value of type at, and declares its
// variables. An error in a part leaves the whole without a type.
func thPattern(c *feCheck, sc *feScope, e ast.Expr, at *feType) (t *feType) {
	e = feUnparen(e)
	c.within[e] = c.ghost
	defer func() { c.types[e] = t }()
	if thWildcard(e) {
		return at
	}
	switch x := e.(type) {
	case *feForm:
		if x.Op != "?name" {
			break
		}
		id := x.Args[0].(*ast.Ident)
		c.define(sc, id, &feEntity{kind: "var", typ: at, ghost: true})
		c.types[id], c.within[id] = at, c.ghost
		return at
	case *ast.CompositeLit:
		k := thConstructor(c, x)
		if k == nil {
			break // a value, such as seq[int]{1}
		}
		fields := make([]*feType, len(k.fields))
		for i, f := range k.fields {
			fields[i] = f.Type
		}
		sound := feWorst(fields...) == nil // otherwise its variables have no type
		var kids []*feType
		for i, p := range x.Elts {
			if _, keyed := p.(*ast.KeyValueExpr); keyed {
				c.refuse(p.Pos(), "a field name in a pattern")
				return feUnknown
			}
			want := feInvalid
			if sound && i < len(fields) {
				want = fields[i]
			}
			kids = append(kids, thPattern(c, sc, p, want))
		}
		if !sound {
			return feWorst(fields...)
		}
		if len(x.Elts) != len(fields) {
			c.report(x.Pos(), "Expected %d patterns, but got %d", len(fields), len(x.Elts))
			return feInvalid
		}
		if bad := feWorst(kids...); bad != nil {
			return bad
		}
		for i := range kids {
			if !feAssignable(kids[i], fields[i]) {
				c.report(x.Pos(), "%s is not assignable to %s", kids[i], fields[i])
				return feInvalid
			}
		}
		c.record(x, k)
		return c.uses[x.Type.(*ast.Ident)].typ
	}
	if !feBad(at) {
		c.want[e] = at
	}
	t = c.typeOperand(sc, e)
	if !feBad(t) && !c.pure(e, true) {
		c.report(e.Pos(), "expected pure expression without permissions")
		return feInvalid
	}
	return t
}

// thFits reports a pattern that values of type on cannot be compared with.
func thFits(c *feCheck, m feMatchClause, pattern, on *feType) bool {
	if feWorst(pattern, on) != nil {
		return false
	}
	ok := feGhostComparable(pattern, on)
	if l, is := feUnparen(m.pattern).(*ast.CompositeLit); is && c.meaning[l] != nil {
		ok = feAssignable(pattern, on)
	}
	if !ok {
		c.report(m.pos, "a pattern of type %s for a value of type %s", pattern, on)
	}
	return ok
}

func thMatchType(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := e.(*feForm)
	on := c.expr(sc, x.Args[0], nil)
	clauses := x.Extra.([]feMatchClause)
	if len(clauses) == 0 {
		c.refuse(x.Pos(), "a match without a case")
		return feUnknown
	}
	bad := feWorst(on)
	var values []*feType
	defaults, fits := 0, true
	for _, m := range clauses {
		c.open()
		if m.pattern == nil || thWildcard(m.pattern) {
			defaults++
			if m.pattern != nil {
				thPattern(c, sc, m.pattern, on)
			}
		} else {
			p := thPattern(c, sc, m.pattern, on)
			if worst := feWorst(p); worst != nil && bad == nil {
				bad = worst
			}
			if bad == nil {
				fits = c.guarded(m.pos, func() *feType {
					if thFits(c, m, p, on) {
						return feBool
					}
					return feInvalid
				}) == feBool && fits
			}
		}
		v := c.expr(sc, m.value, nil)
		if worst := feWorst(v); worst != nil && bad == nil {
			bad = worst
		}
		values = append(values, v)
		c.close()
	}
	if bad != nil {
		return bad
	}
	t := values[0]
	for _, v := range values[1:] {
		if t = feMergeType(t, v); t == nil {
			c.report(x.Args[0].Pos(), "the cases have no common type")
			return feInvalid
		}
	}
	if defaults > 1 {
		c.report(x.Pos(), "Match Expression can only have one default case")
		fits = false
	}
	if !c.pure(x.Args[0], false) {
		c.report(x.Args[0].Pos(), "Expression has to be pure")
		fits = false
	}
	for _, m := range clauses {
		if !c.pure(m.value, false) {
			c.report(m.value.Pos(), "Expressions of cases have to be pure")
			fits = false
		}
	}
	if !fits {
		return feInvalid
	}
	return t
}

func thMatchStmtType(c *feCheck, sc *feScope, st ast.Stmt) {
	x := st.(*feStmt)
	on := c.expr(sc, x.Args[0], feInt)
	for _, m := range x.Extra.([]feMatchClause) {
		c.open()
		if m.pattern != nil {
			thFits(c, m, thPattern(c, sc, m.pattern, on), on)
		}
		c.list(sc, m.body)
		c.close()
	}
	if feWorst(on) == nil && !c.pure(x.Args[0], true) {
		c.report(x.Args[0].Pos(), "expected pure expression without permissions")
	}
}

// ---- meaning

// thMatched is when a pattern fits t, and the state with its variables.
func thMatched(r *jumpRun, e ast.Expr, t *logic.Term, s jumpState) (sliceBool, jumpState) {
	e = feUnparen(e)
	if e == nil || thWildcard(e) {
		return sliceTrue, s
	}
	b := r.logic()
	switch x := e.(type) {
	case *feForm:
		if x.Op == "?name" {
			id := x.Args[0].(*ast.Ident)
			s, _ = r.set(s, id.Name, thOut(r, t), id.Pos())
			return sliceTrue, s
		}
	case *ast.CompositeLit:
		k, ok := r.resolved(x).(*thCon)
		if !ok {
			break
		}
		if t.Sort().Kind() != logic.KindData {
			r.stop(r.fail(x.Pos(), "a pattern for a value that is not modelled"))
			return sliceFalse, s
		}
		all := termBool(b.Is(t, k.name))
		for i, p := range x.Elts {
			var part sliceBool
			// The fields have their meaning only if the constructor is right.
			part, s = thMatched(r, p, b.Field(t, k.name, k.fields[i].Name), s)
			all = sliceAll(all, part)
		}
		return all, s
	}
	v := thOperand(r, e, s)
	if v == nil {
		return sliceFalse, s
	}
	return termBool(b.Eq(t, v)), s
}

// thTaken is one case that may be reached.
type thTaken struct {
	when  sliceBool // the pattern fits
	in    jumpState // what is known in it, with the variables of the pattern
	index int
}

// thCases gives the cases in their order up to the first that always fits, and
// whether there is one. Each state knows that no earlier case fits.
func thCases(r *jumpRun, on ast.Expr, clauses []feMatchClause, skip func(feMatchClause) bool, s jumpState) (out []thTaken, always bool) {
	t := thOperand(r, on, s)
	if t == nil {
		return nil, false
	}
	for i, m := range clauses {
		if skip(m) {
			continue
		}
		when, in := thMatched(r, m.pattern, t, s)
		if r.err != nil {
			return nil, false
		}
		if when.op == "false" {
			continue
		}
		out = append(out, thTaken{when, in.knowing(when), i})
		if when.op == "true" {
			return out, true
		}
		s = s.knowing(sliceNot(when))
	}
	return out, false
}

// thSomeCase records that a case fits. Gobra reports a failure as match_error.
func thSomeCase(r *jumpRun, at token.Pos, cases []thTaken, s jumpState) (jumpState, bool) {
	var any []sliceBool
	for _, k := range cases {
		any = append(any, k.when)
	}
	return r.check(s, sliceAny(any...), gobraReason+"match_error", r.at(at))
}

func thMatchValue(r *jumpRun, e ast.Expr, s jumpState) any {
	x := feUnparen(e).(*feForm)
	if feTypeOf(r, x).Kind == feAssert.Kind {
		r.stop(r.fail(x.Pos(), "a match with a permission in a case is not modelled"))
		return sliceFalse
	}
	clauses := x.Extra.([]feMatchClause)
	last := func(m feMatchClause) bool { return m.pattern == nil || thWildcard(m.pattern) }
	cases, always := thCases(r, x.Args[0], clauses, last, s)
	if r.err != nil {
		return sliceFalse
	}
	otherwise := s
	for _, k := range cases {
		otherwise = otherwise.knowing(sliceNot(k.when))
	}
	var value *logic.Term
	if !always {
		for _, m := range clauses {
			if last(m) {
				value, always = thOperand(r, m.value, otherwise), true
			}
		}
	}
	if !always {
		thSomeCase(r, x.Pos(), cases, s)
		if len(cases) == 0 {
			r.stop(r.fail(x.Pos(), "a match expression in which no case can fit"))
		}
	}
	// Backwards, so that an earlier case wins. Without a default the last case
	// stands for all others: that one of them fits has been demanded.
	for i := len(cases) - 1; i >= 0 && r.err == nil; i-- {
		k := cases[i]
		v := thOperand(r, clauses[k.index].value, k.in)
		switch {
		case r.err != nil:
		case value == nil:
			value = v
		default:
			value = r.logic().Ite(r.boolTerm(k.when), v, value)
		}
	}
	if r.err != nil || value == nil {
		return sliceFalse
	}
	return thOut(r, value)
}

func thMatchStmt(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
	x := st.(*feStmt)
	r.site = "" // which error an undefined operand gives here is not known
	clauses := x.Extra.([]feMatchClause)
	cases, always := thCases(r, x.Args[0], clauses, func(feMatchClause) bool { return false }, s)
	if r.err != nil {
		return
	}
	if !always {
		thSomeCase(r, x.Pos(), cases, s)
	}
	for _, k := range cases {
		// No targets for jumps: a break or return in a case refuses the function.
		r.block(clauses[k.index].body, k.in, nil, func(end jumpState) { next(end.within(s)) })
	}
}

func thMatchWrites(c *feCheck, st ast.Stmt) (names []string, known bool) {
	known = true
	for _, m := range st.(*feStmt).Extra.([]feMatchClause) {
		for _, b := range m.body {
			more, ok := feLowered{c: c}.writes(b)
			names, known = append(names, more...), known && ok
		}
	}
	return names, known
}
