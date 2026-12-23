package front

import (
	"go/ast"
	"go/token"
	"slices"
)

// Both kinds of switch. Gobra makes a chain of if statements of one, in the order of
// the source with the default last (Desugar.scala:1814 and 1903), and so do cases in
// raw_flow_rewrite.go and typeCases here. docs/parity-lanes/flow/SEMANTICS.md has
// the rules and where Gobra and Go differ.

func init() {
	feAddTyping("flow", feTyping{Stmts: map[string]func(*feCheck, *feScope, ast.Stmt){
		"stmt:switch":      flowSwitchTyping,
		"stmt:type switch": flowTypeSwitchTyping,
	}})
}

// ---- typing

// flowSwitchTyping: StmtTyping.scala:100-105. A constant twice is no error.
func flowSwitchTyping(c *feCheck, sc *feScope, st ast.Stmt) {
	x := st.(*ast.SwitchStmt)
	c.open()
	defer c.close()
	if x.Init != nil {
		c.statement(sc, x.Init)
	}
	c.switchJumps(sc, x, x.Body)
	tag := feBool // no value means true
	if x.Tag != nil {
		if _, isNil := feIsNil(c, x.Tag); isNil || c.isType(x.Tag) {
			c.refuse(x.Tag.Pos(), "a switch over nil or a type")
			return
		}
		tag = c.expr(sc, x.Tag, feInt)
	}
	c.oneDefault(x, x.Body)
	if !feBad(tag) && !feComparableType(tag) {
		c.report(x.Pos(), "%s is not comparable", tag)
	}
	for _, b := range x.Body.List {
		clause := b.(*ast.CaseClause)
		for _, e := range clause.List {
			if c.isType(e) {
				c.refuse(e.Pos(), "a type as a case")
				continue
			}
			// The case is no statement upstream, so a constant in it has no type.
			t := c.expr(sc, e, nil)
			if feWorst(t, tag) != nil {
				continue
			}
			if c.kindOf(t) == "perm" || c.kindOf(tag) == "perm" {
				// Gobra does not read 1/2 as a permission here, as it does beside ==.
				c.refuse(e.Pos(), "a permission in a switch")
			} else if !feComparable(t, tag) {
				c.report(clause.Pos(), "%s is not comparable with %s", t, tag)
			}
		}
		c.open()
		c.list(sc, clause.Body)
		c.close()
	}
}

// flowGuard takes x.(type) and the variable out of a type switch. binder is nil if
// there is none.
func flowGuard(x *ast.TypeSwitchStmt) (guard *ast.TypeAssertExpr, binder *ast.Ident) {
	switch st := x.Assign.(type) {
	case *ast.ExprStmt:
		guard, _ = st.X.(*ast.TypeAssertExpr)
	case *ast.AssignStmt:
		if len(st.Lhs) == 1 && len(st.Rhs) == 1 {
			guard, _ = st.Rhs[0].(*ast.TypeAssertExpr)
			binder, _ = st.Lhs[0].(*ast.Ident)
		}
	}
	return guard, binder
}

// flowTypeSwitchTyping: StmtTyping.scala:107-122, IdTyping.scala:239 for the variable.
// Each clause has a variable of its own, which is recorded for the clause: it has the
// type of the case if that is one type, and else the type of the operand.
func flowTypeSwitchTyping(c *feCheck, sc *feScope, st ast.Stmt) {
	x := st.(*ast.TypeSwitchStmt)
	guard, binder := flowGuard(x)
	if guard == nil {
		c.refuse(x.Pos(), "this type switch")
		return
	}
	c.open()
	defer c.close()
	if x.Init != nil {
		c.statement(sc, x.Init)
	}
	c.switchJumps(sc, x, x.Body)
	if binder != nil && (binder.Name == "_" || c.f.shared[binder] || c.env.names[binder.Name] != nil) {
		c.refuse(binder.Pos(), "a type switch that declares _, a shared variable or a name of its initializer")
		return
	}
	base := c.expr(sc, guard.X, nil)
	c.types[guard], c.within[guard] = base, c.ghost // the separation asks for both
	c.valid[x.Assign], c.within[x.Assign] = true, c.ghost

	good := c.oneDefault(x, x.Body) && !feBad(base)
	var itf feInterface
	if !feBad(base) {
		u := feUnder(feSingle(base)) // nil for a call with no result or several
		switch {
		case u == nil && binder != nil:
			c.refuse(x.Pos(), "a type switch with a variable over a call without exactly one result")
			return
		case u == nil || u.Kind != "interface":
			c.report(x.Pos(), "got %s but expected an interface", base)
			good = false
		case u.Itf == nil:
			c.refuse(x.Pos(), "whether a type implements an interface is not modelled")
			return
		default:
			itf = u.Itf
		}
	}
	for _, b := range x.Body.List {
		clause := b.(*ast.CaseClause)
		typ := base
		for _, e := range clause.List {
			if id, isNil := feIsNil(c, e); isNil {
				c.expr(sc, e, nil)
				c.nils[id] = base
				continue
			}
			id, name := feUnparen(e).(*ast.Ident)
			if !c.isType(e) && (!name || c.lookup(id.Name) != nil) {
				c.refuse(e.Pos(), "a case that is neither a type nor nil") // a syntax error upstream
				return
			}
			t := c.typ(sc, e)
			if len(clause.List) == 1 {
				typ = t
			}
			if good && !feBad(t) && !itf.implemented(t) {
				c.report(e.Pos(), "impossible type switch case: a value of type %s cannot have the type %s", base, t)
			}
		}
		c.open()
		if binder != nil {
			own := &ast.Ident{NamePos: binder.NamePos, Name: binder.Name}
			c.define(sc, own, &feEntity{kind: "var", typ: typ, ghost: c.ghost})
			c.types[own] = typ
			c.record(clause, own)
		}
		c.open()
		c.list(sc, clause.Body)
		c.close()
		c.close()
	}
}

// oneDefault reports a second default at the switch.
func (c *feCheck) oneDefault(x ast.Stmt, body *ast.BlockStmt) bool {
	defaults := 0
	for _, b := range body.List {
		if b.(*ast.CaseClause).List == nil {
			defaults++
		}
	}
	if defaults > 1 {
		c.report(x.Pos(), "found more than one default case")
	}
	return defaults <= 1
}

// switchJumps refuses a break that leaves the switch in Go and is a type error in
// Gobra, where only a loop can be left: legal Go gets no error here. One that leaves
// a loop in Gobra is refused by the rewriting.
func (c *feCheck) switchJumps(sc *feScope, x ast.Stmt, body *ast.BlockStmt) {
	label, outer := flowLabelOf(c, sc.fn, x), len(c.loops) != 0
	var look func(n ast.Node, inside bool)
	look = func(n ast.Node, inside bool) {
		c.f.feWalk(n, func(m ast.Node) bool {
			switch y := m.(type) {
			case *ast.ForStmt, *ast.RangeStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt:
				if m != n && !inside { // takes a break without a label itself
					look(m, true)
					return false
				}
			case *feForm:
				return y.Op != "func"
			case *ast.BranchStmt:
				if y.Tok == token.BREAK && (y.Label == nil && !inside && !outer || y.Label != nil && label != "" && y.Label.Name == label) {
					c.refuse(y.Pos(), "a break that leaves a switch in Go and is an error in Gobra")
				}
			}
			return true
		})
	}
	look(body, false)
}

// ---- rewriting

// chain makes if statements of the clauses, the default last. body gives what a clause
// runs and is asked in the order of the source, as defer needs it; is gives the
// condition of one case.
func (w *flowRewriter) chain(clauses []ast.Stmt, body func(*ast.CaseClause) []ast.Stmt, is func(ast.Expr) ast.Expr) (chain ast.Stmt) {
	bodies := make([]*ast.BlockStmt, len(clauses))
	for i, st := range clauses {
		c := st.(*ast.CaseClause)
		bodies[i] = &ast.BlockStmt{Lbrace: c.Colon, List: body(c), Rbrace: c.End()}
		if c.List == nil {
			if chain != nil {
				w.refuse(c.Pos(), "a second default")
			}
			chain = bodies[i]
		}
	}
	for i, st := range slices.Backward(clauses) {
		c := st.(*ast.CaseClause)
		if c.List == nil {
			continue
		}
		var cond ast.Expr
		for _, e := range slices.Backward(c.List) {
			one := is(e)
			if cond != nil {
				one = &ast.BinaryExpr{X: one, OpPos: e.Pos(), Op: token.LOR, Y: cond}
				w.t.condition(one)
			}
			cond = one
		}
		chain = &ast.IfStmt{If: c.Case, Cond: cond, Body: bodies[i], Else: chain}
	}
	return chain
}

// switched evaluates the value of a switch once, after its initializer. Gobra assigns it
// before the initializer as well (Desugar.scala:1820 and 1837, 1909 and 1926), so a
// value that may fail there is refused.
func (w *flowRewriter) switched(init ast.Stmt, e ast.Expr) (out []ast.Stmt, value *ast.Ident) {
	if init != nil {
		if e != nil && w.steps(e) {
			w.refuse(e.Pos(), "a call or an allocation in the value of a switch after an initializer, where Gobra and Go differ")
		}
		if e != nil && !w.total(e) {
			w.refuse(e.Pos(), "a value of a switch that may fail before the initializer, where Gobra evaluates it too")
		}
		out = w.statement(init, nil)
	}
	if e == nil {
		return out, nil
	}
	pre, e := w.hoist(e)
	st, value := w.hold(e)
	return append(append(out, pre...), st), value
}

// total reports whether e has a value whatever its variables are.
func (w *flowRewriter) total(e ast.Expr) bool {
	literal := func(e ast.Expr) bool { _, ok := feUnparen(e).(*ast.BasicLit); return ok }
	total := true
	w.walk(e, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.Ident:
			total = total && !w.t.inMemory(x)
		case *ast.BasicLit, *ast.ParenExpr:
		case *ast.UnaryExpr:
			total = total && (x.Op == token.NOT || x.Op == token.SUB || x.Op == token.ADD || x.Op == token.XOR)
		case *ast.BinaryExpr:
			switch x.Op {
			case token.QUO, token.REM: // by 0 is a type error
				total = total && literal(x.Y)
			case token.SHL, token.SHR:
				total = total && literal(x.Y)
			case token.EQL, token.NEQ: // two interfaces may not be comparable
				total = total && (literal(x.X) || literal(x.Y))
			}
		default:
			total = false
		}
		return total
	})
	return total
}

// typeCases is, for switch i := e.(type) { case T: .. case nil, U: .. default: .. },
//
//	v := e
//	if typeOf(v) == type[T] { i := v.(T); .. }
//	else if v == nil || typeOf(v) == type[U] { i := v; .. }
//	else { .. }
//
// (Desugar.scala:1903-1926 and 2025-2070.) It is not written with v, ok := e.(T): for
// that form alone Gobra knows that types with other parts, such as *int and *bool,
// differ.
func (w *flowRewriter) typeCases(x *ast.TypeSwitchStmt) ast.Stmt {
	t, ok := w.t.(flowShared)
	guard, _ := flowGuard(x)
	if !ok || guard == nil {
		w.refuse(x.Pos(), "this type switch")
	}
	w.noBreak(x.Body.List)
	out, value := w.switched(x.Init, guard.X)
	sort := func(op string, at token.Pos, typ ast.Expr, args ...ast.Expr) ast.Expr {
		e := &feForm{BadExpr: feSpan(at, at), Op: op, Args: args, Type: typ}
		t.c.types[e] = feSort
		return e
	}
	isNil := func(e ast.Expr) bool { _, is := feIsNil(t.c, e); return is }
	chain := w.chain(x.Body.List, func(c *ast.CaseClause) []ast.Stmt {
		id, _ := t.c.meaning[c].(*ast.Ident)
		if id == nil || !t.uses(c.Body, id) {
			return w.list(c.Body)
		}
		if c.List == nil {
			w.refuse(c.Pos(), "the variable of a type switch in its default, where Gobra gives it no value")
		}
		var e ast.Expr = value
		if len(c.List) == 1 && !isNil(c.List[0]) {
			e = &ast.TypeAssertExpr{X: value, Lparen: id.Pos(), Type: c.List[0], Rparen: id.Pos()}
			w.t.typed(e, c.List[0])
		}
		return append([]ast.Stmt{flowAssign(id, token.DEFINE, e)}, w.list(c.Body)...)
	}, func(e ast.Expr) ast.Expr {
		var is ast.Expr
		if isNil(e) {
			is = &ast.BinaryExpr{X: value, OpPos: e.Pos(), Op: token.EQL, Y: e}
		} else {
			if u := feUnder(t.c.typeOf(e)); feBad(u) || u.Kind == "interface" {
				w.refuse(e.Pos(), "an interface as a case of a type switch") // Gobra stops at one
			}
			is = &ast.BinaryExpr{X: sort("typeOf", e.Pos(), nil, value), OpPos: e.Pos(), Op: token.EQL, Y: sort("type", e.Pos(), e)}
		}
		w.t.condition(is)
		return is
	})
	if chain != nil {
		out = append(out, chain)
	}
	return &ast.BlockStmt{Lbrace: x.Switch, List: out, Rbrace: x.Body.Rbrace}
}

// uses reports whether list has a use of the variable that id declares.
func (t flowShared) uses(list []ast.Stmt, id *ast.Ident) bool {
	v, found := t.c.uses[id], false
	for _, st := range list {
		if !t.walk(st, func(n ast.Node) bool {
			if use, ok := n.(*ast.Ident); ok && t.c.uses[use] == v {
				found = true
			}
			return !found
		}) {
			return true
		}
	}
	return found
}
