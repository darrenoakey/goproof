package front

// share x, y at the start of a body. Gobra gives every parameter and result a
// copy for the body, which starts with the parameter's value or the zero of a
// result, and share only says that this copy is in memory
// (Desugar.scala:674-725). The contract means the parameter and the result
// themselves: a parameter keeps the value that was passed, and a result gets
// the value of its copy at the very end, after deferred calls.
//
// So the name means another variable in the body, one declared with @;
// uniqueLocals gives it a name of its own. While the function runs, a result
// that is shared holds heapShared and no value.
// Nothing here is compiled yet: the hold in CONTRACT.md forbids it.

import (
	"go/ast"
	"go/token"
)

// heapShare is one name of a share clause.
type heapShare struct {
	param  *ast.Ident // names the parameter's value; nil for a result
	result int        // the place of a result among the results
	local  *ast.Ident // declares the copy, in the clause
	read   *ast.Ident // names the copy, at the site of the result
	typ    *feType
}

func init() {
	feAddTyping("heap", feTyping{Stmts: map[string]func(*feCheck, *feScope, ast.Stmt){"stmt:share": heapShareTyping}})
	feAddLowering("heap", feLowering{Stmts: map[string]func(*jumpRun, ast.Stmt, jumpState, func(jumpState)){"stmt:share": heapShareStmt}})
}

// heapShareTyping defines the copies, in the scope of the parameters: what the
// checker finds of the body from here on are uses of them.
func heapShareTyping(c *feCheck, sc *feScope, st ast.Stmt) {
	x := st.(*feStmt)
	if sc.fn == nil || sc.fn.Body == nil || len(sc.fn.Body.List) == 0 || sc.fn.Body.List[0] != st {
		c.refuse(st.Pos(), "share that does not start the body of a function")
		return
	}
	spec := c.f.specs[sc.fn]
	if spec != nil && spec.pure {
		c.refuse(st.Pos(), "share in a pure function")
		return
	}
	places := map[*ast.Ident]int{}
	count := 0
	feParams(sc.fn.Type.Results, func(_ *ast.Field, id *ast.Ident) {
		if id != nil {
			places[id] = count
		}
		count++
	})
	var shares []heapShare
	names, results := map[string]bool{}, map[int]heapShare{}
	for _, e := range x.Args {
		id, ok := e.(*ast.Ident)
		if !ok {
			c.refuse(e.Pos(), "share of something that is not a name")
			return
		}
		n := c.env.names[id.Name]
		if n == nil || n.kind != "param" && n.kind != "result" || names[id.Name] {
			c.refuse(id.Pos(), "share of %s, which is no parameter or result or is named twice", id.Name)
			return
		}
		names[id.Name] = true
		h := heapShare{local: id, read: &ast.Ident{NamePos: n.id.Pos(), Name: id.Name}, typ: n.typ}
		copied := &feEntity{kind: "var", id: id, typ: n.typ, ghost: n.ghost, shared: true}
		c.uses[id], c.uses[h.read], c.types[h.read] = copied, copied, n.typ
		if n.kind == "param" {
			h.param = &ast.Ident{NamePos: id.Pos(), Name: id.Name}
			c.uses[h.param], c.types[h.param] = n, n.typ
		} else {
			h.result = places[n.id]
			results[h.result] = h
		}
		c.env.names[id.Name] = copied
		c.locals[sc.fn] = append(c.locals[sc.fn], copied)
		shares = append(shares, h)
	}
	c.record(st, shares)
	heapShareContract(c, spec, names)
	heapShareReturns(c, sc.fn.Body, results)
}

// heapShareContract refuses a contract that takes the address of a shared
// parameter or result, also for a call of a method or a slice of an array.
// Gobra's type checker allows it, by the name, and the parameter that the
// contract means has no address. The contract was typed before share was seen,
// so an error may have been reported there; the refusal takes its place.
func heapShareContract(c *feCheck, spec *feSpec, names map[string]bool) {
	if spec == nil {
		return
	}
	check := func(e ast.Expr) {
		for {
			e = feUnparen(e)
			switch x := e.(type) {
			case *ast.SelectorExpr:
				e = x.X
				continue
			case *ast.IndexExpr:
				e = x.X
				continue
			case *ast.Ident:
				if names[x.Name] {
					c.refuse(x.Pos(), "a contract with the address of the shared %s", x.Name)
				}
			}
			return
		}
	}
	var parts []ast.Expr
	for _, q := range spec.clauses {
		parts = append(parts, q.expr)
	}
	for _, m := range spec.measures {
		parts = append(append(parts, m.tuple...), m.cond)
	}
	for _, e := range parts {
		if e == nil {
			continue
		}
		c.f.feWalk(e, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.UnaryExpr:
				if x.Op == token.AND {
					check(x.X)
				}
			case *ast.SliceExpr:
				if c.kindOf(c.typeOf(x.X)) == "array" {
					check(x.X)
				}
			case *ast.CallExpr:
				if f, ok := feUnparen(x.Fun).(*ast.SelectorExpr); ok {
					check(f.X)
				}
			}
			return true
		})
	}
}

// heapShareReturns refuses a return in which the order of what happens counts.
// Gobra assigns the results one after the other, and reads an operand when it
// assigns it: after a shared result was written, a later operand may read that
// memory. An array that is in memory itself is read only after the permission to
// the result was given away (PROOFS2.md, P18).
func heapShareReturns(c *feCheck, body *ast.BlockStmt, results map[int]heapShare) {
	if len(results) == 0 {
		return
	}
	names := map[string]bool{}
	for _, h := range results {
		names[h.local.Name] = true
	}
	c.f.feWalk(body, func(n ast.Node) bool {
		x, ok := n.(*ast.ReturnStmt)
		if !ok {
			return true
		}
		written := false
		for i, e := range x.Results {
			e = feUnparen(e)
			if written {
				id, name := e.(*ast.Ident)
				if _, literal := e.(*ast.BasicLit); !literal && (!name || names[id.Name]) {
					c.refuse(e.Pos(), "an operand that is read after a shared result was written")
				}
			}
			h, shared := results[i]
			if _, literal := e.(*ast.CompositeLit); shared && !literal && !feBad(h.typ) && heapHasArray(h.typ) {
				c.refuse(e.Pos(), "a shared result with an array in it that is returned from another place")
			}
			written = written || shared
		}
		return true
	})
}

// heapShared is what a shared result holds while the function runs: no value.
// Whatever takes it for one is refused, and so is a lane that gives the result a
// value without r.give.
type heapShared struct{}

func (heapShared) key() string { return "shared result" }

func (v heapShared) fresh(_ *jumpRun, name string, s jumpState) jumpState { return s.with(name, v) }

// heapShareStmt makes the copies, and tells the run how results are given.
func heapShareStmt(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
	shares, ok := r.resolved(st).([]heapShare)
	if !ok {
		heapRefuse(r, st.Pos(), "share that was not checked")
		return
	}
	results := map[int]heapShare{}
	for _, h := range shares {
		r.site = "assignment_error"
		var from ast.Expr
		if h.param != nil {
			from = h.param
		} else {
			if h.result >= len(r.results) {
				heapRefuse(r, st.Pos(), "share of a result that the run does not have")
				return
			}
			results[h.result] = h
			if s, ok = r.set(s, r.results[h.result], heapShared{}, h.local.Pos()); !ok {
				return
			}
		}
		var p any
		if p, s = heapDeclare(r, h.local, h.typ, from, s); r.err != nil {
			return
		}
		if s, ok = r.set(s, h.local.Name, p, h.local.Pos()); !ok {
			return
		}
	}
	if len(results) != 0 {
		r.give = func(at token.Pos, values []any, s jumpState) (jumpState, bool) {
			return heapGiveResults(r, results, at, values, s)
		}
		r.leave = func(s jumpState) (jumpState, bool) { return heapReadResults(r, results, s) }
	}
	next(s)
}

// heapGiveResults is a return with operands: each is assigned to its result, in
// order, a shared one in memory.
func heapGiveResults(r *jumpRun, results map[int]heapShare, at token.Pos, values []any, s jumpState) (jumpState, bool) {
	for i, v := range values {
		h, shared := results[i]
		if !shared {
			var ok bool
			if s, ok = r.set(s, r.results[i], v, at); !ok {
				return s, false
			}
			continue
		}
		r.site = "assignment_error"
		loc, facts, ok := heapVariable(r, h.read, s)
		if !ok {
			return s, false
		}
		leaves, more, ok := heapLeaves(r, loc, h.typ, "", at)
		if !ok {
			return s, false
		}
		r.always(append(facts, more...)...)
		parts := map[string]any{}
		if !heapSplit(r, v, h.typ, "", parts, at) {
			return s, false
		}
		if s, ok = heapStoreCells(r, leaves, parts, 0, s, at); !ok {
			return s, false
		}
	}
	return s, r.err == nil
}

// heapReadResults gives each shared result the value of its copy, at the end of
// the function. The site is the result.
func heapReadResults(r *jumpRun, results map[int]heapShare, s jumpState) (jumpState, bool) {
	for i, name := range r.results { // in order
		h, shared := results[i]
		if !shared {
			continue
		}
		if _, held := s.values[name].(heapShared); !held {
			heapRefuse(r, h.read.Pos(), "the shared result %s was given a value outside its memory", name)
			return s, false
		}
		r.site = "assignment_error"
		points := len(r.points)
		v := r.value(h.read, s)
		if r.err != nil {
			return s, false
		}
		for _, p := range r.points[points:] { // a read that cannot succeed ends the path
			if p.goal.op == "false" {
				return s, false
			}
		}
		var ok bool
		if s, ok = r.set(s, name, v, h.read.Pos()); !ok {
			return s, false
		}
	}
	return s, r.err == nil
}
