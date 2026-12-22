package front

import (
	"go/ast"
	"go/token"
	"maps"
	"slices"
)

// loop follows the order of Gobra's backend: the invariants are well formed in
// an arbitrary state, they hold on entry, one iteration keeps them, and what
// follows knows only them and that the condition is false.
func (r *sliceRun) loop(x *ast.ForStmt) error {
	at := r.at(x.Pos()).Offset
	r.used[at] = true
	invariants := r.invariants[at]
	if r.inLoop || x.Cond == nil {
		return r.fail(x.Pos(), "nested loops and loops without a condition are unsupported")
	}
	r.inLoop = true
	defer func() { r.inLoop = false }()
	outer := maps.Clone(r.ints)
	if x.Init != nil {
		if init, ok := x.Init.(*ast.AssignStmt); !ok || init.Tok != token.DEFINE {
			return r.fail(x.Init.Pos(), "a loop can only start with a declaration")
		}
		if err := r.statement(x.Init); err != nil {
			return err
		}
	}
	start, views, heap := r.ints, r.views, r.heap
	any := maps.Clone(start)
	for _, name := range assignedNames(x) {
		if _, ok := any[name]; ok {
			any[name] = r.terms.fresh(name)
		}
	}
	condition := func() (sliceBool, error) {
		e := r.env(any, views, heap, nil)
		e.noRead = true
		b, err := e.bool(x.Cond)
		if err != nil {
			return b, r.fail(x.Cond.Pos(), "loop condition: %v", err)
		}
		return b, nil
	}
	cond, err := condition()
	if err != nil {
		return err
	}
	known, abstract, dead := slices.Clip(r.facts), r.abstract, r.dead

	r.abstract = true
	state := r.nothing(heap)
	if err := r.produce(invariants, any, views, &state, &r.entry, "slice invariant is not well-formed: permission"); err != nil {
		return err
	}
	inside, noState := slices.Clip(r.facts), r.dead

	own := func(q sliceClause) token.Position { return q.pos }
	r.facts, r.abstract, r.dead = known, abstract, dead
	left, err := r.consume(invariants, start, views, heap, &r.entry, "slice invariant is not established", own, "")
	if err != nil {
		return err
	}
	dead = noState || r.dead

	r.facts, r.abstract, r.dead = append(inside, sliceFact{plain: cond}), true, dead
	r.ints, r.heap = maps.Clone(any), state.clone()
	body := x.Body.List
	if x.Post != nil {
		body = append(slices.Clip(body), x.Post)
	}
	for i, st := range body {
		// The post statement is outside the scope of the body's locals.
		if x.Post != nil && i == len(body)-1 {
			maps.DeleteFunc(r.ints, func(n string, _ sliceInt) bool { _, ok := any[n]; return !ok })
		}
		if err := r.statement(st); err != nil {
			return err
		}
	}
	maps.DeleteFunc(r.ints, func(n string, _ sliceInt) bool { _, ok := any[n]; return !ok })
	if _, err := r.consume(invariants, r.ints, views, r.heap, &r.entry, "slice invariant is not preserved", own, ""); err != nil {
		return err
	}

	r.facts, r.dead = append(inside, sliceFact{plain: sliceNot(cond)}), dead
	for o, held := range state.held {
		switch {
		case !slices.Contains(held, true):
		case o.size < 0:
			left.arr[o], left.held[o] = state.arr[o], held
		default:
			cells, new := r.cells(left, o), r.cells(state, o)
			for i := range held {
				if held[i] {
					cells[i], left.held[o][i] = new[i], true
				}
			}
			left.arr[o] = r.withCells(cells)
		}
	}
	r.heap, r.ints = left, any
	maps.DeleteFunc(r.ints, func(n string, _ sliceInt) bool { _, ok := outer[n]; return !ok })
	return nil
}

func assignedNames(x *ast.ForStmt) []string {
	var out []string
	ast.Inspect(x, func(n ast.Node) bool {
		var to ast.Expr
		switch s := n.(type) {
		case *ast.AssignStmt:
			if s.Tok != token.DEFINE && len(s.Lhs) == 1 {
				to = s.Lhs[0]
			}
		case *ast.IncDecStmt:
			to = s.X
		}
		if id, ok := to.(*ast.Ident); ok {
			out = append(out, id.Name)
		}
		return true
	})
	return out
}

// call uses the callee's contract alone. The callee is proved separately, and
// this function is not proved until it is.
func (r *sliceRun) call(call *ast.CallExpr) error {
	id, ok := call.Fun.(*ast.Ident)
	fn := r.functions[identName(id)]
	if !ok || fn == nil || call.Ellipsis.IsValid() {
		return r.fail(call.Pos(), "only calls to functions in this file are supported")
	}
	params, err := r.params(fn)
	if err != nil {
		return err
	}
	if len(params) != len(call.Args) {
		return r.fail(call.Pos(), "call arity mismatch")
	}
	ints, views := map[string]sliceInt{}, map[string]sliceView{}
	e := r.env(r.ints, r.views, r.heap, nil)
	e.noRead = true
	var view *sliceView
	for i, p := range params {
		if p.slice {
			v, err := e.view(call.Args[i])
			if err != nil {
				return r.fail(call.Args[i].Pos(), "%v", err)
			}
			views[p.name], view = v, &v
			continue
		}
		if ints[p.name], err = e.int(call.Args[i]); err != nil {
			return r.fail(call.Args[i].Pos(), "%v", err)
		}
	}
	var requires, ensures []sliceClause
	takes := false
	for _, q := range r.contracts[fn] {
		if q.kind == "ensures" {
			ensures = append(ensures, q)
			continue
		}
		requires = append(requires, q)
		_, owns, _ := r.env(ints, views, r.heap, nil).ownership(q)
		takes = takes || owns
	}
	here := func(sliceClause) token.Position { return r.at(call.Pos()) }
	before := r.heap.clone()
	left, err := r.consume(requires, ints, views, r.heap, nil, "slice call precondition", here, id.Name)
	if err != nil {
		return err
	}
	forgotten := map[string]bool{}
	if takes {
		forgotten = r.forget(&left, *view)
	}
	var values []sliceClause
	for _, q := range ensures {
		v, owns, err := r.env(ints, views, left, &before).ownership(q)
		if err != nil {
			return unsupported(q.pos, "ensures: %v", err)
		}
		if owns {
			left.set(v, true)
		} else {
			values = append(values, q)
		}
	}
	var promises []sliceFact
	for _, q := range values {
		fact, _, _, err := r.clause(q, r.env(ints, views, left, &before))
		if err != nil {
			return unsupported(q.pos, "ensures: %v", err)
		}
		promises = append(promises, fact)
	}
	r.possible = r.possible && r.terms.promisesPossible(promises, forgotten)
	r.facts = append(slices.Clip(r.facts), promises...)
	r.heap = left
	if !slices.Contains(r.calls, id.Name) {
		r.calls = append(r.calls, id.Name)
	}
	return nil
}

// promisesPossible shows, by giving every forgotten cell a value, that in any
// state that reaches the call the callee could have kept all its promises. The
// caller's later obligations are then not vacuous, whatever the callee does.
//
// An equation fixes a cell when that is the only forgotten one left in it, and
// it occurs once. The cell's value then mentions none, so no later choice can
// disturb it. Everything else must be true once the fixed cells are replaced.
// Anything not settled this way counts as not shown. So does a read at an index
// that is not a known number: which cell it is may depend on a forgotten one.
func (s *sliceTerms) promisesPossible(promises []sliceFact, forgotten map[string]bool) bool {
	var open []sliceBool
	for _, p := range promises {
		if p.each != nil {
			return false // about a slice of unknown length
		}
		if p.plain.op == "and" {
			open = append(open, p.plain.args...)
		} else {
			open = append(open, p.plain)
		}
	}
	for _, b := range open {
		symbolic := false
		b.atoms(func(name string) {
			_, read := s.reads[name]
			symbolic = symbolic || read
		})
		if symbolic {
			return false
		}
	}
	fixed := map[string]sliceInt{}
	for progress := true; progress; {
		progress = false
		var rest []sliceBool
		for _, b := range open {
			b = b.replace(fixed)
			if b.op == "true" {
				continue
			}
			if name, v, ok := b.solve(forgotten, fixed); ok {
				fixed[name], progress = v, true
				continue
			}
			rest = append(rest, b)
		}
		open = rest
	}
	return len(open) == 0
}

func (a sliceInt) replace(values map[string]sliceInt) sliceInt {
	out := a
	for _, n := range a.names() {
		if v, ok := values[n]; ok {
			c := a.t[n]
			if !c.IsInt64() {
				continue // left in place, so not settled
			}
			out = out.plus(sliceAtom(n), -c.Int64()).plus(v, c.Int64())
		}
	}
	return out
}

func (b sliceBool) replace(values map[string]sliceInt) sliceBool {
	switch b.op {
	case "true", "false":
		return b
	case "and", "or":
		args := make([]sliceBool, len(b.args))
		for i, a := range b.args {
			args[i] = a.replace(values)
		}
		if b.op == "and" {
			return sliceAll(args...)
		}
		return sliceAny(args...)
	}
	return sliceRel(b.op, b.x.replace(values), sliceNum(0))
}

// solve reads an equation as the value of its one forgotten cell.
func (b sliceBool) solve(forgotten map[string]bool, fixed map[string]sliceInt) (string, sliceInt, bool) {
	if b.op != "eq" {
		return "", sliceInt{}, false
	}
	cell := ""
	for _, n := range b.x.names() {
		if !forgotten[n] {
			continue
		}
		if _, done := fixed[n]; done || cell != "" {
			return "", sliceInt{}, false
		}
		cell = n
	}
	if cell == "" || !b.x.t[cell].IsInt64() {
		return "", sliceInt{}, false
	}
	k := b.x.t[cell].Int64()
	if k != 1 && k != -1 {
		return "", sliceInt{}, false
	}
	rest := b.x.plus(sliceAtom(cell), -k)
	return cell, sliceNum(0).plus(rest, -k), true // k*cell + rest == 0
}
