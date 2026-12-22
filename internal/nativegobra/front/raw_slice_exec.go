package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"maps"
	"slices"
)

// slicePoint is one program point that can fail, under what is known there.
type slicePoint struct {
	Obligation
	facts []sliceFact
	goal  sliceBool
}

// sliceRun executes one function.
type sliceRun struct {
	*sliceLane
	fn       *ast.FuncDecl
	terms    *sliceTerms
	param    *sliceView // the slice parameter, if any
	formals  map[string]sliceInt
	ints     map[string]sliceInt
	views    map[string]sliceView
	heap     sliceHeap
	entry    sliceHeap
	facts    []sliceFact
	points   []slicePoint
	calls    []string
	inLoop   bool
	abstract bool // the state is any that some invariants allow
	dead     bool // a point that cannot hold was recorded on this path
	possible bool // every callee promise so far was shown to be possible
}

const maxSliceInstance = 3

type sliceParam struct {
	name  string
	slice bool
}

func (l *sliceLane) params(fn *ast.FuncDecl) ([]sliceParam, error) {
	var out []sliceParam
	seen, cut := map[string]bool{}, 0
	for _, f := range fn.Type.Params.List {
		arr, slice := f.Type.(*ast.ArrayType)
		if slice && (arr.Len != nil || !identNamed(arr.Elt, "int")) || !slice && !identNamed(f.Type, "int") || len(f.Names) == 0 {
			return nil, l.fail(f.Pos(), "parameters must be []int or int")
		}
		for _, id := range f.Names {
			if !stableLocalName(id.Name) || seen[id.Name] {
				return nil, l.fail(id.Pos(), "parameters need distinct stable names")
			}
			seen[id.Name] = true
			if slice {
				cut++
			}
			out = append(out, sliceParam{id.Name, slice})
		}
	}
	if cut > 1 {
		return nil, l.fail(fn.Pos(), "at most one slice parameter is supported")
	}
	return out, nil
}

func (l *sliceLane) lower(fn *ast.FuncDecl) (Function, error) {
	f := Function{Name: fn.Name.Name, Position: l.at(fn.Pos()), Mathematical: true}
	r := &sliceRun{sliceLane: l, fn: fn, terms: &sliceTerms{reads: map[string]sliceRead{}}, ints: map[string]sliceInt{}, views: map[string]sliceView{},
		heap: sliceHeap{map[*sliceObject]*sliceArray{}, map[*sliceObject][]bool{}}, possible: true}
	params, err := l.params(fn)
	if err != nil {
		return f, err
	}
	for _, p := range params {
		if !p.slice {
			r.ints[p.name] = r.terms.fresh(p.name)
			continue
		}
		v := sliceView{obj: &sliceObject{size: -1}, len: r.terms.fresh("len(" + p.name + ")")}
		r.param, r.views[p.name] = &v, v
		r.heap.arr[v.obj], r.heap.held[v.obj] = r.terms.array(p.name), []bool{false}
		r.facts = append(r.facts, sliceFact{plain: sliceRel("ge", v.len, sliceNum(0))})
	}
	r.formals = maps.Clone(r.ints)
	views := maps.Clone(r.views)
	var requires, ensures []sliceClause
	for _, q := range l.contracts[fn] {
		if q.kind == "requires" {
			requires = append(requires, q)
		} else {
			ensures = append(ensures, q)
		}
	}
	const illFormed = "slice contract is not well-formed: permission"
	if err := r.produce(requires, r.formals, views, &r.heap, nil, illFormed); err != nil {
		return f, err
	}
	r.entry = r.heap.clone()
	entry := slices.Clip(r.facts)
	// An ensures must have a meaning in any state it could describe.
	after, dead := r.nothing(r.heap), r.dead
	if err := r.produce(ensures, r.formals, views, &after, &r.entry, illFormed); err != nil {
		return f, err
	}
	for o, held := range after.held {
		if slices.Contains(held, true) && !r.entry.held[o][0] {
			return f, l.fail(fn.Pos(), "an ensures can return only permission that requires took")
		}
	}
	r.facts, r.dead = entry, dead
	list := fn.Body.List
	for i, st := range list {
		if ret, ok := st.(*ast.ReturnStmt); ok && i == len(list)-1 && len(ret.Results) == 0 {
			break
		}
		if err := r.statement(st); err != nil {
			return f, err
		}
	}
	at := func(q sliceClause) token.Position { return q.pos }
	if _, err := r.consume(ensures, r.formals, views, r.heap, &r.entry, "slice postcondition", at, ""); err != nil {
		return f, err
	}
	f.Dependencies = r.calls
	f.Slices, err = r.finish(entry)
	return f, err
}

// finish states each point as a proof for every length and as exact instances
// for the short ones.
func (r *sliceRun) finish(entry []sliceFact) (*SliceVerification, error) {
	out := &SliceVerification{Possible: r.possible}
	size, last := sliceNum(0), int64(0)
	if r.param != nil {
		size, last = r.param.len, maxSliceInstance
	}
	instances := func(facts []sliceFact, goal sliceBool) ([]Query, error) {
		var qs []Query
		for n := int64(0); n <= last; n++ {
			q, err := r.terms.query(facts, goal, size, n)
			if err != nil {
				return nil, err
			}
			qs = append(qs, q)
		}
		return qs, nil
	}
	var err error
	if out.Entry, err = instances(entry, sliceFalse); err != nil {
		return nil, r.fail(r.fn.Pos(), "%v", err)
	}
	for _, p := range r.points {
		if p.Proof, err = r.terms.query(p.facts, p.goal, size, -1); err == nil {
			p.Instances, err = instances(p.facts, p.goal)
		}
		if err != nil {
			return nil, unsupported(p.Position, "%v", err)
		}
		out.Obligations = append(out.Obligations, p.Obligation)
	}
	return out, nil
}

// check records a point. After one that cannot hold, nothing later on the path
// matters: either it is refuted, or the path is impossible.
func (r *sliceRun) check(goal sliceBool, reason string, at token.Position, callee string) {
	if r.dead || goal.op == "true" {
		return
	}
	r.points = append(r.points, slicePoint{Obligation{Position: at, Reason: reason, Callee: callee, Abstract: r.abstract}, slices.Clip(r.facts), goal})
	r.dead = goal.op == "false"
}

func (r *sliceRun) env(ints map[string]sliceInt, views map[string]sliceView, now sliceHeap, old *sliceHeap) *sliceEnv {
	return &sliceEnv{terms: r.terms, ints: maps.Clone(ints), views: maps.Clone(views), now: now.clone(), old: old, under: sliceTrue}
}

// nothing is h without any permission.
func (r *sliceRun) nothing(h sliceHeap) sliceHeap {
	out := h.clone()
	for o := range out.held {
		out.held[o] = make([]bool, len(out.held[o]))
	}
	return out
}

func (r *sliceRun) cells(h sliceHeap, o *sliceObject) []sliceInt {
	out := make([]sliceInt, o.size)
	for i := range out {
		out[i] = r.terms.read(h.arr[o], sliceNum(int64(i)))
	}
	return out
}

func (r *sliceRun) withCells(cells []sliceInt) *sliceArray {
	a := r.terms.array("cells")
	a.cells = cells
	return a
}

// forget gives every cell of v an unknown value and returns the names used.
func (r *sliceRun) forget(h *sliceHeap, v sliceView) map[string]bool {
	names := map[string]bool{}
	if v.obj.size < 0 {
		h.arr[v.obj] = r.terms.array("s")
		return names
	}
	cells := r.cells(*h, v.obj)
	n, _ := v.len.known()
	for i := v.off; i < v.off+n; i++ {
		cells[i] = r.terms.fresh("cell")
		names[cells[i].names()[0]] = true
	}
	h.arr[v.obj] = r.withCells(cells)
	return names
}

// pinned returns the slice that a quantified clause reads at exactly its bound
// variable, whatever else holds. Where the clause is well formed, its guard is
// then false outside that slice, so the indices of the slice are all that count.
func (e *sliceEnv) pinned(q sliceClause) (sliceView, error) {
	b, ok := ast.Unparen(q.body).(*ast.BinaryExpr)
	if ok && b.Op != token.LAND && b.Op != token.LOR {
		var found *sliceView
		ast.Inspect(b, func(n ast.Node) bool {
			if idx, ok := n.(*ast.IndexExpr); ok && found == nil && identNamed(ast.Unparen(idx.Index), q.bound) {
				if v, err := e.view(idx.X); err == nil {
					found = &v
				}
			}
			return true
		})
		if found != nil {
			return *found, nil
		}
	}
	return sliceView{}, fmt.Errorf("a quantified clause must compare an element at its bound variable")
}

// clause evaluates a value clause: what it states, that at an arbitrary index,
// and the permission it needs there.
func (r *sliceRun) clause(q sliceClause, e *sliceEnv) (sliceFact, sliceBool, sliceBool, error) {
	if q.bound == "" {
		b, err := e.bool(q.body)
		return sliceFact{plain: b}, b, sliceAll(e.need...), err
	}
	v, err := e.pinned(q)
	if err != nil {
		return sliceFact{}, sliceFalse, sliceFalse, err
	}
	guard, body, need, err := e.quantified(q, r.terms.fresh(q.bound))
	if err != nil {
		return sliceFact{}, sliceFalse, sliceFalse, err
	}
	each := func(k sliceInt) sliceBool {
		g, b, _, _ := e.quantified(q, k) // it cannot fail: only k differs
		return sliceImplies(g, b)
	}
	fact := sliceFact{each: each}
	if n, ok := v.len.known(); ok {
		all := make([]sliceBool, n)
		for i := range all {
			all[i] = each(sliceNum(int64(i)))
		}
		fact = sliceFact{plain: sliceAll(all...)}
	}
	return fact, sliceImplies(guard, body), need, nil
}

// produce assumes clauses in order, starting from the permission in heap. Each
// must be well formed given the ones before it.
func (r *sliceRun) produce(qs []sliceClause, ints map[string]sliceInt, views map[string]sliceView, heap, old *sliceHeap, reason string) error {
	for _, q := range qs {
		e := r.env(ints, views, *heap, old)
		v, owns, err := e.ownership(q)
		if err != nil {
			return unsupported(q.pos, "%s: %v", q.kind, err)
		}
		if owns {
			if n, ok := v.len.known(); v.obj.size < 0 && heap.held[v.obj][0] || ok && v.obj.size >= 0 && slices.Contains(heap.held[v.obj][v.off:v.off+n], true) {
				return unsupported(q.pos, "%s: permission to the same elements twice", q.kind)
			}
			r.forget(heap, v)
			heap.set(v, true)
			continue
		}
		fact, _, need, err := r.clause(q, e)
		if err != nil {
			return unsupported(q.pos, "%s: %v", q.kind, err)
		}
		r.check(need, reason, q.pos, "")
		r.facts = append(slices.Clip(r.facts), fact)
	}
	return nil
}

// consume checks clauses in order and gives their permission away. Values are
// read in the state before any was given. It returns what is left.
func (r *sliceRun) consume(qs []sliceClause, ints map[string]sliceInt, views map[string]sliceView, now sliceHeap, old *sliceHeap, reason string, at func(sliceClause) token.Position, callee string) (sliceHeap, error) {
	left := now.clone()
	for _, q := range qs {
		e := r.env(ints, views, now, old)
		v, owns, err := e.ownership(q)
		if err != nil {
			return left, unsupported(q.pos, "%s: %v", q.kind, err)
		}
		if owns {
			r.check(left.whole(v, r.terms.fresh("k")), reason+": permission", at(q), callee)
			left.set(v, false)
			continue
		}
		// What it reads is framed: the clauses themselves were well formed.
		_, goal, _, err := r.clause(q, e)
		if err != nil {
			return left, unsupported(q.pos, "%s: %v", q.kind, err)
		}
		r.check(goal, reason, at(q), callee)
	}
	return left, nil
}

const sliceAccess = "slice access needs permission"

// value evaluates an integer in the current state.
func (r *sliceRun) value(x ast.Expr, at token.Pos) (sliceInt, error) {
	e := r.env(r.ints, r.views, r.heap, nil)
	v, err := e.int(x)
	if err != nil {
		return v, r.fail(x.Pos(), "%v", err)
	}
	r.check(sliceAll(e.need...), sliceAccess, r.at(at), "")
	return v, nil
}

func (r *sliceRun) statement(st ast.Stmt) error {
	switch x := st.(type) {
	case *ast.ExprStmt:
		if call, ok := x.X.(*ast.CallExpr); ok {
			return r.call(call)
		}
	case *ast.ForStmt:
		return r.loop(x)
	case *ast.IncDecStmt:
		op := map[token.Token]token.Token{token.INC: token.ADD_ASSIGN, token.DEC: token.SUB_ASSIGN}[x.Tok]
		return r.assign(x.X, op, &ast.BasicLit{ValuePos: x.TokPos, Kind: token.INT, Value: "1"}, st.Pos())
	case *ast.AssignStmt:
		if q, ok := r.asserts[r.at(st.Pos()).Offset]; ok {
			r.used[r.at(st.Pos()).Offset] = true
			return r.assertion(q)
		}
		if len(x.Lhs) == 1 && len(x.Rhs) == 1 {
			return r.assign(x.Lhs[0], x.Tok, x.Rhs[0], st.Pos())
		}
	}
	return r.fail(st.Pos(), "unsupported statement %T with slices", st)
}

func (r *sliceRun) assign(to ast.Expr, op token.Token, from ast.Expr, at token.Pos) error {
	id, named := to.(*ast.Ident)
	if op == token.DEFINE {
		_, isInt := r.ints[identName(id)]
		_, isView := r.views[identName(id)]
		if !named || isInt || isView || r.functions[id.Name] != nil || !stableLocalName(id.Name) {
			return r.fail(to.Pos(), "locals need new stable names")
		}
		_, marked := r.shared[r.at(id.Pos()).Offset]
		if lit, ok := ast.Unparen(from).(*ast.CompositeLit); ok {
			e := r.env(r.ints, r.views, r.heap, nil)
			cells, err := e.literal(lit)
			if err != nil || !marked || r.inLoop {
				return r.fail(to.Pos(), "only `x@ := [N]int{..}` outside a loop can declare an array")
			}
			r.used[r.at(id.Pos()).Offset] = true
			r.check(sliceAll(e.need...), sliceAccess, r.at(at), "")
			v := sliceView{obj: &sliceObject{size: int64(len(cells))}, len: sliceNum(int64(len(cells)))}
			r.views[id.Name] = v
			r.heap.arr[v.obj], r.heap.held[v.obj] = r.withCells(cells), make([]bool, len(cells))
			r.heap.set(v, true)
			return nil
		}
		if marked {
			return r.fail(to.Pos(), "only arrays can be shared here")
		}
	} else if op != token.ASSIGN && op != token.ADD_ASSIGN && op != token.SUB_ASSIGN {
		return r.fail(at, "unsupported assignment operator %s", op)
	}
	// A compound assignment reads its target first.
	if op == token.ADD_ASSIGN {
		from = &ast.BinaryExpr{X: to, OpPos: at, Op: token.ADD, Y: from}
	} else if op == token.SUB_ASSIGN {
		from = &ast.BinaryExpr{X: to, OpPos: at, Op: token.SUB, Y: &ast.ParenExpr{X: from}}
	}
	if named {
		if _, ok := r.ints[id.Name]; !ok && op != token.DEFINE {
			return r.fail(to.Pos(), "assignment to an unsupported variable")
		}
		v, err := r.value(from, at)
		r.ints = maps.Clone(r.ints)
		r.ints[id.Name] = v
		return err
	}
	idx, ok := to.(*ast.IndexExpr)
	if !ok {
		return r.fail(to.Pos(), "unsupported assignment target")
	}
	v, err := r.value(from, at)
	if err != nil {
		return err
	}
	e := r.env(r.ints, r.views, r.heap, nil)
	view, err := e.view(idx.X)
	if err != nil {
		return r.fail(to.Pos(), "%v", err)
	}
	k, err := r.value(idx.Index, at)
	if err != nil {
		return err
	}
	r.check(r.heap.readable(view, k), sliceAccess, r.at(at), "") // permission is never partial here
	where := k.add(view.off)
	if n, ok := where.known(); ok && view.obj.size >= 0 && (n < 0 || n >= view.obj.size) {
		return nil // the point just recorded cannot hold
	}
	r.heap = r.heap.clone()
	r.heap.arr[view.obj] = r.terms.store(r.heap.arr[view.obj], where, v)
	return nil
}

// assertion checks top-level conjuncts in order. `&&` adds permission up, and
// an assertion gives none away. What it states is known afterwards.
func (r *sliceRun) assertion(q sliceClause) error {
	bad := func(err error) error { return unsupported(q.pos, "assert: %v", err) }
	if q.bound != "" {
		e := r.env(r.ints, r.views, r.heap, nil)
		v, owns, err := e.ownership(q)
		if err != nil {
			return bad(err)
		}
		if owns {
			r.check(r.heap.whole(v, r.terms.fresh("k")), "slice assertion: permission", q.pos, "")
			return nil
		}
		fact, goal, need, err := r.clause(q, e)
		if err != nil {
			return bad(err)
		}
		r.check(need, "slice assertion: permission", q.pos, "")
		r.check(goal, "assertion", q.pos, "")
		r.facts = append(slices.Clip(r.facts), fact)
		return nil
	}
	type cell struct {
		obj *sliceObject
		at  sliceInt
	}
	var demanded []cell
	var walk func(ast.Expr) error
	walk = func(x ast.Expr) error {
		x = ast.Unparen(x)
		if b, ok := x.(*ast.BinaryExpr); ok && b.Op == token.LAND {
			if err := walk(b.X); err != nil {
				return err
			}
			return walk(b.Y)
		}
		e := r.env(r.ints, r.views, r.heap, nil)
		if call, ok := x.(*ast.CallExpr); ok && identNamed(call.Fun, "acc") {
			bad := fmt.Errorf("only full permission acc(&s[k]) is supported")
			if len(call.Args) != 1 {
				return bad
			}
			ref, ok := ast.Unparen(call.Args[0]).(*ast.UnaryExpr)
			if !ok || ref.Op != token.AND {
				return bad
			}
			idx, ok := ast.Unparen(ref.X).(*ast.IndexExpr)
			if !ok {
				return bad
			}
			v, err := e.view(idx.X)
			if err != nil {
				return err
			}
			k, err := e.int(idx.Index)
			if err != nil {
				return err
			}
			ok2 := sliceAll(append(slices.Clone(e.need), r.heap.readable(v, k))...)
			c := cell{v.obj, k.add(v.off)}
			for _, d := range demanded {
				if d.obj == c.obj {
					ok2 = sliceAll(ok2, sliceRel("ne", d.at, c.at))
				}
			}
			demanded = append(demanded, c)
			r.check(ok2, "slice assertion: permission", q.pos, "")
			return nil
		}
		b, err := e.bool(x)
		if err != nil {
			return err
		}
		r.check(sliceAll(e.need...), "slice assertion: permission", q.pos, "")
		r.check(b, "assertion", q.pos, "")
		r.facts = append(slices.Clip(r.facts), sliceFact{plain: b})
		return nil
	}
	if err := walk(q.body); err != nil {
		return bad(err)
	}
	return nil
}
