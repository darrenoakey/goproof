package heap

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// transfer is an immutable call plan. Pointer formals cannot be rebound in
// this fragment, so capturing a formal index captures its entry identity.
type transfer struct {
	pos      token.Pos
	callee   *source
	pointers []int
	scalars  []*value
	deferred bool
}

func (s *source) addTransfer(call *ast.CallExpr, deferred bool, pos token.Pos) error {
	if !s.allowCalls || call.Ellipsis.IsValid() {
		return s.fail(pos, "nested heap calls and variadic arguments are unsupported")
	}
	id, ok := call.Fun.(*ast.Ident)
	if !ok {
		return s.fail(pos, "heap calls require a direct local function name")
	}
	fn, ok := s.lookup(id.Name).(*types.Func)
	if !ok || fn.Pkg() != s.pkg {
		return s.fail(pos, "heap calls require a local function")
	}
	var decl *ast.FuncDecl
	for _, node := range s.file.Decls {
		if d, ok := node.(*ast.FuncDecl); ok && d.Recv == nil && d.Name.Pos() == fn.Pos() {
			decl = d
			break
		}
	}
	if decl == nil || decl == s.fn {
		return s.fail(pos, "heap calls require a nonrecursive definition in the same file")
	}
	target, err := parseSource(s.fset, s.pkg, s.file, decl, s.intWidth, false, s.raw, s.info)
	if err != nil {
		return err
	}
	if target.cellType != s.cellType || target.result != "" || len(call.Args) != len(target.pointerFormals) {
		return s.fail(pos, "heap calls require void callees with matching pointer and integer formals")
	}
	plan := &transfer{pos: pos, callee: target, deferred: deferred}
	for i, arg := range call.Args {
		if target.pointerFormals[i] {
			index, ok := s.parameter(arg)
			if !ok {
				return s.fail(pos, "heap calls can capture only caller pointer formals")
			}
			plan.pointers = append(plan.pointers, index)
		} else {
			v, err := s.expression(arg, exprContext{}, 0)
			if err != nil {
				return err
			}
			if v.ptr || v.width != target.width {
				return s.fail(pos, "heap call needs matching integer arguments")
			}
			plan.scalars = append(plan.scalars, v)
		}
	}
	if !slices.Contains(s.deps, id.Name) {
		s.deps = append(s.deps, id.Name)
	}
	s.steps = append(s.steps, step{pos: pos, call: plan})
	return nil
}

type invocation struct {
	plan    *transfer
	scalars []*Expr
}

func (w *world) capture(plan *transfer) invocation {
	c := invocation{plan: plan}
	for _, v := range plan.scalars {
		c.scalars = append(c.scalars, w.eval(v, truth(true), plan.pos, true))
	}
	return c
}

func (w *world) invoke(c invocation) {
	plan := c.plan
	// Every formal gets its captured cell identity, so two aliased actuals
	// spend from the same cell. The old heap for this callee is exactly the
	// current call-time heap, not the registration or outer entry snapshot.
	inner := world{
		source: plan.callee, guard: w.guard, current: w.current, initial: w.current,
		goals: w.goals, invocation: plan.pos, scalars: c.scalars,
	}
	for _, i := range plan.pointers {
		inner.layout.References = append(inner.layout.References, w.ref(i))
	}
	if !inner.resources() {
		w.check(plan.pos, "heap call requires nonnull cells and feasible aliased permissions", truth(false))
		return
	}
	for cell := range inner.held {
		if inner.held[cell].Cmp(&w.held[cell]) > 0 {
			w.check(plan.pos, "heap call requires sufficient permission", truth(false))
			return
		}
	}
	for _, q := range inner.source.requires {
		if q.permission == nil {
			cond := inner.eval(q.predicate, truth(true), plan.pos, false)
			w.check(plan.pos, "heap call precondition", cond)
			inner.guard = and(inner.guard, cond)
		}
	}
	w.guard = inner.guard
	for cell := range inner.held {
		w.held[cell].Sub(&w.held[cell], &inner.held[cell])
	}
	// A separate body proof is required by the program leader. At the call
	// site replay that same restricted straight-line body in the transferred
	// heap: no assumed arbitrary effects, permissions or snapshots.
	// Leaf bodies cannot branch or register calls. Work through normal
	// exit with the same execution engine used for the top-level proof.
	inner.walk(inner.source.steps)
	for _, q := range plan.callee.ensures {
		if q.permission == nil {
			continue // not assumed; independently verified on the inline state
		}
		cell := inner.ref(q.ptr)
		inner.returned[cell].Add(&inner.returned[cell], q.permission)
	}
	for cell := range inner.held {
		if inner.returned[cell].Cmp(&inner.held[cell]) > 0 || (cell == 0 && inner.returned[cell].Sign() != 0) {
			w.check(plan.pos, "heap call returned permissions exceed the transferred permissions", truth(false))
			return
		}
	}
	w.current = inner.current
	for cell := range inner.held {
		w.held[cell].Add(&w.held[cell], &inner.returned[cell])
	}
}
