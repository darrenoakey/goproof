package front

import (
	"go/ast"
	"go/token"
	"slices"
)

// A deferred call, as DeferEncoding.scala has it: the statement reads the arguments
// and sets a flag, and after the body, where every return leads, the calls whose
// flag is set run, the last statement of the source first. The whole body becomes
//
//	flag := false; havoc arguments; $deferred { BODY } { if flag { f(arguments) } }

const flowDeferred = "$deferred"

func init() {
	feAddTyping("flow", feTyping{Stmts: map[string]func(*feCheck, *feScope, ast.Stmt){"stmt:defer": flowDeferTyping}})
	feAddLowering("flow", feLowering{Stmts: map[string]func(*jumpRun, ast.Stmt, jumpState, func(jumpState)){
		"stmt:" + flowDeferred: func(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
			x := st.(*feStmt)
			calls := func(s jumpState) { r.block(x.Body[1].(*ast.BlockStmt).List, s, nil, next) }
			back := func(at token.Pos, values []any, s jumpState) {
				if len(values) != 0 && len(values) != len(r.results) {
					r.stop(r.fail(at, "a return that forwards several results"))
					return
				}
				for i, v := range values {
					var ok bool
					if s, ok = r.set(s, r.results[i], v, at); !ok {
						return
					}
				}
				calls(s)
			}
			// The body is not in a block of its own: what follows needs its state.
			r.block(x.Body[0].(*ast.BlockStmt).List, s, []jumpTarget{{returns: back}}, calls)
		},
	}})
}

// flowDeferTyping: StmtTyping.scala:180. A deferred call follows the rules of one
// that is a statement.
func flowDeferTyping(c *feCheck, sc *feScope, st ast.Stmt) {
	x, ok := st.(*ast.DeferStmt)
	if !ok {
		c.refuse(st.Pos(), "defer of something that is not a call")
		return
	}
	c.stmt(sc, &ast.ExprStmt{X: x.Call})
}

// flowLater is one defer statement of the function that is rewritten.
type flowLater struct {
	at        token.Pos
	flag      *ast.Ident
	arguments []*ast.Ident
	call      *ast.CallExpr
}

// later is what a defer statement does where it stands.
func (w *flowRewriter) later(x *ast.DeferStmt) []ast.Stmt {
	t, ok := w.t.(flowShared)
	if !ok || !w.runs(x.Call) {
		w.refuse(x.Pos(), "defer of something that is not a call that runs")
	}
	if w.loops != 0 {
		w.refuse(x.Pos(), "defer in a loop, where Gobra and Go differ")
	}
	line := t.c.f.at(x.Pos()).Line
	if slices.ContainsFunc(w.deferred, func(d flowLater) bool { return t.c.f.at(d.at).Line == line }) {
		w.refuse(x.Pos(), "two defer statements on one line, where Gobra and Go differ")
	}
	out, call := w.arguments(x.Call)
	d := flowLater{at: x.Pos(), flag: w.name(x.Pos())}
	t.condition(d.flag)
	// hold reads a value here for the call later. A literal is the same then.
	hold := func(e ast.Expr) ast.Expr {
		switch e := feUnparen(e).(type) {
		case *ast.BasicLit:
			return e
		case *ast.Ident:
			if t.c.uses[e] == nil { // true, false, nil
				return e
			}
		}
		id := w.name(e.Pos())
		t.typed(id, e)
		d.arguments = append(d.arguments, id)
		out = append(out, flowAssign(id, token.ASSIGN, e))
		return id
	}
	switch fun := feUnparen(call.Fun).(type) {
	case *ast.Ident:
	case *ast.SelectorExpr:
		n := t.c.callee(call)
		if n == nil || n.fn == nil || n.fn.Recv == nil {
			w.refuse(x.Pos(), "defer of this call")
		}
		_, pointer := feUnparen(n.fn.Recv.List[0].Type).(*ast.StarExpr)
		if from := feUnder(t.c.typeOf(fun.X)); !pointer || feBad(from) || from.Kind != "pointer" {
			w.refuse(x.Pos(), "defer of a method whose receiver is not a pointer")
		}
		to := &ast.SelectorExpr{X: hold(fun.X), Sel: fun.Sel}
		t.same(to, fun)
		call.Fun = to
	default:
		w.refuse(x.Pos(), "defer of this call")
	}
	for i, e := range call.Args {
		call.Args[i] = hold(e)
	}
	yes := &ast.Ident{NamePos: x.Pos(), Name: "true"}
	t.condition(yes)
	d.call = call
	w.deferred = append(w.deferred, d)
	return append(out, flowAssign(d.flag, token.ASSIGN, yes))
}

// afterwards puts the deferred calls behind the body.
func (w *flowRewriter) afterwards(body *ast.BlockStmt) *ast.BlockStmt {
	if len(w.deferred) == 0 {
		return body
	}
	t := w.t.(flowShared)
	var before, calls []ast.Stmt
	for _, d := range w.deferred {
		no := &ast.Ident{NamePos: d.at, Name: "false"}
		t.condition(no)
		before = append(before, flowAssign(d.flag, token.DEFINE, no))
		if len(d.arguments) != 0 {
			var unset []ast.Expr
			for _, id := range d.arguments {
				unset = append(unset, id)
			}
			before = append(before, flowNew(d.at, flowHavoc, unset...))
		}
	}
	for _, d := range slices.Backward(w.deferred) { // statements are rewritten in source order
		run := flowBlock(d.at, []ast.Stmt{&ast.ExprStmt{X: d.call}})
		calls = append(calls, &ast.IfStmt{If: d.at, Cond: d.flag, Body: run})
	}
	all := flowNew(body.Pos(), flowDeferred).(*feStmt)
	all.Body = []ast.Stmt{body, flowBlock(body.Pos(), calls)}
	return &ast.BlockStmt{Lbrace: body.Lbrace, List: append(before, all), Rbrace: body.Rbrace}
}
