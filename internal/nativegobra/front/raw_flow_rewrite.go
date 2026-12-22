package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"slices"
	"strings"
)

// The package lane rewrites a function, after its names and types were checked,
// into the statements that the executor of the jump lane has. Each rewriting is
// the one that Gobra's desugarer does; docs/parity-lanes/flow/SEMANTICS.md says
// where. Where the order that Gobra uses gives another result than Go's, the
// function is refused. raw_flow_forms.go then types the result once more, so a
// statement that was not rewritten completely is refused and not run.

// flowPrefix starts the names that the rewriting makes up. The loader refuses a
// file with a name of this form.
const flowPrefix = "goproof_"

// flowRewriter rewrites one function.
type flowRewriter struct {
	q *pkgFunc
	n int
}

// flowRefusal stops the rewriting of a function.
type flowRefusal struct {
	at   token.Pos
	what string
}

func (w *flowRewriter) refuse(at token.Pos, what string) {
	panic(flowRefusal{at, what})
}

// flowRewrite returns a copy of the body of q, or nil after a refusal.
func flowRewrite(q *pkgFunc) (body *ast.BlockStmt) {
	defer func() {
		switch x := recover().(type) {
		case nil:
		case flowRefusal:
			q.refuse(x.at, x.what)
			body = nil
		default:
			panic(x)
		}
	}()
	w := &flowRewriter{q: q}
	return w.block(q.decl.Body)
}

// name is a new variable, placed at the source that it stands for.
func (w *flowRewriter) name(at token.Pos) *ast.Ident {
	w.n++
	return &ast.Ident{NamePos: at, Name: fmt.Sprintf("%s%d", flowPrefix, w.n)}
}

func flowAssign(to *ast.Ident, tok token.Token, from ast.Expr) ast.Stmt {
	return &ast.AssignStmt{Lhs: []ast.Expr{to}, TokPos: to.NamePos, Tok: tok, Rhs: []ast.Expr{from}}
}

func (w *flowRewriter) block(b *ast.BlockStmt) *ast.BlockStmt {
	return &ast.BlockStmt{Lbrace: b.Lbrace, List: w.list(b.List), Rbrace: b.Rbrace}
}

func (w *flowRewriter) list(in []ast.Stmt) (out []ast.Stmt) {
	for _, st := range in {
		out = append(out, w.statement(st, nil)...)
	}
	return out
}

// one is a statement that does what list does. The names that list declares are
// not in scope after it.
func flowOne(at token.Pos, list []ast.Stmt) ast.Stmt {
	switch len(list) {
	case 0:
		return &ast.EmptyStmt{Semicolon: at, Implicit: true}
	case 1:
		return list[0]
	}
	return &ast.BlockStmt{Lbrace: at, List: list, Rbrace: at}
}

// statement is what st becomes, in the scope of st itself. label is that of a
// labelled statement.
func (w *flowRewriter) statement(st ast.Stmt, label *ast.LabeledStmt) []ast.Stmt {
	if label != nil {
		if _, ok := st.(*ast.ForStmt); !ok { // a jump to it is judged by raw_flow_forms.go
			first := &ast.LabeledStmt{Label: label.Label, Colon: label.Colon, Stmt: &ast.EmptyStmt{Semicolon: label.Colon, Implicit: true}}
			return append([]ast.Stmt{first}, w.statement(st, nil)...)
		}
	}
	switch x := st.(type) {
	case *ast.EmptyStmt, *ast.IncDecStmt, *ast.BranchStmt:
		return []ast.Stmt{st}
	case *ast.BlockStmt:
		return []ast.Stmt{w.block(x)}
	case *ast.LabeledStmt:
		return w.statement(x.Stmt, x)
	case *ast.DeclStmt:
		return w.declaration(x)
	case *ast.AssignStmt:
		if _, ok := w.q.file.lane.asserts[w.q.file.lane.at(st.Pos()).Offset]; ok {
			return []ast.Stmt{st}
		}
		return w.assignment(x)
	case *ast.ExprStmt:
		call, ok := x.X.(*ast.CallExpr)
		if !ok {
			w.refuse(st.Pos(), "an expression that is used as a statement")
		}
		pre, call := w.arguments(call)
		return append(pre, &ast.ExprStmt{X: call})
	case *ast.ReturnStmt:
		return w.returns(x)
	case *ast.IfStmt:
		return []ast.Stmt{w.conditional(x)}
	case *ast.SwitchStmt:
		return []ast.Stmt{w.cases(x)}
	case *ast.ForStmt:
		return []ast.Stmt{w.loop(x, label)}
	}
	w.refuse(st.Pos(), fmt.Sprintf("a %T statement", st))
	return nil
}

// ---- calls in expressions

func flowCalls(e ast.Expr) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		if _, ok := n.(*ast.CallExpr); ok {
			found = true
		}
		return !found
	})
	return found
}

// hoist takes the calls out of e: they run first, from left to right, and e uses
// their results.
func (w *flowRewriter) hoist(e ast.Expr) (pre []ast.Stmt, out ast.Expr) {
	switch x := e.(type) {
	case *ast.ParenExpr:
		pre, in := w.hoist(x.X)
		return pre, &ast.ParenExpr{Lparen: x.Lparen, X: in, Rparen: x.Rparen}
	case *ast.UnaryExpr:
		pre, in := w.hoist(x.X)
		return pre, &ast.UnaryExpr{OpPos: x.OpPos, Op: x.Op, X: in}
	case *ast.BinaryExpr:
		if (x.Op == token.LAND || x.Op == token.LOR) && flowCalls(x.Y) {
			w.refuse(x.Y.Pos(), "a call that only runs if the left operand of && or || asks for it")
		}
		first, a := w.hoist(x.X)
		second, b := w.hoist(x.Y)
		return append(first, second...), &ast.BinaryExpr{X: a, OpPos: x.OpPos, Op: x.Op, Y: b}
	case *ast.CallExpr:
		pre, call := w.arguments(x)
		if callee := w.q.calleeOf(call); callee == nil || len(callee.results) != 1 {
			w.refuse(x.Pos(), "a call without exactly one result in an expression")
		}
		to := w.name(x.Pos())
		return append(pre, flowAssign(to, token.DEFINE, call)), to
	}
	if flowCalls(e) {
		w.refuse(e.Pos(), fmt.Sprintf("a call inside a %T", e))
	}
	return nil, e
}

func (w *flowRewriter) hoistAll(in []ast.Expr) (pre []ast.Stmt, out []ast.Expr) {
	for _, e := range in {
		p, x := w.hoist(e)
		pre, out = append(pre, p...), append(out, x)
	}
	return pre, out
}

// arguments is a copy of x whose arguments have no call.
func (w *flowRewriter) arguments(x *ast.CallExpr) ([]ast.Stmt, *ast.CallExpr) {
	if x.Ellipsis.IsValid() {
		w.refuse(x.Ellipsis, "a call with a variable number of arguments")
	}
	pre, args := w.hoistAll(x.Args)
	return pre, &ast.CallExpr{Fun: x.Fun, Lparen: x.Lparen, Args: args, Rparen: x.Rparen}
}

// results runs a call and names its results.
func (w *flowRewriter) results(x *ast.CallExpr) (pre []ast.Stmt, names []*ast.Ident) {
	pre, call := w.arguments(x)
	callee := w.q.calleeOf(call)
	if callee == nil {
		w.refuse(x.Pos(), "a call of something that is not one function")
	}
	for range callee.results {
		names = append(names, w.name(x.Pos()))
	}
	if w.q.targets == nil {
		w.q.targets = map[*ast.CallExpr][]*ast.Ident{}
	}
	w.q.targets[call] = names
	return append(pre, &ast.ExprStmt{X: call}), names
}

// ---- assignments

// flowMentions reports whether e reads a variable of names.
func flowMentions(e ast.Expr, names []string) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && slices.Contains(names, id.Name) {
			found = true
		}
		return !found
	})
	return found
}

// oneByOne assigns values to variables from left to right without temporaries,
// as Gobra does for := and var. Go reads every value first, so a value that
// reads a variable assigned before it is refused.
func (w *flowRewriter) oneByOne(to []*ast.Ident, tok func(*ast.Ident) token.Token, values []ast.Expr) (out []ast.Stmt) {
	pre, values := w.hoistAll(values)
	var before []string
	for i, id := range to {
		if flowMentions(values[i], before) {
			w.refuse(values[i].Pos(), "a value that reads a variable assigned before it, where Gobra and Go differ")
		}
		before = append(before, id.Name)
		out = append(out, w.store(id, tok(id), values[i]))
	}
	return append(pre, out...)
}

// store assigns to a variable, or evaluates only if it is blank.
func (w *flowRewriter) store(id *ast.Ident, tok token.Token, value ast.Expr) ast.Stmt {
	if id.Name == "_" {
		return flowAssign(w.name(id.Pos()), token.DEFINE, value)
	}
	return flowAssign(id, tok, value)
}

// token is := for a name that the checker declared there, and = otherwise.
func (w *flowRewriter) token(id *ast.Ident) token.Token {
	if w.q.declared[id] {
		return token.DEFINE
	}
	return token.ASSIGN
}

func (w *flowRewriter) declaration(x *ast.DeclStmt) (out []ast.Stmt) {
	d, ok := x.Decl.(*ast.GenDecl)
	if !ok || d.Tok != token.VAR {
		w.refuse(x.Pos(), "a local declaration that is not of variables")
	}
	for _, spec := range d.Specs {
		v := spec.(*ast.ValueSpec)
		switch {
		case len(v.Values) == 0:
			for _, id := range v.Names {
				if id.Name != "_" {
					one := &ast.ValueSpec{Names: []*ast.Ident{id}, Type: v.Type}
					out = append(out, &ast.DeclStmt{Decl: &ast.GenDecl{TokPos: id.Pos(), Tok: token.VAR, Specs: []ast.Spec{one}}})
				}
			}
		case len(v.Values) == len(v.Names):
			out = append(out, w.oneByOne(v.Names, func(*ast.Ident) token.Token { return token.DEFINE }, v.Values)...)
		default:
			out = append(out, w.fromCall(x.Pos(), v.Names, func(*ast.Ident) token.Token { return token.DEFINE }, v.Values)...)
		}
	}
	return out
}

// fromCall assigns the results of the one call in values from left to right.
func (w *flowRewriter) fromCall(at token.Pos, to []*ast.Ident, tok func(*ast.Ident) token.Token, values []ast.Expr) []ast.Stmt {
	if len(values) != 1 {
		w.refuse(at, "an assignment of another shape")
	}
	call, ok := ast.Unparen(values[0]).(*ast.CallExpr)
	if !ok {
		w.refuse(at, "several variables with one value that is not a call")
	}
	out, from := w.results(call)
	if len(from) != len(to) {
		w.refuse(at, "a call with another number of results")
	}
	for i, id := range to {
		out = append(out, w.store(id, tok(id), from[i]))
	}
	return out
}

// flowOps are the assignment operators that become x = x op e. The executor has
// += and -= itself.
var flowOps = map[token.Token]token.Token{token.MUL_ASSIGN: token.MUL, token.QUO_ASSIGN: token.QUO, token.REM_ASSIGN: token.REM}

func (w *flowRewriter) assignment(x *ast.AssignStmt) (out []ast.Stmt) {
	to := make([]*ast.Ident, len(x.Lhs))
	for i, e := range x.Lhs {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			w.refuse(e.Pos(), "an assignment to something that is not a variable")
		}
		to[i] = id
	}
	switch {
	case x.Tok != token.ASSIGN && x.Tok != token.DEFINE:
		if len(to) != 1 || len(x.Rhs) != 1 {
			w.refuse(x.Pos(), "an assignment with an operator and several variables")
		}
		pre, value := w.hoist(x.Rhs[0])
		if op, ok := flowOps[x.Tok]; ok {
			value = &ast.BinaryExpr{X: to[0], OpPos: x.TokPos, Op: op, Y: value}
			return append(pre, flowAssign(to[0], token.ASSIGN, value))
		}
		if x.Tok != token.ADD_ASSIGN && x.Tok != token.SUB_ASSIGN {
			w.refuse(x.TokPos, "the assignment operator "+x.Tok.String())
		}
		return append(pre, flowAssign(to[0], x.Tok, value))
	case len(to) != len(x.Rhs):
		return w.fromCall(x.Pos(), to, w.token, x.Rhs)
	case x.Tok == token.DEFINE || len(to) == 1:
		return w.oneByOne(to, w.token, x.Rhs)
	}
	// All values first, then all variables: a, b = b, a swaps them.
	out, values := w.hoistAll(x.Rhs)
	from := make([]*ast.Ident, len(to))
	for i, e := range values {
		from[i] = w.name(x.Rhs[i].Pos())
		out = append(out, flowAssign(from[i], token.DEFINE, e))
	}
	for i, id := range to {
		if id.Name != "_" {
			out = append(out, flowAssign(id, token.ASSIGN, from[i]))
		}
	}
	return out
}

// returns keeps a return as it is, without calls in its values. Gobra assigns
// the results from left to right without temporaries, see oneByOne.
func (w *flowRewriter) returns(x *ast.ReturnStmt) []ast.Stmt {
	results := w.q.results
	if len(x.Results) == 0 {
		return []ast.Stmt{x}
	}
	if len(x.Results) == 1 && len(results) > 1 {
		call, ok := ast.Unparen(x.Results[0]).(*ast.CallExpr)
		if !ok {
			w.refuse(x.Pos(), "a return with too few values")
		}
		pre, names := w.results(call)
		if len(names) != len(results) {
			w.refuse(x.Pos(), "a return with another number of values")
		}
		out := &ast.ReturnStmt{Return: x.Return}
		for _, id := range names {
			out.Results = append(out.Results, id)
		}
		return append(pre, out)
	}
	if len(x.Results) != len(results) {
		w.refuse(x.Pos(), "a return with another number of values")
	}
	pre, values := w.hoistAll(x.Results)
	for i, e := range values {
		if flowMentions(e, results[:i]) {
			w.refuse(e.Pos(), "a return that reads a result it assigns first, where Gobra and Go differ")
		}
	}
	return append(pre, &ast.ReturnStmt{Return: x.Return, Results: values})
}

// ---- blocks

// conditional is one block for the initializer, the calls of the condition and
// the statement. An else branch is a block of its own, so its calls run only if
// it is reached.
func (w *flowRewriter) conditional(x *ast.IfStmt) ast.Stmt {
	var before []ast.Stmt
	if x.Init != nil {
		if flowCalls(x.Cond) {
			// Gobra runs these calls before the initializer assigns.
			w.refuse(x.Cond.Pos(), "a call in a condition after an initializer, where Gobra and Go differ")
		}
		before = w.statement(x.Init, nil)
	}
	pre, cond := w.hoist(x.Cond)
	out := &ast.IfStmt{If: x.If, Cond: cond, Body: w.block(x.Body)}
	if x.Else != nil {
		out.Else = flowOne(x.Else.Pos(), w.statement(x.Else, nil))
		if _, isIf := out.Else.(*ast.IfStmt); !isIf {
			if _, isBlock := out.Else.(*ast.BlockStmt); !isBlock {
				out.Else = &ast.BlockStmt{Lbrace: x.Else.Pos(), List: []ast.Stmt{out.Else}, Rbrace: x.Else.End()}
			}
		}
	}
	return flowOne(x.If, append(append(before, pre...), out))
}

// cases becomes a chain of if statements in the order of the source, the default
// last. The value is read once.
func (w *flowRewriter) cases(x *ast.SwitchStmt) ast.Stmt {
	flowNoBreak(w, x.Body.List)
	var out []ast.Stmt
	if x.Init != nil {
		if x.Tag != nil && flowCalls(x.Tag) {
			// Gobra runs these calls before the initializer assigns.
			w.refuse(x.Tag.Pos(), "a call in the value of a switch after an initializer, where Gobra and Go differ")
		}
		out = w.statement(x.Init, nil)
	}
	var value *ast.Ident
	if x.Tag != nil {
		pre, tag := w.hoist(x.Tag)
		value = w.name(x.Tag.Pos())
		out = append(append(out, pre...), flowAssign(value, token.DEFINE, tag))
	}
	var chain ast.Stmt
	var last *ast.CaseClause
	for _, st := range slices.Backward(x.Body.List) {
		c := st.(*ast.CaseClause)
		if c.List == nil {
			last = c
		}
	}
	if last != nil {
		chain = &ast.BlockStmt{Lbrace: last.Colon, List: w.list(last.Body), Rbrace: last.End()}
	}
	for _, st := range slices.Backward(x.Body.List) {
		c := st.(*ast.CaseClause)
		if c.List == nil {
			continue
		}
		var cond ast.Expr
		for _, e := range slices.Backward(c.List) {
			if flowCalls(e) {
				w.refuse(e.Pos(), "a call in a case, where Gobra and Go differ")
			}
			is := ast.Expr(&ast.ParenExpr{Lparen: e.Pos(), X: e, Rparen: e.End()})
			if value != nil {
				is = &ast.BinaryExpr{X: value, OpPos: e.Pos(), Op: token.EQL, Y: is}
			}
			if cond == nil {
				cond = is
			} else {
				cond = &ast.BinaryExpr{X: is, OpPos: e.Pos(), Op: token.LOR, Y: cond}
			}
		}
		body := &ast.BlockStmt{Lbrace: c.Colon, List: w.list(c.Body), Rbrace: c.End()}
		chain = &ast.IfStmt{If: c.Case, Cond: cond, Body: body, Else: chain}
	}
	if chain != nil {
		out = append(out, chain)
	}
	return &ast.BlockStmt{Lbrace: x.Switch, List: out, Rbrace: x.Body.Rbrace}
}

// flowNoBreak refuses a break without a label that belongs to the switch around
// list. In Go it leaves the switch, in Gobra the loop around the switch.
func flowNoBreak(w *flowRewriter, list []ast.Stmt) {
	for _, st := range list {
		ast.Inspect(st, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.ForStmt, *ast.RangeStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt:
				return false // it takes such a break itself; a switch in here is seen on its own
			case *ast.BranchStmt:
				if x.Tok == token.BREAK && x.Label == nil {
					w.refuse(x.Pos(), "a break that leaves a switch in Go and the loop around it in Gobra")
				}
				if x.Tok == token.FALLTHROUGH {
					w.refuse(x.Pos(), "fallthrough")
				}
			}
			return true
		})
	}
}

func (w *flowRewriter) loop(x *ast.ForStmt, label *ast.LabeledStmt) ast.Stmt {
	out := &ast.ForStmt{For: x.For, Cond: x.Cond} // its clauses are filed by its position
	if x.Cond != nil && flowCalls(x.Cond) {
		w.refuse(x.Cond.Pos(), "a call in the condition of a loop")
	}
	var before []ast.Stmt
	if x.Init != nil {
		if before = w.statement(x.Init, nil); len(before) == 1 {
			out.Init, before = before[0], nil
		}
	}
	out.Body = w.block(x.Body)
	if x.Post != nil {
		out.Post = flowOne(x.Post.Pos(), w.statement(x.Post, nil))
	}
	st := ast.Stmt(out)
	if label != nil {
		st = &ast.LabeledStmt{Label: label.Label, Colon: label.Colon, Stmt: out}
	}
	return flowOne(x.For, append(before, st))
}

// flowReserved reports a name that only the rewriting may use.
func flowReserved(name string) bool { return strings.HasPrefix(name, flowPrefix) }
