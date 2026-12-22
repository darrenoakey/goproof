package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"slices"
)

// Before a function is run, it is rewritten into the statements that the executor
// has. Each rewriting is the one that Gobra's desugarer does;
// docs/parity-lanes/flow/SEMANTICS.md says where. Where the order that Gobra uses
// gives another result than Go's, the function is refused. A statement that is not
// known here stays as it is: the executor or the lane that owns it decides.

// flowTree is what the rewriting asks about the tree that it works on: that of
// the package lane (raw_flow_forms.go) or of the shared parser (raw_flow_shared.go).
type flowTree interface {
	// walk visits n and all below it. known is false if some node was not known.
	walk(n ast.Node, visit func(ast.Node) bool) (known bool)
	// call says how many results a call has and whether it runs as a statement.
	// A conversion, a builtin or a pure function is only a value.
	call(x *ast.CallExpr) (results int, runs, known bool)
	declares(id *ast.Ident) bool // whether := declares id there
	stays(st ast.Stmt) bool      // an annotation that is filed by its position
	prefix() string              // starts new names; no source has such a name
	// The next four record what is known of a new node.
	same(new, old ast.Node)                          // everything that is known of old
	typed(new, like ast.Expr)                        // its type is that of like
	condition(new ast.Expr)                          // it is a Boolean
	result(name *ast.Ident, of *ast.CallExpr, i int) // it holds result i of a call
	// targets says that the statement x, a call, assigns its results to names.
	targets(x *ast.CallExpr, names []*ast.Ident)
}

// flowRewriter rewrites one function.
type flowRewriter struct {
	t       flowTree
	returns []string // the names of the results
	n       int
}

// flowRefusal stops the rewriting of a function.
type flowRefusal struct {
	at   token.Pos
	what string
}

func (w *flowRewriter) refuse(at token.Pos, what string) {
	panic(flowRefusal{at, what})
}

// flowRewrite returns a copy of body. The tree itself is not changed.
func flowRewrite(t flowTree, body *ast.BlockStmt, results []string) (out *ast.BlockStmt, refused *flowRefusal) {
	defer func() {
		switch x := recover().(type) {
		case nil:
		case flowRefusal:
			out, refused = nil, &x
		default:
			panic(x)
		}
	}()
	return (&flowRewriter{t: t, returns: results}).block(body), nil
}

// walk refuses a tree with a node that is not known.
func (w *flowRewriter) walk(n ast.Node, visit func(ast.Node) bool) {
	if !w.t.walk(n, visit) {
		w.refuse(n.Pos(), "a construct that is not known")
	}
}

// name is a new variable, placed at the source that it stands for.
func (w *flowRewriter) name(at token.Pos) *ast.Ident {
	w.n++
	return &ast.Ident{NamePos: at, Name: fmt.Sprintf("%s%d", w.t.prefix(), w.n)}
}

// hold gives a value to a new variable.
func (w *flowRewriter) hold(e ast.Expr) (ast.Stmt, *ast.Ident) {
	id := w.name(e.Pos())
	w.t.typed(id, e)
	return flowAssign(id, token.DEFINE, e), id
}

func flowAssign(to ast.Expr, tok token.Token, from ast.Expr) ast.Stmt {
	return &ast.AssignStmt{Lhs: []ast.Expr{to}, TokPos: to.Pos(), Tok: tok, Rhs: []ast.Expr{from}}
}

func (w *flowRewriter) block(b *ast.BlockStmt) *ast.BlockStmt {
	out := &ast.BlockStmt{Lbrace: b.Lbrace, List: w.list(b.List), Rbrace: b.Rbrace}
	w.t.same(out, b)
	return out
}

func (w *flowRewriter) list(in []ast.Stmt) (out []ast.Stmt) {
	for _, st := range in {
		out = append(out, w.statement(st, nil)...)
	}
	return out
}

// flowOne makes one statement of list. The names that list declares are not in
// scope after it.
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
	if w.t.stays(st) {
		return []ast.Stmt{st}
	}
	if label != nil {
		loop := false
		switch st.(type) {
		case *ast.ForStmt, *ast.RangeStmt:
			loop = true
		}
		if !loop { // no jump goes to it, see flowJumps
			first := &ast.LabeledStmt{Label: label.Label, Colon: label.Colon, Stmt: &ast.EmptyStmt{Semicolon: label.Colon, Implicit: true}}
			return append([]ast.Stmt{first}, w.statement(st, nil)...)
		}
	}
	switch x := st.(type) {
	case *ast.BlockStmt:
		return []ast.Stmt{w.block(x)}
	case *ast.LabeledStmt:
		return w.statement(x.Stmt, x)
	case *ast.DeclStmt:
		return w.declaration(x)
	case *ast.AssignStmt:
		return w.assignment(x)
	case *ast.ExprStmt:
		call, ok := feUnparen(x.X).(*ast.CallExpr)
		if !ok || !w.runs(call) {
			break
		}
		pre, call := w.arguments(call)
		return append(pre, &ast.ExprStmt{X: call})
	case *ast.ReturnStmt:
		return w.back(x)
	case *ast.IfStmt:
		return []ast.Stmt{w.conditional(x)}
	case *ast.SwitchStmt:
		return []ast.Stmt{w.cases(x)}
	case *ast.ForStmt:
		return []ast.Stmt{w.loop(x, label)}
	case *ast.RangeStmt:
		out := *x
		out.Body = w.block(x.Body)
		w.t.same(&out, x)
		if label != nil {
			return []ast.Stmt{&ast.LabeledStmt{Label: label.Label, Colon: label.Colon, Stmt: &out}}
		}
		return []ast.Stmt{&out}
	case *feStmt:
		if x.Op == "ghost" { // what it declares is in scope after it
			return w.statement(x.Body[0], nil)
		}
		if len(x.Body) != 0 && x.Extra == nil {
			out := *x
			out.Body = w.list(x.Body)
			w.t.same(&out, x)
			return []ast.Stmt{&out}
		}
	}
	return []ast.Stmt{st}
}

// ---- calls in expressions

// runs reports whether a call is one that runs as a statement.
func (w *flowRewriter) runs(x *ast.CallExpr) bool {
	_, runs, known := w.t.call(x)
	if !known {
		w.refuse(x.Pos(), "a call of something that is not one function")
	}
	return runs
}

// calls reports whether evaluating e runs a call.
func (w *flowRewriter) calls(e ast.Expr) bool {
	found := false
	w.walk(e, func(n ast.Node) bool {
		if x, ok := n.(*ast.CallExpr); ok && !found {
			found = w.runs(x)
		}
		return !found
	})
	return found
}

// hoist takes the calls out of e: they run first, from left to right, and e uses
// their results.
func (w *flowRewriter) hoist(e ast.Expr) (pre []ast.Stmt, out ast.Expr) {
	if !w.calls(e) {
		return nil, e
	}
	defer func() {
		if _, name := out.(*ast.Ident); !name {
			w.t.same(out, e)
		}
	}()
	switch x := e.(type) {
	case *ast.ParenExpr:
		pre, in := w.hoist(x.X)
		return pre, &ast.ParenExpr{Lparen: x.Lparen, X: in, Rparen: x.Rparen}
	case *ast.UnaryExpr:
		if x.Op == token.AND || x.Op == token.ARROW {
			break
		}
		pre, in := w.hoist(x.X)
		return pre, &ast.UnaryExpr{OpPos: x.OpPos, Op: x.Op, X: in}
	case *ast.BinaryExpr:
		if (x.Op == token.LAND || x.Op == token.LOR) && w.calls(x.Y) {
			w.refuse(x.Y.Pos(), "a call that only runs if the left operand of && or || asks for it")
		}
		first, a := w.hoist(x.X)
		second, b := w.hoist(x.Y)
		return append(first, second...), &ast.BinaryExpr{X: a, OpPos: x.OpPos, Op: x.Op, Y: b}
	case *ast.CallExpr:
		pre, call := w.arguments(x)
		results, runs, _ := w.t.call(x)
		if !runs {
			return pre, call
		}
		if results != 1 {
			w.refuse(x.Pos(), "a call without exactly one result in an expression")
		}
		to := w.name(x.Pos())
		w.t.result(to, x, 0)
		return append(pre, flowAssign(to, token.DEFINE, call)), to
	}
	w.refuse(e.Pos(), fmt.Sprintf("a call inside a %T", e))
	return nil, e
}

func (w *flowRewriter) hoistAll(in []ast.Expr) (pre []ast.Stmt, out []ast.Expr) {
	for _, e := range in {
		p, x := w.hoist(e)
		pre, out = append(pre, p...), append(out, x)
	}
	return pre, out
}

// arguments is a copy of x whose arguments run no call.
func (w *flowRewriter) arguments(x *ast.CallExpr) ([]ast.Stmt, *ast.CallExpr) {
	if x.Ellipsis.IsValid() {
		w.refuse(x.Ellipsis, "a call with a variable number of arguments")
	}
	if w.calls(x.Fun) {
		w.refuse(x.Fun.Pos(), "a call in what is called")
	}
	pre, args := w.hoistAll(x.Args)
	out := &ast.CallExpr{Fun: x.Fun, Lparen: x.Lparen, Args: args, Rparen: x.Rparen}
	w.t.same(out, x)
	return pre, out
}

// results runs a call and names its results.
func (w *flowRewriter) results(x *ast.CallExpr) (pre []ast.Stmt, names []*ast.Ident) {
	n, runs, _ := w.t.call(x)
	if !runs {
		w.refuse(x.Pos(), "several values from something that is not a call of a function")
	}
	pre, call := w.arguments(x)
	for i := range n {
		id := w.name(x.Pos())
		w.t.result(id, x, i)
		names = append(names, id)
	}
	w.t.targets(call, names)
	return append(pre, &ast.ExprStmt{X: call}), names
}

// ---- assignments

// mentions reports whether e reads a variable of names.
func (w *flowRewriter) mentions(e ast.Expr, names []string) bool {
	found := false
	w.walk(e, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && slices.Contains(names, id.Name) {
			found = true
		}
		return !found
	})
	return found
}

// oneByOne assigns values to variables from left to right without temporaries,
// as Gobra does for := and var. Go reads every value first, so a value that
// reads a variable assigned before it is refused. A call in a value runs before
// all of the assignments in both.
func (w *flowRewriter) oneByOne(to []*ast.Ident, values []ast.Expr, store func(*ast.Ident, ast.Expr) ast.Stmt) (out []ast.Stmt) {
	pre, values := w.hoistAll(values)
	var before []string
	for i, id := range to {
		if w.mentions(values[i], before) {
			w.refuse(values[i].Pos(), "a value that reads a variable assigned before it, where Gobra and Go differ")
		}
		before = append(before, id.Name)
		out = append(out, w.unlessBlank(id, values[i], store))
	}
	return append(pre, out...)
}

// unlessBlank evaluates a value and stores it, unless in the blank name.
func (w *flowRewriter) unlessBlank(id *ast.Ident, value ast.Expr, store func(*ast.Ident, ast.Expr) ast.Stmt) ast.Stmt {
	if id.Name == "_" {
		st, _ := w.hold(value)
		return st
	}
	return store(id, value)
}

// assign is := for a name that is declared there, and = otherwise.
func (w *flowRewriter) assign(id *ast.Ident, value ast.Expr) ast.Stmt {
	if w.t.declares(id) {
		return flowAssign(id, token.DEFINE, value)
	}
	return flowAssign(id, token.ASSIGN, value)
}

func (w *flowRewriter) declaration(x *ast.DeclStmt) (out []ast.Stmt) {
	d, ok := x.Decl.(*ast.GenDecl)
	if !ok || d.Tok != token.VAR {
		return []ast.Stmt{x}
	}
	for _, spec := range d.Specs {
		v := spec.(*ast.ValueSpec)
		store := func(id *ast.Ident, value ast.Expr) ast.Stmt {
			one := &ast.ValueSpec{Names: []*ast.Ident{id}, Type: v.Type}
			if value != nil {
				one.Values = []ast.Expr{value}
			}
			w.t.same(one, v)
			return &ast.DeclStmt{Decl: &ast.GenDecl{TokPos: id.Pos(), Tok: token.VAR, Specs: []ast.Spec{one}}}
		}
		switch len(v.Values) {
		case 0:
			for _, id := range v.Names {
				if id.Name != "_" {
					out = append(out, store(id, nil))
				}
			}
		case len(v.Names):
			out = append(out, w.oneByOne(v.Names, v.Values, store)...)
		default:
			out = append(out, w.fromCall(x.Pos(), v.Names, v.Values, store)...)
		}
	}
	return out
}

// fromCall assigns the results of the one call in values from left to right.
func (w *flowRewriter) fromCall(at token.Pos, to []*ast.Ident, values []ast.Expr, store func(*ast.Ident, ast.Expr) ast.Stmt) []ast.Stmt {
	if len(values) != 1 {
		w.refuse(at, "an assignment of another shape")
	}
	call, ok := feUnparen(values[0]).(*ast.CallExpr)
	if !ok {
		w.refuse(at, "several variables with one value that is not a call")
	}
	out, from := w.results(call)
	if len(from) != len(to) {
		w.refuse(at, "a call with another number of results")
	}
	for i, id := range to {
		out = append(out, w.unlessBlank(id, from[i], store))
	}
	return out
}

// flowOps are the assignment operators, which become x = x op e.
var flowOps = map[token.Token]token.Token{
	token.ADD_ASSIGN: token.ADD, token.SUB_ASSIGN: token.SUB, token.MUL_ASSIGN: token.MUL, token.QUO_ASSIGN: token.QUO, token.REM_ASSIGN: token.REM,
	token.AND_ASSIGN: token.AND, token.OR_ASSIGN: token.OR, token.XOR_ASSIGN: token.XOR, token.SHL_ASSIGN: token.SHL, token.SHR_ASSIGN: token.SHR,
	token.AND_NOT_ASSIGN: token.AND_NOT,
}

func (w *flowRewriter) assignment(x *ast.AssignStmt) (out []ast.Stmt) {
	for _, e := range x.Lhs {
		if w.calls(e) {
			w.refuse(e.Pos(), "a call in what is assigned to")
		}
	}
	if op, ok := flowOps[x.Tok]; ok {
		if len(x.Lhs) != 1 || len(x.Rhs) != 1 {
			w.refuse(x.Pos(), "an assignment with an operator and several variables")
		}
		pre, value := w.hoist(x.Rhs[0])
		value = &ast.BinaryExpr{X: x.Lhs[0], OpPos: x.TokPos, Op: op, Y: &ast.ParenExpr{Lparen: value.Pos(), X: value, Rparen: value.End()}}
		w.t.typed(value, x.Lhs[0])
		return append(pre, flowAssign(x.Lhs[0], token.ASSIGN, value))
	}
	to := make([]*ast.Ident, len(x.Lhs))
	for i, e := range x.Lhs {
		id, ok := feUnparen(e).(*ast.Ident)
		if !ok && len(x.Lhs) == 1 && len(x.Rhs) == 1 { // the lane that owns the place assigns
			pre, value := w.hoist(x.Rhs[0])
			return append(pre, flowAssign(e, x.Tok, value))
		}
		if !ok {
			w.refuse(e.Pos(), "several assignments, one to something that is not a variable")
		}
		to[i] = id
	}
	switch {
	case len(to) != len(x.Rhs):
		return w.fromCall(x.Pos(), to, x.Rhs, w.assign)
	case x.Tok == token.DEFINE || len(to) == 1:
		return w.oneByOne(to, x.Rhs, w.assign)
	}
	// All values first, then all variables: a, b = b, a swaps them.
	out, values := w.hoistAll(x.Rhs)
	from := make([]*ast.Ident, len(to))
	for i, e := range values {
		var st ast.Stmt
		st, from[i] = w.hold(e)
		out = append(out, st)
	}
	for i, id := range to {
		if id.Name != "_" {
			out = append(out, flowAssign(id, token.ASSIGN, from[i]))
		}
	}
	return out
}

// back keeps a return, without calls in its values. Gobra assigns the results
// from left to right without temporaries, see oneByOne.
func (w *flowRewriter) back(x *ast.ReturnStmt) []ast.Stmt {
	if len(x.Results) == 0 {
		return []ast.Stmt{x}
	}
	out := &ast.ReturnStmt{Return: x.Return}
	w.t.same(out, x)
	if len(x.Results) == 1 && len(w.returns) > 1 {
		call, ok := feUnparen(x.Results[0]).(*ast.CallExpr)
		if !ok {
			w.refuse(x.Pos(), "a return with too few values")
		}
		pre, names := w.results(call)
		if len(names) != len(w.returns) {
			w.refuse(x.Pos(), "a return with another number of values")
		}
		for _, id := range names {
			out.Results = append(out.Results, id)
		}
		return append(pre, out)
	}
	if len(x.Results) != len(w.returns) {
		w.refuse(x.Pos(), "a return with another number of values")
	}
	pre, values := w.hoistAll(x.Results)
	for i, e := range values {
		if w.mentions(e, w.returns[:i]) {
			w.refuse(e.Pos(), "a return that reads a result it assigns first, where Gobra and Go differ")
		}
	}
	out.Results = values
	return append(pre, out)
}

// ---- blocks

// conditional is one block for the initializer, the calls of the condition and
// the statement. An else branch is a block of its own, so its calls run only if
// it is reached.
func (w *flowRewriter) conditional(x *ast.IfStmt) ast.Stmt {
	var before []ast.Stmt
	if x.Init != nil {
		if w.calls(x.Cond) {
			// Gobra runs these calls before the initializer assigns.
			w.refuse(x.Cond.Pos(), "a call in a condition after an initializer, where Gobra and Go differ")
		}
		before = w.statement(x.Init, nil)
	}
	pre, cond := w.hoist(x.Cond)
	out := &ast.IfStmt{If: x.If, Cond: cond, Body: w.block(x.Body)}
	if x.Else != nil {
		out.Else = flowOne(x.Else.Pos(), w.statement(x.Else, nil))
	}
	return flowOne(x.If, append(append(before, pre...), out))
}

// cases becomes a chain of if statements in the order of the source, the default
// last. The value is read once.
func (w *flowRewriter) cases(x *ast.SwitchStmt) ast.Stmt {
	w.noBreak(x.Body.List)
	var out []ast.Stmt
	if x.Init != nil {
		if x.Tag != nil && w.calls(x.Tag) {
			// Gobra runs these calls before the initializer assigns.
			w.refuse(x.Tag.Pos(), "a call in the value of a switch after an initializer, where Gobra and Go differ")
		}
		out = w.statement(x.Init, nil)
	}
	var value *ast.Ident
	if x.Tag != nil {
		pre, tag := w.hoist(x.Tag)
		var st ast.Stmt
		st, value = w.hold(tag)
		out = append(append(out, pre...), st)
	}
	var chain ast.Stmt
	for _, st := range x.Body.List {
		if c := st.(*ast.CaseClause); c.List == nil {
			if chain != nil {
				w.refuse(c.Pos(), "a second default")
			}
			chain = &ast.BlockStmt{Lbrace: c.Colon, List: w.list(c.Body), Rbrace: c.End()}
		}
	}
	for _, st := range slices.Backward(x.Body.List) {
		c := st.(*ast.CaseClause)
		if c.List == nil {
			continue
		}
		var cond ast.Expr
		for _, e := range slices.Backward(c.List) {
			if w.calls(e) {
				w.refuse(e.Pos(), "a call in a case, where Gobra and Go differ")
			}
			is := e
			if value != nil {
				is = &ast.BinaryExpr{X: value, OpPos: e.Pos(), Op: token.EQL, Y: &ast.ParenExpr{Lparen: e.Pos(), X: e, Rparen: e.End()}}
				w.t.condition(is)
			}
			if cond != nil {
				is = &ast.BinaryExpr{X: is, OpPos: e.Pos(), Op: token.LOR, Y: cond}
				w.t.condition(is)
			}
			cond = is
		}
		body := &ast.BlockStmt{Lbrace: c.Colon, List: w.list(c.Body), Rbrace: c.End()}
		chain = &ast.IfStmt{If: c.Case, Cond: cond, Body: body, Else: chain}
	}
	if chain != nil {
		out = append(out, chain)
	}
	return &ast.BlockStmt{Lbrace: x.Switch, List: out, Rbrace: x.Body.Rbrace}
}

// noBreak refuses a break without a label that belongs to the switch around
// list. In Go it leaves the switch, in Gobra the loop around the switch.
func (w *flowRewriter) noBreak(list []ast.Stmt) {
	for _, st := range list {
		w.walk(st, func(n ast.Node) bool {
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
	if x.Cond != nil && w.calls(x.Cond) {
		w.refuse(x.Cond.Pos(), "a call in the condition of a loop")
	}
	out := &ast.ForStmt{For: x.For, Cond: x.Cond} // its clauses are filed by its position
	w.t.same(out, x)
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
