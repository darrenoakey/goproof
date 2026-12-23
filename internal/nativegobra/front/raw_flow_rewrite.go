package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"slices"
	"strings"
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
	// makes reports whether evaluating e itself makes cells, whatever is in e.
	makes(e ast.Expr) bool
	// fields are the fields of a literal in the order of their declaration. named
	// is false if the keys of the literal are not fields.
	fields(x *ast.CompositeLit) (names []string, named bool)
	// valueAndOK reports whether e gives a second value that says whether there is a
	// first: an element of a map, a receive or a type assertion.
	valueAndOK(e ast.Expr) bool
	inMemory(id *ast.Ident) bool // whether id is a variable that others may change
	declares(id *ast.Ident) bool // whether := declares id there
	stays(st ast.Stmt) bool      // an annotation that is filed by its position
	prefix() string              // starts new names; no source has such a name
	// The next four record what is known of a new node.
	same(new, old ast.Node)   // everything that is known of old
	typed(new, like ast.Expr) // its type is that of like
	condition(new ast.Expr)   // it is a Boolean
	// holds reports whether the place to can hold the value of from as it is. It is
	// asked for new names only.
	holds(to, from ast.Expr) bool
	result(name *ast.Ident, of ast.Expr, i int) // it holds value i of a call or of e in v, ok := e
	// targets says that the statement x, a call, assigns its results to names.
	targets(x *ast.CallExpr, names []*ast.Ident)
}

// flowRewriter rewrites one function.
type flowRewriter struct {
	t       flowTree
	returns []string // the names of the results
	n       int
	// Of defer statements, see raw_flow_defer.go: how many loops are around the
	// present place, and what has been deferred so far.
	loops    int
	deferred []flowLater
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
	w := &flowRewriter{t: t, returns: results}
	return w.afterwards(w.block(body)), nil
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

// repeated is the body of a loop.
func (w *flowRewriter) repeated(b *ast.BlockStmt) *ast.BlockStmt {
	w.loops++
	defer func() { w.loops-- }()
	return w.block(b)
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
		return []ast.Stmt{w.ranges(x, label)}
	case *ast.DeferStmt:
		return w.later(x)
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

// steps reports whether evaluating e takes steps of its own: a call that runs or
// an allocation. Both change the state, which an expression cannot hand on.
func (w *flowRewriter) steps(e ast.Expr) bool {
	found := false
	w.walk(e, func(n ast.Node) bool {
		if x, ok := n.(ast.Expr); ok && !found {
			call, isCall := x.(*ast.CallExpr)
			found = isCall && w.runs(call) || w.t.makes(x)
		}
		return !found
	})
	return found
}

// hoist takes the calls and the allocations out of e: they run first, from left to
// right and what they need before them, and e uses their results.
func (w *flowRewriter) hoist(e ast.Expr) (pre []ast.Stmt, out ast.Expr) {
	if !w.steps(e) {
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
		if x.Op == token.AND {
			lit, ok := feUnparen(x.X).(*ast.CompositeLit)
			if !ok {
				break
			}
			pre, in := w.literal(lit)
			whole := &ast.UnaryExpr{OpPos: x.OpPos, Op: x.Op, X: in}
			w.t.same(whole, x)
			return w.lift(pre, whole)
		}
		if x.Op == token.ARROW {
			break
		}
		pre, in := w.hoist(x.X)
		return pre, &ast.UnaryExpr{OpPos: x.OpPos, Op: x.Op, X: in}
	case *ast.BinaryExpr:
		if (x.Op == token.LAND || x.Op == token.LOR) && w.steps(x.Y) {
			w.refuse(x.Y.Pos(), "a call or an allocation that only runs if the left operand of && or || asks for it")
		}
		first, a := w.hoist(x.X)
		second, b := w.hoist(x.Y)
		return append(first, second...), &ast.BinaryExpr{X: a, OpPos: x.OpPos, Op: x.Op, Y: b}
	case *ast.CallExpr:
		pre, call := w.arguments(x)
		results, runs, _ := w.t.call(x)
		if !runs && w.t.makes(x) {
			return w.lift(pre, call)
		}
		if !runs {
			return pre, call
		}
		if results != 1 {
			w.refuse(x.Pos(), "a call without exactly one result in an expression")
		}
		to := w.name(x.Pos())
		w.t.result(to, x, 0)
		return append(pre, flowAssign(to, token.DEFINE, call)), to
	case *ast.CompositeLit:
		pre, lit := w.literal(x)
		if w.t.makes(x) {
			return w.lift(pre, lit)
		}
		return pre, lit
	}
	w.refuse(e.Pos(), fmt.Sprintf("a call or an allocation inside a %T", e))
	return nil, e
}

// lift gives e, which makes cells, to a new name.
func (w *flowRewriter) lift(pre []ast.Stmt, e ast.Expr) ([]ast.Stmt, ast.Expr) {
	st, id := w.hold(e)
	return append(pre, st), id
}

// literal is a copy of x whose values take no steps. Gobra evaluates the values of
// fields in the order in which the fields are declared (Desugar.scala:3324), Go in
// that of the source. If both orders matter and differ, x is refused.
func (w *flowRewriter) literal(x *ast.CompositeLit) (pre []ast.Stmt, out *ast.CompositeLit) {
	out = &ast.CompositeLit{Type: x.Type, Lbrace: x.Lbrace, Rbrace: x.Rbrace}
	names, named := w.t.fields(x)
	last := -1
	for _, e := range x.Elts {
		kv, keyed := e.(*ast.KeyValueExpr)
		if !keyed {
			first, value := w.hoist(e)
			pre, out.Elts = append(pre, first...), append(out.Elts, value)
			continue
		}
		one := &ast.KeyValueExpr{Key: kv.Key, Colon: kv.Colon}
		if named {
			if id, ok := kv.Key.(*ast.Ident); ok && w.steps(kv.Value) {
				at := slices.Index(names, id.Name)
				if last >= 0 && at <= last { // at is -1 if the order is not known
					w.refuse(kv.Pos(), "calls or allocations in an order that is not that of the fields, where Gobra and Go differ")
				}
				last = max(at, 0)
			}
		} else {
			var first []ast.Stmt
			first, one.Key = w.hoist(kv.Key)
			pre = append(pre, first...)
		}
		var first []ast.Stmt
		first, one.Value = w.hoist(kv.Value)
		pre, out.Elts = append(pre, first...), append(out.Elts, one)
		w.t.same(one, kv)
	}
	w.t.same(out, x)
	return pre, out
}

func (w *flowRewriter) hoistAll(in []ast.Expr) (pre []ast.Stmt, out []ast.Expr) {
	for _, e := range in {
		p, x := w.hoist(e)
		pre, out = append(pre, p...), append(out, x)
	}
	return pre, out
}

// arguments is a copy of x whose arguments take no steps.
func (w *flowRewriter) arguments(x *ast.CallExpr) ([]ast.Stmt, *ast.CallExpr) {
	if x.Ellipsis.IsValid() {
		w.refuse(x.Ellipsis, "a call with a variable number of arguments")
	}
	if w.steps(x.Fun) {
		w.refuse(x.Fun.Pos(), "a call or an allocation in what is called")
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

// place refuses a lifted value of another form than the place that it goes to. The
// assignment that was written would have been checked with its call or allocation.
func (w *flowRewriter) place(to, value ast.Expr) {
	if id, ok := value.(*ast.Ident); ok && strings.HasPrefix(id.Name, w.t.prefix()) && !w.t.holds(to, id) {
		w.refuse(to.Pos(), "a result or an allocation of another form than the place that it is assigned to")
	}
}

// unlessBlank evaluates a value and stores it, unless in the blank name.
func (w *flowRewriter) unlessBlank(id *ast.Ident, value ast.Expr, store func(*ast.Ident, ast.Expr) ast.Stmt) ast.Stmt {
	if id.Name == "_" {
		st, _ := w.hold(value)
		return st
	}
	w.place(id, value)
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
			if len(v.Values) == 1 && w.t.valueAndOK(feUnparen(v.Values[0])) {
				out = append(out, w.valueAndOK(x.Pos(), v.Names, feUnparen(v.Values[0]), nil, store)...)
				continue
			}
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

// valueAndOK is v, ok := e for one of the three forms that flowTree.valueAndOK
// names. Gobra computes both values and then assigns them from left to right
// (Desugar.scala:2078-2130). The statement stays as it is for the lane that has the
// form, if keep can make it and both places are plain variables. Otherwise both values
// get new names first.
func (w *flowRewriter) valueAndOK(at token.Pos, to []*ast.Ident, e ast.Expr, keep func(ast.Expr) ast.Stmt, store func(*ast.Ident, ast.Expr) ast.Stmt) []ast.Stmt {
	if len(to) != 2 {
		w.refuse(at, "a value and whether there is one, for another number of variables")
	}
	out, e := w.operands(e)
	if keep != nil && !slices.ContainsFunc(to, w.t.inMemory) {
		return append(out, keep(e))
	}
	var from []ast.Expr
	for i := range to {
		id := w.name(e.Pos())
		w.t.result(id, e, i)
		from = append(from, id)
	}
	out = append(out, &ast.AssignStmt{Lhs: from, TokPos: at, Tok: token.DEFINE, Rhs: []ast.Expr{e}})
	for i, id := range to {
		out = append(out, w.unlessBlank(id, from[i], store))
	}
	return out
}

// operands takes the calls and allocations out of the operands of e, which is one of
// the forms of valueAndOK, from left to right.
func (w *flowRewriter) operands(e ast.Expr) (pre []ast.Stmt, out ast.Expr) {
	switch x := e.(type) {
	case *ast.IndexExpr:
		first, base := w.hoist(x.X)
		second, key := w.hoist(x.Index)
		// Go orders the calls, but not a read of memory in one operand and a call in
		// the other. Gobra reads after all calls.
		if len(second) != 0 && !w.steady(base) || len(first) != 0 && !w.steady(key) {
			w.refuse(e.Pos(), "a map or a key that is read from memory, beside a call or an allocation: Go does not say which comes first")
		}
		pre, out = append(first, second...), &ast.IndexExpr{X: base, Lbrack: x.Lbrack, Index: key, Rbrack: x.Rbrack}
	case *ast.UnaryExpr:
		first, from := w.hoist(x.X)
		pre, out = first, &ast.UnaryExpr{OpPos: x.OpPos, Op: x.Op, X: from}
	case *ast.TypeAssertExpr:
		first, value := w.hoist(x.X)
		pre, out = first, &ast.TypeAssertExpr{X: value, Lparen: x.Lparen, Type: x.Type, Rparen: x.Rparen}
	default:
		w.refuse(e.Pos(), fmt.Sprintf("a %T with two values", e))
	}
	if len(pre) == 0 {
		return nil, e
	}
	w.t.same(out, e)
	return pre, out
}

// steady reports whether e has the same value before and after any call: it is made of
// literals, operators and variables that are not in memory.
func (w *flowRewriter) steady(e ast.Expr) bool {
	steady := true
	w.walk(e, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.Ident:
			steady = steady && !w.t.inMemory(x)
		case *ast.BasicLit, *ast.ParenExpr, *ast.BinaryExpr:
		case *ast.UnaryExpr:
			steady = steady && x.Op != token.ARROW && x.Op != token.AND
		default:
			steady = false
		}
		return steady
	})
	return steady
}

func (w *flowRewriter) assignment(x *ast.AssignStmt) (out []ast.Stmt) {
	for _, e := range x.Lhs {
		if w.steps(e) {
			w.refuse(e.Pos(), "a call or an allocation in what is assigned to")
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
			w.place(e, value)
			return append(pre, flowAssign(e, x.Tok, value))
		}
		if !ok {
			w.refuse(e.Pos(), "several assignments, one to something that is not a variable")
		}
		to[i] = id
	}
	switch {
	case len(x.Rhs) == 1 && len(to) > 1 && w.t.valueAndOK(feUnparen(x.Rhs[0])):
		return w.valueAndOK(x.Pos(), to, feUnparen(x.Rhs[0]), func(e ast.Expr) ast.Stmt {
			one := &ast.AssignStmt{Lhs: x.Lhs, TokPos: x.TokPos, Tok: x.Tok, Rhs: []ast.Expr{e}}
			w.t.same(one, x)
			return one
		}, w.assign)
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
			w.place(id, from[i])
			out = append(out, flowAssign(id, token.ASSIGN, from[i]))
		}
	}
	return out
}

// back keeps a return, without steps in its values. Gobra assigns the results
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
		if w.steps(x.Cond) {
			// Gobra runs these calls before the initializer assigns.
			w.refuse(x.Cond.Pos(), "a call or an allocation in a condition after an initializer, where Gobra and Go differ")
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
		if x.Tag != nil && w.steps(x.Tag) {
			// Gobra runs these calls before the initializer assigns.
			w.refuse(x.Tag.Pos(), "a call or an allocation in the value of a switch after an initializer, where Gobra and Go differ")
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
	bodies := map[*ast.CaseClause]*ast.BlockStmt{} // made in source order, for defer
	for _, st := range x.Body.List {
		c := st.(*ast.CaseClause)
		bodies[c] = &ast.BlockStmt{Lbrace: c.Colon, List: w.list(c.Body), Rbrace: c.End()}
		if c.List == nil {
			if chain != nil {
				w.refuse(c.Pos(), "a second default")
			}
			chain = bodies[c]
		}
	}
	for _, st := range slices.Backward(x.Body.List) {
		c := st.(*ast.CaseClause)
		if c.List == nil {
			continue
		}
		var cond ast.Expr
		for _, e := range slices.Backward(c.List) {
			if w.steps(e) {
				w.refuse(e.Pos(), "a call or an allocation in a case, where Gobra and Go differ")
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
		chain = &ast.IfStmt{If: c.Case, Cond: cond, Body: bodies[c], Else: chain}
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
	if x.Cond != nil && w.steps(x.Cond) {
		w.refuse(x.Cond.Pos(), "a call or an allocation in the condition of a loop")
	}
	out := &ast.ForStmt{For: x.For, Cond: x.Cond} // its clauses are filed by its position
	w.t.same(out, x)
	var before []ast.Stmt
	if x.Init != nil {
		if before = w.statement(x.Init, nil); len(before) == 1 {
			out.Init, before = before[0], nil
		}
	}
	out.Body = w.repeated(x.Body)
	if x.Post != nil {
		out.Post = flowOne(x.Post.Pos(), w.statement(x.Post, nil))
	}
	st := ast.Stmt(out)
	if label != nil {
		st = &ast.LabeledStmt{Label: label.Label, Colon: label.Colon, Stmt: out}
	}
	return flowOne(x.For, append(before, st))
}
