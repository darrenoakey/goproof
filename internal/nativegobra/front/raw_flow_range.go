package front

import (
	"go/ast"
	"go/token"
	"slices"
)

// A range over a slice or an array, for files of the shared parser. Gobra's
// desugarer makes an ordinary loop of it (Desugar.scala:1118-1410), and so does
// flowRewriter.ranges. docs/parity-lanes/flow/SEMANTICS.md has the shape.

// The rewriting needs three things that no source can say.
const (
	flowHavoc       = "$havoc"       // a statement: its variables get any value
	flowEstablished = "$established" // a statement: asserts an invariant of a loop that does not run
	flowRangeValue  = "$range value" // a condition: a value of the range that needs permission
)

func init() {
	feAddTyping("flow", feTyping{Stmts: map[string]func(*feCheck, *feScope, ast.Stmt){"stmt:range": flowRangeTyping}})
	feAddLowering("flow", feLowering{
		Stmts: map[string]func(*jumpRun, ast.Stmt, jumpState, func(jumpState)){
			"stmt:" + flowHavoc: func(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
				for _, e := range st.(*feStmt).Args {
					id := e.(*ast.Ident)
					out, own := r.lowering.fresh(r, id.Name, id, s) // the name has the type recorded
					if !own && r.err == nil {
						r.stop(r.fail(id.Pos(), "any value of the type of %s", id.Name))
					}
					if s = out; r.err != nil {
						return
					}
				}
				next(s)
			},
			"stmt:" + flowEstablished: func(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
				q := jumpClause{kind: "assert", pos: r.at(st.Pos()), parts: st.(*feStmt).Args}
				if out, ok := r.demand(q, s.stores, s, "loop invariant is not established"); ok {
					out.stores = s.stores // an assertion gives nothing away
					next(out)
				}
			},
		},
		Writes: map[string]func(*feCheck, ast.Stmt) ([]string, bool){
			"stmt:" + flowHavoc: func(_ *feCheck, st ast.Stmt) (names []string, known bool) {
				for _, e := range st.(*feStmt).Args {
					names = append(names, e.(*ast.Ident).Name)
				}
				return names, true
			},
			"stmt:" + flowEstablished: func(*feCheck, ast.Stmt) ([]string, bool) { return nil, true },
		},
		Values: map[string]func(*jumpRun, ast.Expr, jumpState) any{
			"form:" + flowRangeValue: func(r *jumpRun, e ast.Expr, s jumpState) any {
				old := r.site
				defer func() { r.site = old }()
				r.site = "no_permission_to_range_expression"
				return r.bool(e.(*feForm).Args[0], s)
			},
		},
	})
}

// flowRangeAt is where Gobra has the range clause, which includes its variables.
func flowRangeAt(x *ast.RangeStmt) token.Pos {
	if x.Key != nil {
		return x.Key.Pos()
	}
	return x.Range
}

func flowBlank(e ast.Expr) bool {
	id, ok := feUnparen(e).(*ast.Ident)
	return ok && id.Name == "_"
}

// flowRangeTyping types a range: StmtTyping.scala:133-153, MiscTyping.scala:27 and
// 124, IdTyping.scala:132 and 245. Unlike a for loop, one in ghost code is no type
// error if it has no measure.
func flowRangeTyping(c *feCheck, sc *feScope, st ast.Stmt) {
	x := st.(*ast.RangeStmt)
	at, spec, with := flowRangeAt(x), c.f.specs[x], c.f.with[x]
	over := c.expr(sc, x.X, nil)
	index, elem := feUnknown, feUnknown
	switch u := feUnder(over); {
	case over == feInvalid: // the error is in the expression
		index, elem = feInvalid, feInvalid
	case feBad(over):
	case u.Kind == "array" || u.Kind == "slice":
		index, elem = feInt, u.Elem
	case u.Kind == "gomap":
		c.refuse(at, "a range over a map")
	default:
		c.report(at, "range not supported for type %s", over)
		index, elem = feInvalid, feInvalid
	}

	c.open()
	defer c.close()
	var names []*ast.Ident
	declare := func(id *ast.Ident, t *feType) {
		if id.Name == "_" {
			return
		}
		for _, had := range names {
			if had.Name == id.Name {
				c.refuse(id.Pos(), "a range that declares %s twice", id.Name)
				return
			}
		}
		if unknown := c.f.feWalk(x.X, func(n ast.Node) bool {
			if used, ok := n.(*ast.Ident); ok && used.Name == id.Name {
				c.refuse(id.Pos(), "a range over something named like its variable %s", id.Name)
			}
			return true
		}); unknown != nil {
			c.refuse(unknown.Pos(), "a construct that is not known")
		}
		names = append(names, id)
		c.define(sc, id, &feEntity{kind: "var", typ: t, ghost: c.ghost, shared: c.f.shared[id]})
		c.types[id] = t
	}
	var to, from []*feType
	for i, e := range []ast.Expr{x.Key, x.Value} {
		if e == nil {
			continue
		}
		t := []*feType{index, elem}[i]
		from = append(from, t)
		switch id, name := feUnparen(e).(*ast.Ident); {
		case x.Tok == token.DEFINE && name:
			declare(id, t)
			to = append(to, t)
		case x.Tok == token.DEFINE:
			c.refuse(e.Pos(), "a declaration of something that is not a name")
		case flowBlank(e):
			c.types[feUnparen(e)] = t
			to = append(to, t)
		default:
			to = append(to, c.expr(sc, e, nil))
			if name && (c.uses[id] == nil || !c.uses[id].variable()) {
				c.refuse(e.Pos(), "a range that assigns to something that is not a variable")
			}
		}
	}
	if with != nil {
		// The enumerator of an array or a slice is an int.
		declare(with, index)
	}
	if feWorst(append(slices.Clone(to), from...)...) == nil && !feAssignableAll(from, to) {
		c.report(at, "the index and the value are not assignable to the variables")
	}

	c.specification(sc, spec)
	for _, m := range spec.measures {
		if m.cond != nil {
			c.report(spec.pos, "termination measures of loops cannot be conditional")
		}
	}
	c.loops = append(c.loops, flowLabelOf(c, sc.fn, x))
	c.block(sc, x.Body, true)
	c.loops = c.loops[:len(c.loops)-1]
}

// flowLabelOf is the label of a statement of fn, or "".
func flowLabelOf(c *feCheck, fn *ast.FuncDecl, st ast.Stmt) (label string) {
	if fn == nil || fn.Body == nil {
		return ""
	}
	c.f.feWalk(fn.Body, func(n ast.Node) bool {
		if l, ok := n.(*ast.LabeledStmt); ok && l.Stmt == st {
			label = l.Label.Name
		}
		return label == ""
	})
	return label
}

// ---- rewriting

// ranges is the loop that Gobra makes of a range. With := it is
//
//	{ c := X; n := len(c)
//	  if n == 0 { havoc i, v; i0 := i; assert INV }
//	  else {
//	    i := 0; i0 := 0; v := c[0]
//	    invariant 0 <= i0 && i0 <= n; invariant i0 < n ==> i0 == i
//	    invariant INV
//	    invariant i0 < n ==> v === c[i0]
//	    for ; i0 < n; { i0 = i0 + 1; if i0 < n { i = i0; v = c[i0] } } { BODY } } }
//
// With = the variables keep their values if n is 0, and i0 == i comes after INV.
func (w *flowRewriter) ranges(x *ast.RangeStmt, label *ast.LabeledStmt) ast.Stmt {
	t, ok := w.t.(flowShared)
	if !ok {
		w.refuse(x.Pos(), "a range")
	}
	c, spec := t.c, t.c.f.specs[x]
	u := feUnder(c.typeOf(x.X))
	if feBad(u) || u.Kind != "array" && u.Kind != "slice" || spec == nil {
		w.refuse(x.Pos(), "a range over something that is not a slice or an array")
	}
	whole, at := spec.pos, flowRangeAt(x)
	fresh := x.Tok == token.DEFINE
	key, value := x.Key, x.Value
	if key != nil && flowBlank(key) {
		key = nil
	}
	if value != nil && flowBlank(value) {
		value = nil
	}
	for _, e := range []ast.Expr{key, value} {
		if id, ok := e.(*ast.Ident); ok && fresh && c.f.shared[id] {
			w.refuse(id.Pos(), "a shared variable that a range declares") // its location has to be havocked
		}
	}
	if !fresh {
		w.places(t, key, value)
	}

	// The parts of new expressions. A name is a new node at each place.
	name := func(id *ast.Ident, at token.Pos) ast.Expr {
		out := &ast.Ident{NamePos: at, Name: id.Name}
		t.typed(out, id)
		if n := c.uses[id]; n != nil {
			c.uses[out] = n
		}
		return out
	}
	integer := func(e ast.Expr) ast.Expr { c.types[e] = feInt; return e }
	number := func(at token.Pos, n string) ast.Expr {
		return integer(&ast.BasicLit{ValuePos: at, Kind: token.INT, Value: n})
	}
	is := func(e ast.Expr) ast.Expr { t.condition(e); return e }
	compare := func(at token.Pos, a ast.Expr, op token.Token, b ast.Expr) ast.Expr {
		return is(&ast.BinaryExpr{X: a, OpPos: at, Op: op, Y: b})
	}
	form := func(at token.Pos, op string, args ...ast.Expr) ast.Expr {
		return is(&feForm{BadExpr: feSpan(at, at), Op: op, Args: args})
	}

	pre, over := w.hoist(x.X)
	hold, held := w.hold(over)
	size := w.name(at)
	c.types[size] = feInt
	length := integer(&ast.CallExpr{Fun: &ast.Ident{NamePos: at, Name: "len"}, Lparen: at, Args: []ast.Expr{name(held, at)}, Rparen: at})
	out := append(pre, hold, flowAssign(size, token.DEFINE, length))

	count := c.f.with[x]
	if count == nil || count.Name == "_" {
		count = w.name(at)
		c.types[count] = feInt
	}
	element := func(at token.Pos, index ast.Expr) ast.Expr {
		e := &ast.IndexExpr{X: name(held, at), Lbrack: at, Index: index, Rbrack: at}
		c.types[e] = u.Elem
		return e
	}
	more := func(at token.Pos) ast.Expr {
		return compare(at, name(count, at), token.LSS, name(size, at))
	}
	tok := token.ASSIGN
	if fresh {
		tok = token.DEFINE
	} else if key != nil && !t.holds(key, name(count, at)) || value != nil && !t.holds(value, element(at, name(count, at))) {
		w.refuse(at, "a range whose index or value has another form than the place that it is assigned to")
	}

	// Nothing to range over: the invariants are asserted, and no loop follows.
	var none []ast.Stmt
	var unset []ast.Expr
	if fresh {
		for _, e := range []ast.Expr{key, value} {
			if e != nil {
				unset = append(unset, e)
			}
		}
	}
	if fresh && key != nil {
		none = append(none, flowNew(whole, flowHavoc, unset...), flowAssign(count, token.DEFINE, name(key.(*ast.Ident), whole)))
	} else {
		none = append(none, flowNew(whole, flowHavoc, append(unset, count)...))
	}
	for _, q := range spec.clauses {
		none = append(none, flowNew(q.pos, flowEstablished, q.expr))
	}

	// Something to range over.
	var some []ast.Stmt
	if key != nil {
		some = append(some, flowAssign(key, tok, number(key.Pos(), "0")))
	}
	some = append(some, flowAssign(count, token.DEFINE, number(whole, "0")))
	if value != nil {
		some = append(some, flowAssign(value, tok, element(value.Pos(), number(value.Pos(), "0"))))
	}
	clause := func(at token.Pos, e ast.Expr) feClause { return feClause{kind: "invariant", pos: at, expr: e} }
	bounds := []feClause{clause(whole, is(&ast.BinaryExpr{
		X: compare(whole, number(whole, "0"), token.LEQ, name(count, whole)), OpPos: whole, Op: token.LAND,
		Y: compare(whole, name(count, whole), token.LEQ, name(size, whole)),
	}))}
	var after []feClause
	if key != nil {
		same := clause(whole, form(whole, "==>", more(whole), compare(whole, name(count, whole), token.EQL, key)))
		if fresh {
			bounds = append(bounds, same)
		} else {
			after = append(after, same)
		}
	}
	if value != nil {
		equal := form(at, "===", value, element(at, name(count, at)))
		after = append(after, clause(at, form(at, flowRangeValue, form(at, "==>", more(at), equal))))
	}
	inner := *spec
	inner.clauses = slices.Concat(bounds, spec.clauses, after)

	next := []ast.Stmt{flowAssign(count, token.ASSIGN, integer(&ast.BinaryExpr{X: name(count, whole), OpPos: whole, Op: token.ADD, Y: number(whole, "1")}))}
	var set []ast.Stmt
	if key != nil {
		set = append(set, flowAssign(key, token.ASSIGN, name(count, key.Pos())))
	}
	if value != nil {
		set = append(set, flowAssign(value, token.ASSIGN, element(value.Pos(), name(count, value.Pos()))))
	}
	if len(set) != 0 {
		next = append(next, &ast.IfStmt{If: whole, Cond: more(whole), Body: flowBlock(whole, set)})
	}
	loop := &ast.ForStmt{For: x.For, Cond: more(whole), Post: flowOne(whole, next), Body: w.repeated(x.Body)}
	c.f.specs[loop] = &inner
	st := ast.Stmt(loop)
	if label != nil {
		st = &ast.LabeledStmt{Label: label.Label, Colon: label.Colon, Stmt: loop}
	}
	some = append(some, st)
	empty := compare(whole, name(size, whole), token.EQL, number(whole, "0"))
	return flowBlock(x.For, append(out, &ast.IfStmt{If: whole, Cond: empty, Body: flowBlock(whole, none), Else: flowBlock(whole, some)}))
}

// places refuses variables of a range with = for which the order of assignment
// matters: Go finds out where both go before it assigns, Gobra assigns the index
// first. The value may go to a variable, or to a place found without memory and
// without the variable of the index.
func (w *flowRewriter) places(t flowShared, key, value ast.Expr) {
	for _, e := range []ast.Expr{key, value} {
		if e != nil && w.steps(e) {
			w.refuse(e.Pos(), "a call in a variable of a range")
		}
	}
	if key == nil || value == nil {
		return
	}
	first, _ := feUnparen(key).(*ast.Ident)
	second, name := feUnparen(value).(*ast.Ident)
	if name {
		if first != nil && first.Name == second.Name {
			w.refuse(value.Pos(), "a range that assigns one variable twice")
		}
		return
	}
	plain := func(e ast.Expr) bool {
		switch x := feUnparen(e).(type) {
		case *ast.BasicLit:
			return true
		case *ast.Ident:
			n := t.c.uses[x]
			return n != nil && !n.shared && (first == nil || first.Name != x.Name)
		}
		return false
	}
	ok := false
	switch x := feUnparen(value).(type) {
	case *ast.IndexExpr:
		ok = plain(x.X) && plain(x.Index)
	case *ast.StarExpr:
		ok = plain(x.X)
	case *ast.SelectorExpr:
		ok = plain(x.X)
	}
	if !ok {
		w.refuse(value.Pos(), "a place for the value of a range that may depend on its index")
	}
}

func flowNew(at token.Pos, op string, args ...ast.Expr) ast.Stmt {
	return &feStmt{BadStmt: ast.BadStmt{From: at, To: at}, Op: op, Args: args}
}

func flowBlock(at token.Pos, list []ast.Stmt) *ast.BlockStmt {
	return &ast.BlockStmt{Lbrace: at, List: list, Rbrace: at}
}
