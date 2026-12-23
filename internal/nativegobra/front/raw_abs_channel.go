package front

import (
	"go/ast"
	"go/token"
)

// Typing of channels and go statements, after BuiltInMemberTyping.scala, the
// cases of PSendStmt and PGoStmt in StmtTyping.scala, those of PReceive and PMake
// in ExprTyping.scala, and Executability.scala.
//
// Upstream's rules look at the type itself, not at what a named type stands for.
// It rejects a send on a variable of a named channel type, which is legal Go, so
// such a file is refused here and gets no error.

func init() {
	feAddTyping("abstraction", feTyping{
		Types: map[string]func(*feCheck, *feScope, ast.Expr) *feType{
			"type:chan": func(c *feCheck, sc *feScope, e ast.Expr) *feType {
				x := e.(*ast.ChanType)
				return &feType{Kind: "chan", Elem: c.typ(sc, x.Value), Dir: x.Dir}
			},
		},
		Exprs: map[string]func(*feCheck, *feScope, ast.Expr) *feType{
			"un:<-":          absReceive,
			"call:make:chan": absMakeChannel,
			"call:close":     absClose,
		},
		Stmts: map[string]func(*feCheck, *feScope, ast.Stmt){
			"stmt:send": absSend,
			"stmt:go":   absGo,
		},
	})
}

// absChannel reports whether t is a channel that allows dir. known is false if a
// named type hides the channel.
func absChannel(t *feType, dir ast.ChanDir) (allowed, known bool) {
	if t = feSingle(t); t == nil {
		return false, true
	}
	if t.Kind == "named" && feUnder(t).Kind == "chan" {
		return false, false
	}
	return t.Kind == "chan" && t.Dir&dir != 0, true
}

func absReceive(c *feCheck, _ *feScope, e ast.Expr) *feType {
	x := e.(*ast.UnaryExpr)
	allowed, known := absChannel(c.typeOf(x.X), ast.RECV)
	switch {
	case !known:
		c.refuse(x.Pos(), "a receive from a named channel type")
		return feUnknown
	case !allowed:
		c.report(x.X.Pos(), "expected receive-permitting channel but got %s", c.typeOf(x.X))
		return feInvalid
	}
	elem := feSingle(c.typeOf(x.X)).Elem
	return &feType{Kind: "single", Elem: elem, Args: []*feType{elem, feBool}}
}

func absMakeChannel(c *feCheck, _ *feScope, e ast.Expr) *feType {
	x := e.(*ast.CallExpr)
	had := len(c.issues)
	for _, a := range x.Args[1:] {
		if !feAssignable(c.typeOf(a), feInt) {
			c.report(a.Pos(), "%s is not assignable to int", c.typeOf(a))
		} else if n := c.constInt(a); n != nil && n.Sign() < 0 {
			c.report(a.Pos(), "arguments to make must be non-negative")
		}
	}
	if len(x.Args) > 2 {
		c.report(x.Pos(), "too many arguments passed to make")
	}
	if had != len(c.issues) {
		return feInvalid
	}
	return c.typeOf(x.Args[0])
}

// absClose is close(c, dividend, divisor, P), where Gobra wants four arguments.
func absClose(c *feCheck, _ *feScope, e ast.Expr) *feType {
	x := e.(*ast.CallExpr)
	if c.lookup("close") != nil {
		c.refuse(x.Pos(), "a declaration that hides close")
		return feUnknown
	}
	allowed, known := absChannel(c.typeOf(x.Args[0]), ast.SEND)
	if !known {
		c.refuse(x.Pos(), "close of a named channel type")
		return feUnknown
	}
	if ok := allowed && len(x.Args) == 4; ok {
		p := c.typeOf(x.Args[3])
		if c.typeOf(x.Args[1]).Kind == "untypedint" && c.typeOf(x.Args[2]).Kind == "untypedint" && p.Kind == "pred" && len(p.Args) == 0 {
			s := absTypes(c)
			s.closes = append(s.closes, x)
			return feNoResult
		}
	}
	c.report(x.Pos(), "close expects a channel that can be sent to, two integers and a pred()")
	return feInvalid
}

// absCloses is the ghost separation of close: the channel must not be ghost, and
// the call must not be in ghost code.
func absCloses(c *feCheck) {
	s := &feSeparation{c, map[ast.Node]bool{}, map[*ast.IfStmt]bool{}}
	for _, x := range absTypes(c).closes {
		s.error(s.exprGhost(x.Args[0]), x.Pos(), "ghost cannot be assigned to non-ghost")
		s.error(s.within[x], x.Pos(), "found call to non-ghost impure function in ghost code")
	}
}

// absSend types the operands itself: the walk does so for statements of its own
// only. A constant has type int here, whatever the channel carries.
func absSend(c *feCheck, sc *feScope, st ast.Stmt) {
	x := st.(*ast.SendStmt)
	ch, v := c.expr(sc, x.Chan, feInt), c.expr(sc, x.Value, feInt)
	if feWorst(ch, v) != nil {
		return
	}
	allowed, known := absChannel(ch, ast.SEND)
	switch {
	case !known:
		c.refuse(x.Pos(), "a send to a named channel type")
	case !allowed:
		c.report(x.Pos(), "got %s but expected send-permitting channel", ch)
	case !feAssignable(v, feSingle(ch).Elem):
		c.report(x.Pos(), "%s is not assignable to %s", v, feSingle(ch).Elem)
	}
}

// absGo is isExecutable. The parser gives a GoStmt for a call, and a feStmt,
// whose operand has been typed already, for anything else.
func absGo(c *feCheck, sc *feScope, st ast.Stmt) {
	var e ast.Expr
	switch x := st.(type) {
	case *ast.GoStmt:
		if e = x.Call; feWorst(c.expr(sc, e, feInt)) != nil {
			return
		}
	case *feStmt:
		e = feUnparen(x.Args[0])
	}
	switch x := e.(type) {
	case *ast.UnaryExpr:
		if x.Op == token.ARROW {
			c.refuse(st.Pos(), "a receive in a go statement") // typed upstream, which fails later
			return
		}
	case *feForm:
		if x.Op == "reveal" || x.Op == "as" {
			c.refuse(st.Pos(), "%s in a go statement", x.Op)
			return
		}
	case *ast.CallExpr:
		if c.callee(x) != nil {
			return
		}
		if feExprStem(x) == "call" && !c.asType[feUnparen(x.Fun)] && c.predicate(x) == nil && feUnder(c.typeOf(x.Fun)).Kind != "pred" {
			c.refuse(st.Pos(), "this call in a go statement")
			return
		}
	}
	c.report(st.Pos(), "this expression is not executable")
}

// absChannelMember is a built-in member of a channel, or nil if ch has none with
// this name. All are ghost, and the predicates among them are abstract.
func absChannelMember(c *feCheck, ch *feType, id *ast.Ident) *feEntity {
	resource, carries := &feType{Kind: "pred"}, &feType{Kind: "pred", Args: []*feType{ch.Elem}}
	send, receive := ch.Dir&ast.SEND != 0, ch.Dir&ast.RECV != 0
	n := &feEntity{kind: "method", id: id, ghost: true, spec: &feSpec{pos: id.Pos()}}
	var params []*feType
	result := feNoResult
	allowed := true
	predicate := func(args ...*feType) {
		n.kind, n.data = "pred", &absDeclared{abstract: true}
		params, result = args, feAssert
	}
	value := func(t *feType) { n.spec.pure, result = true, t }
	switch id.Name {
	case "IsChannel":
		predicate()
	case "SendChannel":
		predicate()
		allowed = send
	case "RecvChannel", "Closed":
		predicate()
		allowed = receive
	case "ClosureDebt":
		predicate(resource, feUntyped, feUntyped)
	case "Token":
		predicate(resource)
	case "BufferSize":
		value(feInt)
	case "SendGivenPerm":
		value(carries)
		allowed = send
	case "SendGotPerm":
		value(resource)
		allowed = send
	case "RecvGivenPerm":
		value(resource)
		allowed = receive
	case "RecvGotPerm":
		value(carries)
		allowed = receive
	case "Init":
		params = []*feType{carries, resource}
	case "CreateDebt":
		params = []*feType{feUntyped, feUntyped, resource}
	case "Redeem":
		params = []*feType{resource}
	default:
		return nil
	}
	if !allowed {
		return nil
	}
	n.typ = &feType{Kind: "func", Args: params, Elem: result}
	if d, ok := n.data.(*absDeclared); ok {
		d.pred = absChannelInstance(ch, id.Name, len(params))
	}
	// Ghost separation reads parameters and results from a declaration.
	list := func(ts ...*feType) *ast.FieldList {
		l := &ast.FieldList{}
		for _, t := range ts {
			e := &feForm{BadExpr: feSpan(id.Pos(), id.End()), Op: "built-in type"}
			c.types[e], c.asType[e] = t, true
			l.List = append(l.List, &ast.Field{Type: e})
		}
		return l
	}
	n.fn = &ast.FuncDecl{Name: id, Type: &ast.FuncType{Params: list(params...), Results: list()}}
	if n.spec.pure {
		n.fn.Type.Results = list(result)
	}
	return n
}

// absChannelNames are the names that absChannelMember knows.
var absChannelNames = map[string]bool{
	"IsChannel": true, "SendChannel": true, "RecvChannel": true, "Closed": true, "ClosureDebt": true, "Token": true, "BufferSize": true,
	"SendGivenPerm": true, "SendGotPerm": true, "RecvGivenPerm": true, "RecvGotPerm": true, "Init": true, "CreateDebt": true, "Redeem": true,
}
