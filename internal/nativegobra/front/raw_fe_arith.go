package front

import (
	"go/ast"
	"go/token"
	"math/big"
	"strconv"
)

// Literals, arithmetic, Boolean operators and assignment, after
// ExprTyping.scala:222-229, 476-583, 951-1190, StmtTyping.scala:67-83 and
// Assignability.scala:142-176 of v26.09. An error is where upstream has it: at the
// start of the node.
//
// Shifts, bit operations and sums of floats are typed here, but have no meaning in
// the lowering unless they are constant integers. A float literal is a type error
// in Gobra whatever surrounds it. Where Gobra's rule rejects a float or a string of
// a named type that Go allows, the file is refused.

func init() {
	rules := map[string]func(c *feCheck, sc *feScope, e ast.Expr) *feType{
		"literal": feLiteral, "un:!": feNot, "un:-": feSign, "un:+": feSign, "un:^": feComplement,
		"bin:&&": feLogical, "bin:||": feLogical, "bin:<<": feShift, "bin:>>": feShift,
	}
	for _, op := range []string{"+", "-", "*", "/", "%", "&", "|", "^", "&^"} {
		rules["bin:"+op] = feArithmetic
	}
	feAddTyping("frontend", feTyping{Exprs: rules})
}

// feWithin reports whether a value is in the range of an integer type.
func feWithin(v *big.Int, t *feType) bool {
	bits := feIntBits[feUnder(t).Kind]
	switch {
	case bits > 0:
		return v.Sign() >= 0 && v.BitLen() <= bits
	case bits < 0:
		if v.Sign() < 0 {
			v = new(big.Int).Not(v) // -128 has as many bits as 127
		}
		return v.BitLen() <= -bits-1
	}
	return true
}

// bounded is intExprWithinTypeBounds for a type other than the untyped one.
func (c *feCheck) bounded(e ast.Expr, t *feType) bool {
	if v := c.constInt(e); v != nil && feIsInt(feUnder(t)) && !feWithin(v, t) {
		c.report(e.Pos(), "constant expression overflows %s", t)
		return false
	}
	return true
}

// untyped is the type of an integer expression without a type of its own: the one
// that its place asks for.
func (c *feCheck) untyped(e ast.Expr) *feType {
	want := c.context(e)
	if want == nil {
		return feUntyped
	}
	if want == feUnknown {
		return feUnknown
	}
	switch u := feUnder(want); {
	case want.Kind == "interface":
		want = feInt
	case want != feInvalid && u.Kind == "interface":
		// Go allows it; Gobra has the default type only for an interface that has no
		// name.
		c.refuse(e.Pos(), "an integer constant as the interface %s", want)
		return feUnknown
	case want != feInvalid && feIsFloat(u):
		c.refuse(e.Pos(), "an integer constant as a float")
		return feUnknown
	case want == feInvalid || !feIsInt(u):
		// Upstream says so also if the type of the place has an error.
		c.report(e.Pos(), "this integer is not assignable to type %s", want)
		return feInvalid
	}
	if !c.bounded(e, want) {
		return feInvalid
	}
	return feSingle(want)
}

func feLiteral(c *feCheck, _ *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.BasicLit)
	switch x.Kind {
	case token.STRING:
		if _, err := strconv.Unquote(x.Value); err == nil {
			return feString
		}
	case token.FLOAT:
		c.report(x.Pos(), "floating point literals are not yet supported")
		return feInvalid
	case token.INT, token.CHAR:
		if feLiteralInt(x) != nil {
			return c.untyped(e)
		}
	}
	c.refuse(x.Pos(), "literal %s", x.Value)
	return feUnknown
}

func feNot(c *feCheck, _ *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.UnaryExpr)
	if t := c.typeOf(x.X); !feAssignable(t, feBool) {
		c.report(x.X.Pos(), "%s is not assignable to bool", t)
		return feInvalid
	}
	return feBool
}

// feLogical is && and ||. An operand may be an assertion. Upstream gives || the
// type bool even then; the lowering refuses such a value.
func feLogical(c *feCheck, _ *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.BinaryExpr)
	l, r := c.typeOf(x.X), c.typeOf(x.Y)
	if !feAssignable(l, r) && !feAssignable(r, l) {
		c.report(e.Pos(), "neither operand is assignable to the type of the other operand")
		return feInvalid
	}
	ok := true
	for _, o := range []ast.Expr{x.X, x.Y} {
		if t := c.typeOf(o); !feAssignable(t, feAssert) {
			c.report(o.Pos(), "%s is not assignable to assertion", t)
			ok = false
		}
	}
	switch {
	case !ok:
		return feInvalid
	case x.Op == token.LAND && !(feAssignable(l, feBool) && feAssignable(r, feBool)):
		return feAssert
	}
	return feBool
}

// feSign is -x or +x, which Gobra's parser reads as 0-x and 0+x.
func feSign(c *feCheck, _ *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.UnaryExpr)
	return c.arithmetic(e, x.Op, nil, x.X)
}

func feArithmetic(c *feCheck, _ *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.BinaryExpr)
	return c.arithmetic(e, x.Op, x.X, x.Y)
}

// arithmetic types e, which is left op right. left is nil for the constant 0.
func (c *feCheck) arithmetic(e ast.Expr, op token.Token, left, right ast.Expr) *feType {
	l, r := feUntyped, c.typeOf(right)
	at := e.Pos()
	if left != nil {
		l, at = c.typeOf(left), left.Pos()
	}
	ls, rs := feSingle(l), feSingle(r)
	if ls == nil || rs == nil {
		c.report(e.Pos(), "%s and %s are not one value each", l, r)
		return feInvalid
	}
	bits := op == token.AND || op == token.OR || op == token.XOR || op == token.AND_NOT
	switch lu, ru := feUnder(ls), feUnder(rs); {
	case op == token.ADD && ls.Kind == "string" && rs.Kind == "string":
		return feString
	case op == token.ADD && lu.Kind == "string" && ru.Kind == "string":
		// Go adds strings of a named type; Gobra's rule has no case for them.
		c.refuse(e.Pos(), "a sum of strings of a named type")
		return feUnknown
	case bits || op == token.REM: // not for floats, which get an error below
	case feIsFloat(ls) || feIsFloat(rs):
		m := feMergeType(l, r)
		if m == nil {
			c.report(e.Pos(), "%s is not mergeable with %s", l, r)
			return feInvalid
		}
		return m
	case feIsFloat(lu) || feIsFloat(ru):
		c.refuse(e.Pos(), "arithmetic on floats of a named type")
		return feUnknown
	}
	ok := true
	want := c.context(e)
	if !bits && (ls.Kind == "perm" || rs.Kind == "perm" || want != nil && want.Kind == "perm") {
		if !feAssignable(l, fePerm) {
			c.report(at, "%s is not assignable to perm", l)
			ok = false
		}
		if !feAssignable(r, fePerm) {
			c.report(right.Pos(), "%s is not assignable to perm", r)
			ok = false
		}
		m := feMergeType(l, r)
		switch {
		case !ok:
			return feInvalid
		case m == nil:
			c.refuse(e.Pos(), "a permission of %s and %s", l, r)
			return feUnknown
		case m.Kind == "untypedint":
			return fePerm
		}
		return m
	}
	if !feAssignable(l, feUntyped) {
		c.report(at, "%s is not assignable to integer", l)
		ok = false
	}
	if !feAssignable(r, feUntyped) {
		c.report(right.Pos(), "%s is not assignable to integer", r)
		ok = false
	}
	m := feMergeType(l, r)
	if m == nil {
		c.report(e.Pos(), "%s is not mergeable with %s", l, r)
		return feInvalid
	}
	if bits && (c.unbounded(left, l) || c.unbounded(right, r)) {
		c.report(e.Pos(), "bitwise operations are not defined for the integer type")
		ok = false
	}
	if !ok {
		return feInvalid
	}
	if m.Kind == "untypedint" {
		return c.untyped(e)
	}
	ok = (left == nil || c.bounded(left, m)) && ok
	ok = c.bounded(right, m) && ok
	if ok = c.bounded(e, m) && ok; !ok {
		return feInvalid
	}
	return m
}

// unbounded reports whether an operand is of Gobra's type integer and not merely
// a constant without a type.
func (c *feCheck) unbounded(e ast.Expr, t *feType) bool {
	t = feSingle(t)
	return e != nil && t != nil && t.Kind == "untypedint" && c.constInt(e) == nil
}

func feComplement(c *feCheck, _ *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.UnaryExpr)
	t := c.typeOf(x.X)
	switch {
	case !feAssignable(t, feUntyped):
		c.report(x.X.Pos(), "%s is not assignable to integer", t)
		return feInvalid
	case c.unbounded(x.X, t):
		c.report(e.Pos(), "bitwise operations are not defined for the integer type")
		return feInvalid
	case feSingle(t).Kind == "untypedint":
		return c.shifted(e)
	}
	return feSingle(t)
}

// shifted is the type of a shift or complement of an untyped constant. Unlike for
// a sum, upstream does not ask whether the value fits. The place has to be of an
// integer type for the lowering and the bounds to mean anything.
func (c *feCheck) shifted(e ast.Expr) *feType {
	want := c.context(e)
	switch {
	case want == nil:
		return feUntyped
	case feBad(want) || !feIsInt(feUnder(want)):
		c.refuse(e.Pos(), "a shift or complement in the place of a value that is no integer")
		return feUnknown
	}
	return feSingle(want)
}

func feShift(c *feCheck, _ *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.BinaryExpr)
	l, r := c.typeOf(x.X), c.typeOf(x.Y)
	ok := true
	for _, o := range []ast.Expr{x.X, x.Y} {
		if t := c.typeOf(o); !feAssignable(t, feUntyped) {
			c.report(o.Pos(), "%s is not assignable to integer", t)
			ok = false
		}
	}
	if c.unbounded(x.X, l) {
		c.report(e.Pos(), "shift operations are not defined for the integer type")
		ok = false
	}
	if !ok {
		return feInvalid
	}
	if v := c.constInt(x.Y); v != nil {
		most := int64(512)
		if bits := feIntBits[feUnder(feSingle(l)).Kind]; bits != 0 {
			most = int64(max(bits, -bits))
		}
		switch {
		case v.Sign() < 0 && x.Op == token.SHL:
			c.report(x.Y.Pos(), "constant %s overflows uint", v)
			return feInvalid
		case v.Sign() < 0:
			c.report(e.Pos(), "constant %s of type %s overflows uint", v, r)
			return feInvalid
		case x.Op == token.SHL && v.Cmp(big.NewInt(most)) > 0:
			c.report(x.Y.Pos(), "shift count %s too large for type %s", v, l)
			return feInvalid
		}
	}
	if feSingle(l).Kind == "untypedint" {
		return c.shifted(e)
	}
	return feSingle(l)
}

// ---- assignment

// assigned is the rule of = and of the operators, for which value is nil in x++
// and x--. All children are well-defined.
func (c *feCheck) assigned(at token.Pos, tok token.Token, left []ast.Expr, value ast.Expr, to, from []*feType) {
	if tok == token.ASSIGN {
		for _, l := range left {
			c.assignee(l, l.Pos())
		}
		if !feAssignableAll(from, to) {
			c.report(at, "the values are not assignable to the variables")
		}
		return
	}
	t := feSingle(to[0])
	c.assignee(left[0], at)
	u := feUnder(t)
	switch {
	case feIsFloat(u):
		c.refuse(at, "arithmetic on floats")
		return
	case t == nil || !feIsInt(u) && !(tok == token.ADD_ASSIGN && u.Kind == "string"):
		c.report(at, "got %s, but expected a type compatible with %s", to[0], tok)
	}
	if value == nil {
		if t != nil && u.Kind == "string" {
			c.report(at, "1 is not assignable to %s", to[0])
		}
		return
	}
	want := to[0]
	if tok == token.SHL_ASSIGN || tok == token.SHR_ASSIGN {
		want = feUntyped
	}
	if !feAssignable(from[0], want) {
		c.report(at, "%s is not assignable to %s", from[0], want)
	}
}

// assignee reports an expression that cannot be assigned to. Where Go allows the
// assignment and Gobra's rule does not, the file is refused.
func (c *feCheck) assignee(e ast.Expr, at token.Pos) {
	gobra, golang := c.assignableTo(e)
	switch {
	case gobra:
	case golang:
		c.refuse(at, "an assignment to a part of the result of a call")
	default:
		c.report(at, "this expression is not assignable")
	}
}

// assignableTo is Gobra's property assignable, and Go's.
func (c *feCheck) assignableTo(e ast.Expr) (gobra, golang bool) {
	x, ok := feUnparen(e).(*ast.IndexExpr)
	if !ok {
		return c.addressable(e)
	}
	b := feUnder(feSingle(c.typeOf(x.X)))
	switch b.Kind {
	case "seq", "dict": // Gobra's rule allows it
		return true, false
	case "array":
		return c.assignableTo(x.X)
	case "slice", "ghostslice", "variadic", "gomap", "pointer", "gpointer":
		if feIsPointer(b) && feUnder(b.Elem).Kind != "array" {
			return false, false
		}
		gobra, _ = c.assignableTo(x.X)
		return gobra, true
	}
	return false, false
}

// addressable is goAddressable, and whether Go says so too.
func (c *feCheck) addressable(e ast.Expr) (gobra, golang bool) {
	switch x := feUnparen(e).(type) {
	case *ast.Ident:
		ok := x.Name == "_" || c.uses[x] != nil && c.uses[x].variable()
		return ok, ok
	case *ast.StarExpr:
		return true, true
	case *ast.IndexExpr:
		switch b := feUnder(feSingle(c.typeOf(x.X))); b.Kind {
		case "slice", "ghostslice":
			return true, true
		case "array":
			return c.addressable(x.X)
		case "pointer":
			return false, true
		}
	case *ast.SelectorExpr:
		if n := c.uses[x.Sel]; n == nil || n.kind != "field" {
			return false, false
		}
		gobra, golang = c.addressable(x.X)
		return gobra, golang || feIsPointer(feUnder(feSingle(c.typeOf(x.X))))
	}
	return false, false
}

// assignKeys are the lowering keys of an assignment to something other than a
// variable: assign:index:slice, assign:sel:pointer, assign:un:*:pointer and so on,
// by the kind of what is indexed, selected from or followed, and then without
// that kind. The handler gets the whole statement, also for x[i] += 1 and x[i]++.
func (l feLowered) assignKeys(st ast.Stmt) []string {
	var to ast.Expr
	switch x := st.(type) {
	case *ast.AssignStmt:
		if x.Tok == token.DEFINE || len(x.Lhs) != 1 {
			return nil
		}
		to = x.Lhs[0]
	case *ast.IncDecStmt:
		to = x.X
	default:
		return nil
	}
	to = feUnparen(to)
	if _, name := to.(*ast.Ident); name && l.c.memory(to) == "" {
		return nil
	}
	var out []string
	for _, k := range l.keys(to) {
		out = append(out, "assign:"+k)
	}
	return out
}

// assignedVariable is the variable that an assignment to e changes. name is "" if e
// is behind a pointer or in a slice or map, where the stores answer for it.
func (c *feCheck) assignedVariable(e ast.Expr) (name string, known bool) {
	if c.memory(e) != "" {
		return "", true // the reference stays
	}
	var base ast.Expr
	switch x := feUnparen(e).(type) {
	case *ast.Ident:
		return x.Name, true
	case *ast.StarExpr:
		return "", true
	case *ast.SelectorExpr:
		base = x.X
	case *ast.IndexExpr:
		base = x.X
	default:
		return "", false
	}
	switch c.kindOf(c.typeOf(base)) {
	case "pointer", "gpointer", "slice", "ghostslice", "variadic", "gomap":
		return "", true
	case "struct", "array", "seq", "dict":
		return c.assignedVariable(base)
	}
	return "", false
}
