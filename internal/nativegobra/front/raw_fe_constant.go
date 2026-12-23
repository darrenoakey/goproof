package front

import (
	"go/ast"
	"go/token"
	"math/big"
	"strconv"
	"strings"
)

// Constants, after ConstantEvaluation.scala, IdTyping.scala and
// MemberTyping.scala.

func feNum(n int) *big.Int { return big.NewInt(int64(n)) }

// constantValue is the expression of a constant, which may be the one of a line
// above it.
func (c *feCheck) constantValue(n *feEntity) (value, typ ast.Expr, copied bool) {
	s := n.con
	if of := c.f.implicit[s]; of != nil {
		s, copied = of, true
	}
	if len(s.Values) != 0 {
		value = s.Values[0]
	}
	return value, s.Type, copied
}

// constant types a constant when it is first used, and reports whether it is
// well-defined.
func (c *feCheck) constant(n *feEntity) bool {
	if n.kind == "multiple" {
		return false
	}
	if n.state != 0 {
		return !feBad(n.typ)
	}
	n.state, n.typ = 2, feInvalid
	value, typ, copied := c.constantValue(n)
	if value == nil {
		c.report(n.id.Pos(), "missing init expression for %s", n.id.Name)
		return false
	}
	if c.cycle(value, map[*feEntity]bool{n: true}) {
		c.report(value.Pos(), "got cyclic structure")
		c.f.feWalk(value, func(x ast.Node) bool { // it cannot be read
			if e, ok := x.(ast.Expr); ok && c.types[e] == nil {
				c.types[e] = feInvalid
			}
			return true
		})
		return false
	}
	env, ghost, pre, in, iota := c.env, c.ghost, c.pre, c.inConst, c.iota
	c.env, c.ghost, c.pre, c.inConst, c.iota = nil, false, false, true, n.iota
	defer func() { c.env, c.ghost, c.pre, c.inConst, c.iota = env, ghost, pre, in, iota }()
	had := len(c.issues)
	want := feUntyped
	if typ != nil {
		if want = c.typ(&feScope{}, typ); feBad(want) {
			return false
		}
	}
	t := feSingle(c.expr(&feScope{}, value, want))
	if copied && had != len(c.issues) {
		c.refuse(n.id.Pos(), "an error in a repeated constant expression")
	}
	n.broken = t == nil
	switch {
	case typ != nil:
		n.typ = want
	case t == nil:
		return false
	default:
		n.typ = t
	}
	return true
}

// cycle reports whether an expression reaches a constant twice.
func (c *feCheck) cycle(e ast.Expr, seen map[*feEntity]bool) bool {
	found := false
	c.f.feWalk(e, func(x ast.Node) bool {
		if s, ok := x.(*ast.SelectorExpr); ok && len(c.qualifier(s.X)) != 0 {
			return false // of another package, which cannot refer back to this one
		}
		id, ok := x.(*ast.Ident)
		if !ok || found {
			return !found
		}
		n := c.pkg[id.Name]
		if n == nil || n.kind != "const" {
			return true
		}
		if seen[n] {
			found = true
			return false
		}
		if value, _, _ := c.constantValue(n); value != nil {
			seen[n] = true
			found = c.cycle(value, seen)
			delete(seen, n)
		}
		return !found
	})
	return found
}

// constantLine is the rule of one well-defined line of a const block.
func (c *feCheck) constantLine(s *ast.ValueSpec, value ast.Expr, n *feEntity, iota int) {
	t := c.typeOf(value)
	// Upstream asks whether the type of the constant is assignable to that of the
	// value, not the other way round.
	if !feAssignable(n.typ, t) && !feAssignable(feUnder(n.typ), t) {
		c.report(s.Pos(), "%s cannot be assigned to %s", t, n.id.Name)
		return
	}
	old := c.iota
	c.iota = iota
	defer func() { c.iota = old }()
	ok := false
	switch u := feUnder(feSingle(t)); {
	case u.Kind == "bool":
		_, ok = c.constBool(value)
	case u.Kind == "string":
		_, ok = c.constString(value)
	case feIsInt(u):
		ok = c.constInt(value) != nil
	case u.Kind == "perm":
		e := feUnparen(value)
		for {
			call, is := e.(*ast.CallExpr)
			if !is || !c.asType[feUnparen(call.Fun)] {
				break
			}
			e = feUnparen(call.Args[0])
		}
		x, is := e.(*ast.BinaryExpr)
		if !is || x.Op != token.QUO {
			c.refuse(value.Pos(), "this constant permission")
			return
		}
		a, b := c.constInt(x.X), c.constInt(x.Y)
		ok = a != nil && b != nil && b.Sign() != 0
	}
	at := value.Pos()
	if c.f.implicit[s] != nil {
		at = s.Pos()
		if !ok {
			c.refuse(at, "an error in a repeated constant expression")
		}
	}
	if !ok {
		c.report(at, "expected a constant expression")
	}
}

// feConstInt is the value of a constant integer expression, or nil.
func feConstInt(c *feCheck, _ *feScope, e ast.Expr) *big.Int { return c.constInt(e) }

// named calls f with the expression of the constant that e names.
func (c *feCheck) constantNamed(e ast.Expr, f func(value ast.Expr)) {
	id, ok := e.(*ast.Ident)
	if !ok || c.uses[id] == nil || c.uses[id].kind != "const" || !c.constant(c.uses[id]) {
		return
	}
	n := c.uses[id]
	value, _, _ := c.constantValue(n)
	old := c.iota
	c.iota = n.iota
	f(value)
	c.iota = old
}

// constInCode is the value that Gobra knows of e in code, or nil. It computes a constant
// expression as such only where a constant is declared (Desugar.scala:559-568). Elsewhere
// the operators are encoded one by one, and those on bits are functions of which nothing
// is known (IntEncoding.scala:108-198).
func (c *feCheck) constInCode(e ast.Expr) *big.Int {
	bits := false
	c.f.feWalk(e, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.BinaryExpr:
			switch x.Op {
			case token.AND, token.OR, token.XOR, token.AND_NOT, token.SHL, token.SHR:
				bits = true
			}
		case *ast.UnaryExpr:
			bits = bits || x.Op == token.XOR
		}
		return !bits
	})
	if bits {
		return nil
	}
	return c.constInt(e)
}

func (c *feCheck) constInt(e ast.Expr) (out *big.Int) {
	switch x := c.plain(e).(type) {
	case *ast.BasicLit:
		return feLiteralInt(x)
	case *ast.Ident:
		if x.Name == "iota" && c.uses[x] == nil {
			return feNum(c.iota)
		}
		if n := c.uses[x]; n != nil && n.kind == "const" {
			if v, ok := c.values[n]; ok {
				return v
			}
			c.constantNamed(x, func(v ast.Expr) { out = c.constInt(v) })
			c.values[n] = out
		}
		return out
	case *ast.CallExpr:
		// integer(5) is no constant in Gobra.
		if to := feUnder(c.typeOf(x.Fun)); c.asType[feUnparen(x.Fun)] && len(x.Args) == 1 && feIsInt(to) && to.Kind != "untypedint" {
			return c.constInt(x.Args[0])
		}
	case *ast.UnaryExpr:
		v := c.constInt(x.X)
		if v == nil {
			return nil
		}
		switch x.Op {
		case token.ADD:
			return v
		case token.SUB:
			return new(big.Int).Neg(v)
		case token.XOR:
			t := feSingle(c.typeOf(x.X))
			if t == nil || !feIsInt(t) {
				return nil // of a named type, as upstream has it
			}
			out := new(big.Int).Not(v)
			if bits := feIntBits[t.Kind]; bits > 0 {
				out.Mod(out, new(big.Int).Lsh(feNum(1), uint(bits)))
			}
			return out
		}
	case *ast.BinaryExpr:
		a, b := c.constInt(x.X), c.constInt(x.Y)
		if a == nil || b == nil {
			return nil
		}
		out := new(big.Int)
		switch x.Op {
		case token.ADD:
			return out.Add(a, b)
		case token.SUB:
			return out.Sub(a, b)
		case token.MUL:
			if a.BitLen()+b.BitLen() > 1<<16 {
				break
			}
			return out.Mul(a, b)
		case token.QUO, token.REM:
			if b.Sign() == 0 {
				c.refuse(x.Pos(), "a constant division by zero")
				return nil
			}
			if x.Op == token.QUO {
				return out.Quo(a, b)
			}
			return out.Rem(a, b)
		case token.AND:
			return out.And(a, b)
		case token.OR:
			return out.Or(a, b)
		case token.XOR:
			return out.Xor(a, b)
		case token.AND_NOT:
			return out.AndNot(a, b)
		case token.SHL, token.SHR:
			if l := feSingle(c.typeOf(x.X)); x.Op == token.SHR && l != nil {
				// Gobra has no constant for a named type, and its shift of an unsigned
				// one takes the count modulo 64. Go differs in both.
				if l.Kind == "named" || feIntBits[l.Kind] > 0 && (b.Cmp(feNum(63)) > 0 || a.BitLen() > 63) {
					c.refuse(x.Pos(), "this constant shift, where Gobra and Go differ")
					return nil
				}
			}
			if b.Sign() < 0 || b.BitLen() > 12 || a.BitLen() > 1<<16 || x.Op == token.SHR && a.Sign() < 0 && feIntBits[c.kindOf(c.typeOf(x.X))] > 0 {
				break
			}
			if x.Op == token.SHL {
				return out.Lsh(a, uint(b.Int64()))
			}
			return out.Rsh(a, uint(b.Int64()))
		default:
			return nil
		}
		c.refuse(x.Pos(), "a constant of this size")
	}
	return nil
}

// feLiteralInt is the value of an integer or rune literal, or nil.
func feLiteralInt(x *ast.BasicLit) *big.Int {
	switch x.Kind {
	case token.INT:
		if v, ok := new(big.Int).SetString(x.Value, 0); ok {
			return v
		}
	case token.CHAR:
		if r, _, rest, err := strconv.UnquoteChar(strings.TrimSuffix(x.Value[1:], "'"), '\''); err == nil && rest == "" {
			return feNum(int(r))
		}
	}
	return nil
}

func (c *feCheck) constBool(e ast.Expr) (value, ok bool) {
	switch x := c.plain(e).(type) {
	case *ast.Ident:
		if c.uses[x] == nil && (x.Name == "true" || x.Name == "false") {
			return x.Name == "true", true
		}
		c.constantNamed(x, func(v ast.Expr) { value, ok = c.constBool(v) })
		return value, ok
	case *ast.UnaryExpr:
		if x.Op == token.NOT {
			value, ok = c.constBool(x.X)
			return !value, ok
		}
	case *ast.BinaryExpr:
		t := c.typeOf(x.X)
		if t.Kind == "bool" {
			a, ok1 := c.constBool(x.X)
			b, ok2 := c.constBool(x.Y)
			if !ok1 || !ok2 {
				return false, false
			}
			switch x.Op {
			case token.EQL:
				return a == b, true
			case token.NEQ:
				return a != b, true
			case token.LAND:
				return a && b, true
			case token.LOR:
				return a || b, true
			}
		}
		if feIsInt(t) {
			a, b := c.constInt(x.X), c.constInt(x.Y)
			if a == nil || b == nil {
				return false, false
			}
			switch d := a.Cmp(b); x.Op {
			case token.EQL:
				return d == 0, true
			case token.NEQ:
				return d != 0, true
			case token.LSS:
				return d < 0, true
			case token.LEQ:
				return d <= 0, true
			case token.GTR:
				return d > 0, true
			case token.GEQ:
				return d >= 0, true
			}
		}
	}
	return false, false
}

// constString knows literals and sums of them, but no names: neither does Gobra.
func (c *feCheck) constString(e ast.Expr) (string, bool) {
	switch x := c.plain(e).(type) {
	case *ast.BasicLit:
		if x.Kind == token.STRING {
			s, err := strconv.Unquote(x.Value)
			return s, err == nil
		}
	case *ast.BinaryExpr:
		if x.Op == token.ADD {
			a, ok1 := c.constString(x.X)
			b, ok2 := c.constString(x.Y)
			return a + b, ok1 && ok2
		}
	}
	return "", false
}
