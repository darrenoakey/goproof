package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"math/big"
	"strings"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Products, quotients and remainders of integers without bounds, also of two
// unknowns. What is linear stays so, for the linear procedure decides it alone;
// anything else is a name for a term of solver/logic, whose procedure multiplies and
// divides exactly (docs/parity-lanes/solver/API.md, Products and division).

func init() {
	values := map[string]func(*jumpRun, ast.Expr, jumpState) any{}
	for _, op := range []token.Token{token.MUL, token.QUO, token.REM} {
		for _, kind := range []string{"int", "untypedint"} { // of the first operand
			values["bin:"+op.String()+":"+kind] = thArithmetic
		}
	}
	feAddLowering("arithmetic", feLowering{Values: values})
}

// thNoProducts is the key in feCheck.data that --disableNL sets. Products of unknowns
// are then those of an uninterpreted function.
const thNoProducts = "--disableNL"

func thArithmetic(r *jumpRun, e ast.Expr, s jumpState) any {
	x, l := feUnparen(e).(*ast.BinaryExpr), r.lowering.(feLowered)
	kind := feScalar(l.c.typeOf(x))
	if want := l.c.context(x); kind == "int" && want != nil && feScalar(want) != "int" {
		kind = "" // 1/2 as a permission is no integer division
	}
	if kind != "int" {
		return l.stop(r, x, fmt.Sprintf("a value of type %s", l.c.typeOf(x)), kind)
	}
	if v := feConstOf(r, x); v != nil { // not of an expression with a bit operation, S6
		return sliceInt{c: new(big.Int).Set(v)}
	}
	a, b := r.int(x.X, s), r.int(x.Y, s)
	if r.err != nil {
		return sliceNum(0)
	}
	small := func(v sliceInt) (int64, bool) {
		n, known := v.known()
		return n, known && n > -1_000_000_000 && n < 1_000_000_000
	}
	m, first := small(a)
	n, second := small(b)
	switch {
	case x.Op == token.MUL && second:
		return sliceNum(0).plus(a, n)
	case x.Op == token.MUL && first:
		return sliceNum(0).plus(b, m)
	case x.Op == token.MUL:
		return r.termInt(thProduct(l.c, r.logic(), thPolynomial(r, a), thPolynomial(r, b)))
	case second && n != 0:
		q := r.divide(a, n)
		if x.Op == token.QUO {
			return q
		}
		return a.plus(q, -n)
	}
	if l.c.data[thNoProducts] != nil {
		return l.stop(r, x, "division by an unknown with --disableNL", kind)
	}
	// goIntDiv and goIntMod require that the divisor is not zero, at each use.
	r.check(s, sliceRel("ne", b, sliceNum(0)), gobraReason+"precondition_error", r.at(x.Pos()))
	p, q := thPolynomial(r, a), thPolynomial(r, b)
	if x.Op == token.QUO {
		return r.termInt(r.logic().TruncDiv(p, q))
	}
	return r.termInt(r.logic().TruncMod(p, q))
}

// thPolynomial is v as a term, with every name that termInt gave replaced by the term
// that it stands for. So a product of products is one polynomial, and polynomials that
// are equal as such are one term.
func thPolynomial(r *jumpRun, v sliceInt) *logic.Term {
	t := r.intTerm(v)
	for {
		by := map[*logic.Term]*logic.Term{}
		for _, c := range thConstants(t) {
			m, named := r.meaning[c.Name()]
			if !named || strings.HasPrefix(c.Name(), "!") {
				continue
			}
			if says := r.boolTerm(m); says.Op() == logic.OpEq {
				if d := thSolve(r.logic(), says, c); d != nil { // of names made before it
					by[c] = d
				}
			}
		}
		if len(by) == 0 {
			return t
		}
		t = r.logic().Abstract(t, by)
	}
}

// thProduct multiplies out. With --disableNL, only sums and known factors are still
// multiplied: what is left is a function of its factors, of which nothing is known.
func thProduct(c *feCheck, b *logic.Builder, p, q *logic.Term) *logic.Term {
	t := b.Mul(p, q)
	if c.data[thNoProducts] == nil {
		return t
	}
	opaque := func(t *logic.Term) *logic.Term {
		if t.Op() != logic.OpMul {
			return t
		}
		in := make([]*logic.Sort, len(t.Args()))
		for i, a := range t.Args() {
			in[i] = a.Sort()
		}
		return b.Apply(b.Func(fmt.Sprintf("product of %d", len(in)), in, t.Sort()), t.Args()...)
	}
	if t.Op() != logic.OpLin {
		return opaque(t)
	}
	sum := []*logic.Term{b.BigInt(t.Number().Num())}
	for i, a := range t.Args() {
		sum = append(sum, b.Scale(t.Coefs()[i], opaque(a)))
	}
	return b.Add(sum...)
}
