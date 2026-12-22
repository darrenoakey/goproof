package nativegobra

import (
	"fmt"
	"math/big"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
	"github.com/darrenoakey/goproof/solver"
)

const maxLinearDepth = 256

type affine struct {
	coeff map[int]*big.Int
	n     *big.Int
}

func number(n *big.Int) affine { return affine{n: n} }

func add(a, b affine) affine {
	out := affine{n: new(big.Int).Add(a.n, b.n), coeff: make(map[int]*big.Int, len(a.coeff)+len(b.coeff))}
	for id, v := range a.coeff {
		out.coeff[id] = v
	}
	for id, v := range b.coeff {
		if other := out.coeff[id]; other == nil {
			out.coeff[id] = v
		} else if sum := new(big.Int).Add(v, other); sum.Sign() == 0 {
			delete(out.coeff, id)
		} else {
			out.coeff[id] = sum
		}
	}
	return out
}

func sub(a, b affine) affine { return add(a, scale(b, big.NewInt(-1))) }

func scale(a affine, k *big.Int) affine {
	out := affine{n: new(big.Int).Mul(a.n, k), coeff: make(map[int]*big.Int, len(a.coeff))}
	if k.Sign() != 0 {
		for id, v := range a.coeff {
			out.coeff[id] = new(big.Int).Mul(v, k)
		}
	}
	return out
}

func (e *linearEncoder) integer(t *front.Expr, depth int) (affine, error) {
	if v, ok := e.linear[t]; ok {
		return v, nil
	}
	if depth >= maxLinearDepth || len(e.linear)+len(e.bools) > 8192 {
		return affine{}, solver.ErrLimit
	}
	if t.Width < 1 || t.Width > 64 {
		return affine{}, fmt.Errorf("invalid integer type")
	}
	if t.Op == "const" {
		return number(wrap(new(big.Int).SetUint64(t.Bits), t)), nil
	}
	if t.Op == "array-select" {
		return e.arraySelect(t, depth+1)
	}
	v, err := e.arithmetic(t.Op, t.Args, depth+1)
	if err != nil {
		return affine{}, err
	}
	if t.Exact && t.Op == "conv" {
		return affine{}, fmt.Errorf("exact logical conversions are not supported")
	}
	if !t.Exact {
		// Encode a_go = a_math - q*2^width with an integer q and a_go
		// in the destination signed or unsigned domain. There is exactly
		// one such residue. This preserves wrapped paths rather than
		// assuming the executable overflow goals we still have to prove.
		if t.Op == "conv" && widening(t.Args[0], t) {
			e.linear[t] = v
			return v, nil
		}
		out, q := e.freshInt(), e.freshInt()
		e.add(e.rangeOf(out, t))
		e.add(e.eq(add(out, scale(q, power(t.Width))), v))
		v = out
	}
	e.linear[t] = v
	return v, nil
}

func widening(a, b *front.Expr) bool {
	return (a.Signed == b.Signed && a.Width <= b.Width) || (!a.Signed && b.Signed && a.Width < b.Width)
}

func (e *linearEncoder) arithmetic(op string, xs []*front.Expr, d int) (affine, error) {
	if len(xs) == 0 {
		return affine{}, fmt.Errorf("unsupported linear operator %q", op)
	}
	a, err := e.integer(xs[0], d)
	if err != nil {
		return affine{}, err
	}
	switch op {
	case "neg":
		return scale(a, big.NewInt(-1)), nil
	case "conv":
		return a, nil
	}
	if len(xs) != 2 {
		return affine{}, fmt.Errorf("unsupported arithmetic arity")
	}
	b, err := e.integer(xs[1], d)
	if err != nil {
		return affine{}, err
	}
	switch op {
	case "add":
		return add(a, b), nil
	case "sub":
		return sub(a, b), nil
	case "mul":
		if len(a.coeff) == 0 {
			return scale(b, a.n), nil
		}
		if len(b.coeff) == 0 {
			return scale(a, b.n), nil
		}
	}
	return affine{}, fmt.Errorf("unsupported nonlinear or integer operator %q", op)
}

func (e *linearEncoder) boolean(t *front.Expr, depth int) (solver.Literal, error) {
	if v, ok := e.bools[t]; ok {
		return v, nil
	}
	if depth >= maxLinearDepth || len(e.linear)+len(e.bools) > 8192 {
		return 0, solver.ErrLimit
	}
	if t.Width != 0 {
		return 0, fmt.Errorf("expected a Boolean expression")
	}
	var v solver.Literal
	var err error
	d := depth + 1
	switch t.Op {
	case "const":
		v = -e.yes
		if t.Bits != 0 {
			v = e.yes
		}
	case "not":
		v, err = e.boolean(t.Args[0], d)
		v = -v
	case "and", "or", "implies":
		v, err = e.logic(t.Op, t.Args, d)
	case "eq", "ne", "le", "lt", "ge", "gt":
		v, err = e.compare(t.Op, t.Args, d)
	case "addfits", "subfits", "mulfits", "negfits", "convfits":
		op := t.Op[:len(t.Op)-4]
		var x affine
		x, err = e.arithmetic(op, t.Args, d)
		if err == nil {
			target := t.Args[0]
			if op == "conv" {
				target = t.Args[1]
			}
			v = e.rangeOf(x, target)
		}
	default:
		err = fmt.Errorf("unsupported Boolean operator %q", t.Op)
	}
	if err == nil {
		e.bools[t] = v
	}
	return v, err
}

func (e *linearEncoder) logic(op string, args []*front.Expr, d int) (solver.Literal, error) {
	a, err := e.boolean(args[0], d)
	if err != nil {
		return 0, err
	}
	if (op == "and" || op == "implies") && a == -e.yes {
		if op == "implies" {
			return e.yes, nil
		}
		return a, nil
	}
	if op == "or" && a == e.yes {
		return a, nil
	}
	b, err := e.boolean(args[1], d)
	if err != nil {
		return 0, err
	}
	switch op {
	case "and":
		return e.and(a, b), nil
	case "or":
		return e.or(a, b), nil
	default:
		return e.or(-a, b), nil
	}
}

func (e *linearEncoder) compare(op string, args []*front.Expr, d int) (solver.Literal, error) {
	if args[0].Width == 0 {
		if op != "eq" && op != "ne" {
			return 0, fmt.Errorf("invalid Boolean comparison")
		}
		a, err := e.boolean(args[0], d)
		if err != nil {
			return 0, err
		}
		b, err := e.boolean(args[1], d)
		if err != nil {
			return 0, err
		}
		v := e.or(e.and(a, b), e.and(-a, -b))
		if op == "ne" {
			v = -v
		}
		return v, nil
	}
	a, err := e.integer(args[0], d)
	if err != nil {
		return 0, err
	}
	b, err := e.integer(args[1], d)
	if err != nil {
		return 0, err
	}
	switch op {
	case "eq":
		return e.eq(a, b), nil
	case "ne":
		return -e.eq(a, b), nil
	case "lt":
		return -e.le(sub(b, a)), nil
	case "le":
		return e.le(sub(a, b)), nil
	case "gt":
		return -e.le(sub(a, b)), nil
	default:
		return e.le(sub(b, a)), nil
	}
}

// Exactly one selector can be active. The zero outside value is total only
// for replay of guarded terms; separate bounds goals prevent use at a bad index.
func (e *linearEncoder) arraySelect(t *front.Expr, d int) (affine, error) {
	if !t.Exact || len(t.Args) < 2 || len(t.Args) > 9 {
		return affine{}, fmt.Errorf("invalid exact array selection")
	}
	index, err := e.integer(t.Args[0], d)
	if err != nil {
		return affine{}, err
	}
	result := e.freshInt()
	any := -e.yes
	for i, element := range t.Args[1:] {
		value, err := e.integer(element, d)
		if err != nil {
			return affine{}, err
		}
		selected := e.eq(index, number(big.NewInt(int64(i))))
		any = e.or(any, selected)
		e.add(-selected, e.eq(result, value))
	}
	e.add(any, e.eq(result, number(big.NewInt(0))))
	e.linear[t] = result
	return result, nil
}
