package nativegobra

import (
	"fmt"
	"math/big"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// replay re-evaluates the typed source terms with exact integers, independent
// of the SAT CNF and its bit-vector circuits. Never emit an unvalidated model.
func replay(f front.Function, g front.Goal, values map[string]uint64) error {
	return replayMode(f, g, values, false)
}

func replayMode(f front.Function, g front.Goal, values map[string]uint64, exact bool) error {
	return replayWithMath(f, g, values, exact, nil)
}

func replayWithMath(f front.Function, g front.Goal, values map[string]uint64, exact bool, mathValues map[string]*big.Int) error {
	for _, in := range modelInputs(f) {
		if in.MathInt && mathValues[in.Name] == nil {
			return fmt.Errorf("missing exact mathematical input %q", in.Name)
		}
		if _, present := values[in.Name]; !present {
			return fmt.Errorf("incomplete solver model")
		}
	}
	r := model{values: values, exact: exact, memo: make(map[*front.Expr]*big.Int), mathValues: mathValues}
	for _, a := range f.Assumptions {
		v, err := r.eval(a)
		if err != nil {
			return err
		}
		if v.Sign() == 0 {
			return fmt.Errorf("solver model violates a requires clause")
		}
	}
	v, err := r.eval(g.Condition)
	if err != nil {
		return err
	}
	if v.Sign() != 0 {
		return fmt.Errorf("solver model does not falsify the selected goal")
	}
	return nil
}

type model struct {
	exact      bool
	values     map[string]uint64
	memo       map[*front.Expr]*big.Int
	mathValues map[string]*big.Int
}

func (m model) eval(e *front.Expr) (*big.Int, error) {
	if v := m.memo[e]; v != nil {
		return v, nil
	}
	v, err := m.value(e)
	if err != nil {
		return nil, err
	}
	m.memo[e] = v
	return v, nil
}

func (m model) value(e *front.Expr) (*big.Int, error) {
	out := new(big.Int)
	if e.Op == "const" || e.Op == "var" {
		bits := e.Bits
		if e.Op == "var" {
			if e.MathInt {
				v := m.mathValues[e.Name]
				if v == nil {
					return nil, fmt.Errorf("missing mathematical input")
				}
				return v, nil
			}
			var ok bool
			bits, ok = m.values[e.Name]
			if !ok {
				return nil, fmt.Errorf("solver did not bind %q", e.Name)
			}
		}
		return wrap(out.SetUint64(bits), e), nil
	}
	if len(e.Args) == 0 {
		return nil, fmt.Errorf("no operands to replay %q", e.Op)
	}
	a, err := m.eval(e.Args[0])
	if err != nil {
		return nil, err
	}
	if e.Op == "array-select" {
		if !m.exact || !e.Exact {
			return nil, fmt.Errorf("array selection requires exact replay")
		}
		n := a.Int64()
		if !a.IsInt64() || n < 0 || n >= int64(len(e.Args)-1) {
			return out, nil
		}
		return m.eval(e.Args[n+1])
	}
	var b *big.Int
	if len(e.Args) > 1 {
		b, err = m.eval(e.Args[1])
		if err != nil {
			return nil, err
		}
	}
	truth := func(ok bool) *big.Int {
		if ok {
			out.SetInt64(1)
		}
		return out
	}
	switch e.Op {
	case "not":
		return truth(a.Sign() == 0), nil
	case "and":
		return truth(a.Sign() != 0 && b.Sign() != 0), nil
	case "or":
		return truth(a.Sign() != 0 || b.Sign() != 0), nil
	case "implies":
		return truth(a.Sign() == 0 || b.Sign() != 0), nil
	case "eq", "ne", "lt", "le", "gt", "ge":
		cmp := a.Cmp(b)
		return truth(comparison(e.Op, cmp)), nil
	case "add", "addfits":
		out.Add(a, b)
	case "sub", "subfits":
		out.Sub(a, b)
	case "mul", "mulfits":
		out.Mul(a, b)
	case "div", "divfits", "mod":
		if b.Sign() == 0 {
			// The circuit gives totalized zero; the source-level guard
			// is a separate obligation and never uses that as proof.
			return out, nil
		}
		if e.Op == "mod" {
			out.Rem(a, b)
		} else {
			out.Quo(a, b)
		}
	case "neg", "negfits":
		out.Neg(a)
	case "conv", "convfits":
		out.Set(a)
	default:
		return nil, fmt.Errorf("unsupported model replay operator %q", e.Op)
	}
	if e.Width != 0 {
		if m.exact && e.Exact {
			return out, nil
		}
		return wrap(out, e), nil
	}
	t := e.Args[0]
	if e.Op == "convfits" {
		t = e.Args[1]
	}
	if out.Cmp(wrap(new(big.Int).Set(out), t)) == 0 {
		return out.SetInt64(1), nil
	}
	return out.SetInt64(0), nil
}

func comparison(op string, cmp int) bool {
	switch op {
	case "eq":
		return cmp == 0
	case "ne":
		return cmp != 0
	case "lt":
		return cmp < 0
	case "le":
		return cmp <= 0
	case "gt":
		return cmp > 0
	default:
		return cmp >= 0
	}
}

func wrap(v *big.Int, t *front.Expr) *big.Int {
	if t.Width == 0 {
		return v
	}
	mod := new(big.Int).Lsh(big.NewInt(1), uint(t.Width))
	v.Mod(v, mod)
	if t.Signed && v.Bit(t.Width-1) == 1 {
		v.Sub(v, mod)
	}
	return v
}
