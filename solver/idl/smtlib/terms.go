package smtlib

import (
	"fmt"
	"math/big"

	"github.com/darrenoakey/goproof/solver/idl"
)

type sort string

const (
	sortBool sort = "Bool"
	sortInt  sort = "Int"
)

type affine struct {
	terms    map[string]int
	constant *big.Int
}

// linear normalizes only syntactically linear + and - over named Ints and
// numerals. The final difference-logic form is checked separately.
func (s *state) linear(t expression, result *affine, sign int) error {
	if t.list == nil {
		if s.types[t.atom] == sortInt {
			result.terms[t.atom] += sign
			return nil
		}
		n, ok := numeral(t.atom)
		if !ok {
			return fmt.Errorf("expected an integer term, got %q", t.atom)
		}
		if sign < 0 {
			n.Neg(n)
		}
		result.constant.Add(result.constant, n)
		return nil
	}
	if len(t.list) < 2 || (t.list[0].atom != "+" && t.list[0].atom != "-") {
		return fmt.Errorf("unsupported QF_IDL integer term")
	}
	op, operands := t.list[0].atom, t.list[1:]
	for i, part := range operands {
		direction := sign
		if op == "-" && (i > 0 || len(operands) == 1) {
			direction = -sign
		}
		if err := s.linear(part, result, direction); err != nil {
			return err
		}
	}
	return nil
}

func numeral(text string) (*big.Int, bool) {
	if text == "" || (len(text) > 1 && text[0] == '0') {
		return nil, false
	}
	for _, c := range text {
		if c < '0' || c > '9' {
			return nil, false
		}
	}
	return new(big.Int).SetString(text, 10)
}

func (s *state) difference(a, b expression, strict bool) (idl.Literal, error) {
	d := affine{terms: make(map[string]int), constant: new(big.Int)}
	if err := s.linear(a, &d, 1); err != nil {
		return idl.Literal{}, err
	}
	if err := s.linear(b, &d, -1); err != nil {
		return idl.Literal{}, err
	}
	var x, y string
	for name, c := range d.terms {
		switch {
		case c == 0:
		case c == 1 && x == "":
			x = name
		case c == -1 && y == "":
			y = name
		default:
			return idl.Literal{}, fmt.Errorf("integer atom is not an integer difference constraint")
		}
	}
	bound := new(big.Int).Neg(d.constant)
	if strict {
		bound.Sub(bound, big.NewInt(1))
	}
	return idl.Le(x, y, bound), nil
}

func (s *state) logical(t expression) (idl.Literal, error) {
	if t.list == nil {
		switch {
		case t.atom == "true":
			return idl.Le("", "", big.NewInt(0)), nil
		case t.atom == "false":
			return idl.Le("", "", big.NewInt(-1)), nil
		case s.types[t.atom] == sortBool:
			return idl.Bool(t.atom), nil
		default:
			return idl.Literal{}, fmt.Errorf("expected a Boolean term, got %q", t.atom)
		}
	}
	if len(t.list) == 0 || t.list[0].atom == "" {
		return idl.Literal{}, fmt.Errorf("missing SMT term operator")
	}
	op, args := t.list[0].atom, t.list[1:]
	switch op {
	case "not":
		if len(args) == 1 {
			a, err := s.logical(args[0])
			return a.Not(), err
		}
	case "and", "or", "=>":
		return s.connective(op, args)
	case "<", "<=", ">", ">=", "=", "distinct":
		if len(args) == 2 {
			return s.relation(op, args[0], args[1])
		}
	default:
		return idl.Literal{}, fmt.Errorf("unsupported QF_IDL Boolean operator %q", op)
	}
	return idl.Literal{}, fmt.Errorf("unsupported arity for %q", op)
}

func (s *state) connective(op string, args []expression) (idl.Literal, error) {
	if len(args) < 2 {
		return idl.Literal{}, fmt.Errorf("unsupported arity for %q", op)
	}
	a, err := s.logical(args[0])
	if err != nil {
		return idl.Literal{}, err
	}
	if len(args) == 2 {
		b, err := s.logical(args[1])
		if err != nil {
			return idl.Literal{}, err
		}
		return s.combine(op, a, b)
	}
	if op == "=>" {
		return idl.Literal{}, fmt.Errorf("only binary implication is supported")
	}
	for _, term := range args[1:] {
		b, err := s.logical(term)
		if err != nil {
			return idl.Literal{}, err
		}
		a, err = s.combine(op, a, b)
		if err != nil {
			return idl.Literal{}, err
		}
	}
	return a, nil
}

func (s *state) combine(op string, a, b idl.Literal) (idl.Literal, error) {
	if op == "or" || op == "=>" {
		if op == "or" {
			a = a.Not()
		}
		v, err := s.combine("and", a, b.Not())
		return v.Not(), err
	}
	v, err := s.fresh()
	if err != nil {
		return idl.Literal{}, err
	}
	for _, clause := range [][]idl.Literal{{v.Not(), a}, {v.Not(), b}, {v, a.Not(), b.Not()}} {
		if err := s.session.Assert(clause...); err != nil {
			return idl.Literal{}, err
		}
	}
	return v, nil
}

// Equality and distinct in this first slice are only over Int operands.
func (s *state) relation(op string, a, b expression) (idl.Literal, error) {
	switch op {
	case "<", "<=":
		return s.difference(a, b, op == "<")
	case ">", ">=":
		return s.difference(b, a, op == ">")
	default:
		u, err := s.difference(a, b, false)
		if err != nil {
			return idl.Literal{}, err
		}
		v, err := s.difference(b, a, false)
		if err != nil {
			return idl.Literal{}, err
		}
		both, err := s.combine("and", u, v)
		if op == "distinct" {
			both = both.Not()
		}
		return both, err
	}
}
