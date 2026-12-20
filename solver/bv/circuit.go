package bv

import (
	"context"
	"fmt"

	"github.com/darrenoakey/goproof/solver"
)

type lit = solver.Literal

type gate struct {
	a, b lit
	xor  bool
}

type circuit struct {
	ctx    context.Context
	cnf    solver.CNF
	yes    lit
	err    error
	memo   map[*Expr][]lit
	visits map[*Expr]bool
	vars   map[string]*Expr
	gates  map[gate]lit
}

func newCircuit(ctx context.Context) *circuit {
	c := &circuit{
		ctx: ctx, memo: make(map[*Expr][]lit), visits: make(map[*Expr]bool),
		vars: make(map[string]*Expr), gates: make(map[gate]lit),
	}
	c.yes = c.fresh()
	c.clause(c.yes)
	return c
}

func (c *circuit) fresh() lit {
	if c.err == nil {
		c.err = c.ctx.Err()
	}
	if c.err != nil {
		return c.yes
	}
	if c.cnf.Variables >= 50_000 {
		c.err = fmt.Errorf("bit-vector circuit: %w", solver.ErrLimit)
		return c.yes
	}
	c.cnf.Variables++
	return lit(c.cnf.Variables)
}

func (c *circuit) clause(values ...lit) {
	if c.err == nil {
		c.cnf.Clauses = append(c.cnf.Clauses, values)
	}
}

func (c *circuit) and(a, b lit) lit {
	switch {
	case a == -c.yes || b == -c.yes || a == -b:
		return -c.yes
	case a == c.yes || a == b:
		return b
	case b == c.yes:
		return a
	}
	if a > b {
		a, b = b, a
	}
	key := gate{a: a, b: b}
	if x := c.gates[key]; x != 0 {
		return x
	}
	x := c.fresh()
	c.clause(-x, a)
	c.clause(-x, b)
	c.clause(x, -a, -b)
	c.gates[key] = x
	return x
}

func (c *circuit) or(a, b lit) lit { return -c.and(-a, -b) }

func (c *circuit) xor(a, b lit) lit {
	// Normalize signs so that XNOR and XOR share one encoding.
	neg := lit(1)
	if a < 0 {
		a, neg = -a, -neg
	}
	if b < 0 {
		b, neg = -b, -neg
	}
	if a > b {
		a, b = b, a
	}
	if a == b {
		return -neg * c.yes
	}
	if a == c.yes {
		return -neg * b
	}
	key := gate{a: a, b: b, xor: true}
	if x := c.gates[key]; x != 0 {
		return neg * x
	}
	x := c.fresh()
	c.clause(-x, a, b)
	c.clause(-x, -a, -b)
	c.clause(x, -a, b)
	c.clause(x, a, -b)
	c.gates[key] = x
	return neg * x
}

func (c *circuit) constant(n int, bits uint64) []lit {
	value := make([]lit, max(1, n))
	for i := range value {
		value[i] = -c.yes
		if bits>>i&1 != 0 {
			value[i] = c.yes
		}
	}
	return value
}

func (c *circuit) register(v *Expr) error {
	if err := v.check(); err != nil {
		return err
	}
	if old := c.vars[v.Name]; old != nil {
		return fmt.Errorf("duplicate variable %q", v.Name)
	}
	value := make([]lit, max(1, v.Width))
	for i := range value {
		value[i] = c.fresh()
	}
	c.vars[v.Name], c.memo[v] = v, value
	return c.err
}

func (c *circuit) encode(e *Expr, depth int) ([]lit, error) {
	if value, ok := c.memo[e]; ok {
		return value, nil
	}
	if c.visits[e] {
		return nil, fmt.Errorf("cyclic bit-vector expression")
	}
	if err := c.ctx.Err(); err != nil {
		return nil, err
	}
	if len(c.memo)+len(c.visits) >= 8_192 || depth >= 256 {
		return nil, fmt.Errorf("bit-vector expression: %w", solver.ErrLimit)
	}
	if err := e.check(); err != nil {
		return nil, err
	}
	c.visits[e] = true
	defer delete(c.visits, e)
	var a, b []lit
	var err error
	if len(e.Args) > 0 {
		a, err = c.encode(e.Args[0], depth+1)
		if err != nil {
			return nil, err
		}
	}
	if len(e.Args) > 1 {
		b, err = c.encode(e.Args[1], depth+1)
		if err != nil {
			return nil, err
		}
	}
	y, err := c.operation(e, a, b)
	if err != nil {
		return nil, err
	}
	c.memo[e] = y
	return y, c.err
}

func (c *circuit) operation(e *Expr, a, b []lit) ([]lit, error) {
	if e.Op == "const" {
		return c.constant(e.Width, e.Bits), nil
	}
	if e.Op == "var" {
		return nil, fmt.Errorf("undeclared variable reference %q", e.Name)
	}
	arg := e.Args[0]
	var y lit
	switch e.Op {
	case "not":
		y = -a[0]
	case "and":
		y = c.and(a[0], b[0])
	case "or":
		y = c.or(a[0], b[0])
	case "implies":
		y = c.or(-a[0], b[0])
	case "eq", "ne":
		y = c.equal(a, b)
		if e.Op == "ne" {
			y = -y
		}
	case "lt":
		y = c.less(a, b, arg.Signed)
	case "le":
		y = -c.less(b, a, arg.Signed)
	case "gt":
		y = c.less(b, a, arg.Signed)
	case "ge":
		y = -c.less(a, b, arg.Signed)
	case "conv":
		return c.extend(a, e.Width, arg.Signed), nil
	case "convfits":
		t := e.Args[1]
		y = c.fits(a, arg.Signed, t.Width, t.Signed)
	case "div", "mod":
		q, r := c.divmod(a, b, arg.Signed)
		if e.Op == "div" {
			return q, nil
		}
		return r, nil
	case "divfits":
		y = c.divfits(a, b, arg.Signed)
	case "add", "sub", "neg", "mul", "addfits", "subfits", "negfits", "mulfits":
		return c.arithmetic(e, a, b), nil
	default:
		return nil, fmt.Errorf("unknown circuit op %q", e.Op)
	}
	return []lit{y}, nil
}
