// Package bv decides a bounded fragment of quantifier-free bit-vector logic by
// compiling circuits to CNF and using the GoProof SAT module.
package bv

import (
	"context"
	"fmt"

	"github.com/darrenoakey/goproof/solver"
)

// Expr is an immutable typed term for the duration of a solver call. Width 0
// and Signed false denote Boolean. Otherwise Width is 1 through 64 and Signed
// selects two's-complement signed interpretation for comparisons and range
// checks. Const holds the low Width bits (0 or 1 for Boolean). Variables with
// the same Name must be references to the same *Expr.
//
// The accepted opcodes are const, var, not, and, or, implies, eq, ne, lt, le,
// gt, ge, add, sub, mul, div, mod, neg, conv and corresponding addfits, subfits,
// mulfits, divfits, negfits, convfits. Arithmetic wraps; fits predicates check exact
// representability. div/mod use truncation toward zero and define zero divisor
// results as zero; divfits is false on a zero divisor. A language frontend
// must specify its own zero-divisor proof obligations. conv takes one operand; convfits takes an operand and a
// zero constant denoting the desired result type. Other operators must have
// same-shaped operands, Booleans for logic and vectors for ordered
// comparisons/arithmetic. Equality accepts either shape. The Go frontend
// supplies input domains and execution guards; this package knows no Go rules.
type Expr struct {
	Op     string
	Width  int
	Signed bool
	Bits   uint64
	Name   string
	Args   []*Expr
}

// Result carries unsigned raw bit patterns of all declared variables if SAT.
// Interpret signed results according to their declared Width.
type Result struct {
	Status solver.Status
	Values map[string]uint64
}

// Find looks for a satisfying assignment of all constraints. A resource
// limit, invalid circuit or solver failure returns Unknown with an error.
// Declaring variables explicitly keeps even unused inputs in SAT models.
func Find(ctx context.Context, vars, constraints []*Expr) (Result, error) {
	c := newCircuit(ctx)
	for _, v := range vars {
		if v == nil || v.Op != "var" {
			return Result{}, fmt.Errorf("invalid variable declaration")
		}
		if err := c.register(v); err != nil {
			return Result{}, err
		}
	}
	for _, e := range constraints {
		if e == nil || !e.boolean() {
			return Result{}, fmt.Errorf("constraint is not Boolean")
		}
		y, err := c.encode(e, 0)
		if err != nil {
			return Result{}, err
		}
		c.clause(y[0])
	}
	if c.err != nil {
		return Result{}, c.err
	}
	ans, err := solver.Solve(ctx, c.cnf)
	if err != nil || ans.Status != solver.SAT {
		return Result{Status: ans.Status}, err
	}
	result := Result{Status: ans.Status, Values: make(map[string]uint64, len(vars))}
	for _, v := range vars {
		var value uint64
		for i, x := range c.memo[v] {
			if b, ok := ans.Model.Value(x); ok && b {
				value |= uint64(1) << i
			}
		}
		result.Values[v.Name] = value
	}
	return result, nil
}

func (e *Expr) boolean() bool { return e.Width == 0 && !e.Signed }
func (e *Expr) vector() bool  { return e.Width > 0 && e.Width <= 64 }
func (e *Expr) shape(f *Expr) bool {
	return e.Width == f.Width && e.Signed == f.Signed
}

func (e *Expr) check() error {
	invalid := func() error { return fmt.Errorf("invalid bit-vector expression: %q", e.Op) }
	if (!e.boolean() && !e.vector()) || len(e.Args) > 2 {
		return invalid()
	}
	for _, a := range e.Args {
		if a == nil {
			return invalid()
		}
	}
	if e.Op != "const" && e.Bits != 0 || e.Op != "var" && e.Name != "" {
		return invalid()
	}
	n := len(e.Args)
	switch e.Op {
	case "const":
		if n == 0 && (e.vector() && (e.Width == 64 || e.Bits>>e.Width == 0) || e.boolean() && e.Bits < 2) {
			return nil
		}
	case "var":
		if n == 0 && e.Name != "" {
			return nil
		}
	case "not":
		if e.boolean() && n == 1 && e.Args[0].boolean() {
			return nil
		}
	case "and", "or", "implies":
		if e.boolean() && n == 2 && e.Args[0].boolean() && e.Args[1].boolean() {
			return nil
		}
	case "eq", "ne":
		if e.boolean() && n == 2 && e.Args[0].shape(e.Args[1]) {
			return nil
		}
	case "lt", "le", "gt", "ge", "addfits", "subfits", "mulfits", "divfits":
		if e.boolean() && n == 2 && e.Args[0].vector() && e.Args[0].shape(e.Args[1]) {
			return nil
		}
	case "add", "sub", "mul", "div", "mod":
		if e.vector() && n == 2 && e.shape(e.Args[0]) && e.shape(e.Args[1]) {
			return nil
		}
	case "neg":
		if e.vector() && n == 1 && e.shape(e.Args[0]) {
			return nil
		}
	case "negfits":
		if e.boolean() && n == 1 && e.Args[0].vector() {
			return nil
		}
	case "conv":
		if e.vector() && n == 1 && e.Args[0].vector() {
			return nil
		}
	case "convfits":
		if e.boolean() && n == 2 && e.Args[0].vector() && e.Args[1].vector() && e.Args[1].Op == "const" && e.Args[1].Bits == 0 {
			return nil
		}
	}
	return invalid()
}
