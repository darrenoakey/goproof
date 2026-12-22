package front

// Heap amounts, the "what" of a permission: docs/parity-lanes/heap/RESOURCES.md
// section 1. An amount is an exact rational plus an unknown positive part,
// the `_` of acc(x, _). Both are terms of the solver's RatSort, so an amount
// may mention a ghost perm parameter (p, p/2, 1/2 + q) and be decided by a
// query rather than now. Nothing here is compiled yet: the hold in
// docs/parity-lanes/CONTRACT.md forbids it.

import (
	"go/token"
	"math/big"

	"github.com/darrenoakey/goproof/solver/logic"
)

// HeapAmount is immutable. The zero HeapAmount is not an amount; a method
// on one panics with heapNoAmount, which is how a bug in this lane shows
// up, never as a proof.
type HeapAmount struct {
	t *logic.Term // the whole amount as one RatSort term
}

func heapNoAmount() { panic("heap: the zero HeapAmount is not an amount") }

func heapRat() *logic.Sort { return logic.RatSort() }

// HeapNone is noPerm.
func HeapNone(b *logic.Builder) HeapAmount { return HeapAmount{t: b.Rat(new(big.Rat))} }

// HeapFull is writePerm.
func HeapFull(b *logic.Builder) HeapAmount { return HeapAmount{t: b.Rat(big.NewRat(1, 1))} }

// HeapFraction is n/d as a closed amount. The denominator comes from source
// text, so a zero one is an error and not a panic: typing reports it as
// contract_not_well_formed:division_by_zero at the clause. An amount is
// returned only when err is nil.
func HeapFraction(b *logic.Builder, n, d int64, at token.Position) (HeapAmount, error) {
	if d == 0 {
		return HeapAmount{}, unsupported(at, "a permission amount divides by zero")
	}
	return HeapAmount{t: b.Rat(big.NewRat(n, d))}, nil
}

// HeapOfTerm is an amount from typing, at the clause's position. The error
// is for a term that is not RatSort; the amount is then the zero value and
// must not be used.
func HeapOfTerm(t *logic.Term, at token.Position) (HeapAmount, error) {
	if t == nil || !t.Sort().Equal(heapRat()) {
		return HeapAmount{}, unsupported(at, "a permission amount must be a rational term")
	}
	return HeapAmount{t: t}, nil
}

// HeapWildcardPart is `_` taken from a location that holds h: a fresh
// RatSort constant c. It returns a goal and a fact, SEPARATELY (FINDINGS.md
// F20; INTEGRATION.md section 3, Amounts):
//   - the goal to record is `0 < h`. If h can be 0, `0 < c < h` is a
//     contradiction and everything after it is proved for nothing, so this
//     is recorded and known on the path first;
//   - the fact to assume is `0 < c < h`. It is assumed and never checked:
//     nothing proves it of a fresh c, and recording it with r.check would
//     refute every wildcard.
//
// The remainder h - c is positive whenever h > 0. The constant is the
// builder's own Fresh (c1f6936: a fresh name cannot repeat), so it is
// distinct from every program name and from every other unknown.
func HeapWildcardPart(b *logic.Builder, h HeapAmount) (part HeapAmount, goal *logic.Term, fact *logic.Term) {
	if h.t == nil {
		heapNoAmount()
	}
	c := b.Fresh("heap-wild", heapRat())
	return HeapAmount{t: c}, b.Lt(heapZero(b), h.t), b.And(b.Lt(heapZero(b), c), b.Lt(c, h.t))
}

func heapZero(b *logic.Builder) *logic.Term { return b.Rat(new(big.Rat)) }

// Term is the amount as one RatSort term.
func (a HeapAmount) Term() *logic.Term { return a.t }

// numeral is the amount when it is a rational numeral, and whether it is.
func (a HeapAmount) numeral() (*big.Rat, bool) {
	if a.t == nil {
		heapNoAmount()
	}
	if a.t.Op() != logic.OpNum {
		return nil, false
	}
	return a.t.Number(), true
}

// HeapTruth is what this lane knows about a question on an amount.
type HeapTruth uint8

const (
	HeapOpen HeapTruth = iota + 1 // the amount mentions a perm parameter: an obligation, never a decision
	HeapYes
	HeapNo
)

// IsZero, IsPositive and IsFull answer for a closed amount and HeapOpen for
// an open one. A caller that gets HeapOpen must record the obligation; there
// is deliberately no bool form, so "open" can never be read as "false".
func (a HeapAmount) IsZero() HeapTruth {
	n, ok := a.numeral()
	if !ok {
		return HeapOpen
	}
	if n.Sign() == 0 {
		return HeapYes
	}
	return HeapNo
}

func (a HeapAmount) IsPositive() HeapTruth {
	n, ok := a.numeral()
	if !ok {
		return HeapOpen
	}
	if n.Sign() > 0 {
		return HeapYes
	}
	return HeapNo
}

func (a HeapAmount) IsFull() HeapTruth {
	n, ok := a.numeral()
	if !ok {
		return HeapOpen
	}
	if n.Cmp(big.NewRat(1, 1)) == 0 {
		return HeapYes
	}
	return HeapNo
}

// Plus and Minus are term arithmetic; they decide nothing.
func (a HeapAmount) Plus(b *logic.Builder, d HeapAmount) HeapAmount {
	return HeapAmount{t: b.Add(a.t, d.t)}
}

func (a HeapAmount) Minus(b *logic.Builder, d HeapAmount) HeapAmount {
	return HeapAmount{t: b.Sub(a.t, d.t)}
}

func (a HeapAmount) String() string {
	if a.t == nil {
		return "<no amount>"
	}
	if n, ok := a.numeral(); ok {
		return n.RatString()
	}
	return a.t.String()
}
