package smt_test

import (
	"context"
	"math/big"
	"math/rand"
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
	"github.com/darrenoakey/goproof/solver/smt"
)

func TestQuantifiers(t *testing.T) {
	k := newKit()
	s := logic.SeqOf(k.z)
	xs, ys := k.Const("xs", s), k.Const("ys", s)
	i, j := k.Var("i", k.z), k.Var("j", k.z)
	n := k.Const("n", k.z)
	zero := k.Int(0)
	in := func(s, i *logic.Term) *logic.Term { return k.And(k.Le(zero, i), k.Lt(i, k.SeqLen(s))) }
	at := k.SeqAt
	all := func(trigger, body *logic.Term, vars ...*logic.Term) *logic.Term {
		return k.Forall(vars, [][]*logic.Term{{trigger}}, body)
	}
	zeros := all(at(xs, i), k.Implies(in(xs, i), k.Eq(at(xs, i), zero)), i)
	next := k.Add(i, k.Int(1))
	step := all(at(xs, next), k.Implies(k.And(in(xs, i), in(xs, next)), k.Eq(at(xs, next), k.Add(at(xs, i), k.Int(1)))), i)
	same := all(at(xs, i), k.Implies(in(xs, i), k.Eq(at(xs, i), at(ys, i))), i)
	f := k.Func("f", []*logic.Sort{k.z}, k.z)
	loop := all(k.Apply(f, i), k.Lt(k.Apply(f, i), k.Apply(f, next)), i)
	run(t, k.Builder, []obligation{
		{"use an instance", smt.Holds, k.Eq(at(xs, n), zero), []*logic.Term{zeros, in(xs, n)}},
		{"outside the range", smt.Counterexample, k.Eq(at(xs, n), zero), []*logic.Term{zeros}},
		{"prove by a witness", smt.Holds, same, []*logic.Term{k.Eq(xs, ys)}},
		{"refute by a witness", smt.Counterexample, zeros, nil},
		{"all items equal", smt.Holds, k.Eq(xs, ys), []*logic.Term{same, k.Eq(k.SeqLen(xs), k.SeqLen(ys))}},
		{"a sum in a pattern", smt.Holds, k.Eq(at(xs, k.Int(2)), k.Int(7)), []*logic.Term{step, k.Lt(k.Int(2), k.SeqLen(xs)), k.Eq(at(xs, zero), k.Int(5))}},
		{"exists", smt.Holds, k.Exists([]*logic.Term{j}, [][]*logic.Term{{at(xs, j)}}, k.And(in(xs, j), k.Eq(at(xs, j), n))), []*logic.Term{in(xs, zero), k.Eq(at(xs, zero), n)}},
		{"a chain found by its trigger", smt.Holds, k.Lt(k.Apply(f, zero), k.Apply(f, k.Int(2))), []*logic.Term{loop}},
	})
	limits := smt.DefaultLimits()
	limits.Instances = 5
	a := smt.Check(context.Background(), k.Builder, smt.Query{Assume: []*logic.Term{loop, k.Eq(k.Apply(f, zero), n)}, Prove: k.False()}, limits)
	if a.Verdict != smt.Unknown || a.Cause != smt.CauseLimit || a.Reason != "Limits.Instances" {
		t.Errorf("an endless trigger gave %+v", a)
	}
}

func TestReplaceRespectsInnerQuantifiers(t *testing.T) {
	b := logic.NewBuilder()
	z := logic.IntSort()
	x, y := b.Var("x", z), b.Var("y", z)
	inner := b.Forall([]*logic.Term{x}, nil, b.Le(x, y))
	got := b.Replace(b.And(b.Le(x, b.Int(3)), inner), map[*logic.Term]*logic.Term{x: b.Int(9), y: b.Int(4)})
	if got != b.False() {
		t.Errorf("9 <= 3 should make the conjunction false, got %s", got)
	}
	if got := b.Replace(inner, map[*logic.Term]*logic.Term{x: b.Int(9), y: b.Int(4)}); got != b.Forall([]*logic.Term{x}, nil, b.Le(x, b.Int(4))) {
		t.Errorf("the inner variable was replaced: %s", got)
	}
	if b.Err() != nil {
		t.Fatal(b.Err())
	}
}

// Amounts range over 0, 1/4, .., 1 and references over three values, both
// stated as disjunctions. The expected verdict is computed here, in quarters.
type held struct {
	p, q, i int // quarters, quarters, integer
	ref     [3]int
}

func TestAmountsAndReferencesAgainstEveryInterpretation(t *testing.T) {
	var states []held
	for p := range 5 {
		for q := range 5 {
			for i := range 2 {
				for r := range 27 {
					states = append(states, held{p, q, i, [3]int{r % 3, r / 3 % 3, r / 9}})
				}
			}
		}
	}
	type claim struct {
		term *logic.Term
		eval func(held) bool
	}
	seen := make(map[smt.Verdict]int)
	for seed := range int64(300) {
		r := rand.New(rand.NewSource(seed))
		b := logic.NewBuilder()
		ref := logic.Opaque("Ref")
		quarter := func(n int) *logic.Term { return b.Rat(big.NewRat(int64(n), 4)) }
		p, q, i := b.Const("p", logic.RatSort()), b.Const("q", logic.RatSort()), b.Const("i", logic.IntSort())
		refs := []*logic.Term{b.Const("a", ref), b.Const("b", ref), b.Const("c", ref)}
		type amount struct {
			term *logic.Term
			eval func(held) int
		}
		pick := func() amount {
			x, y := r.Intn(3), r.Intn(3)
			switch r.Intn(5) {
			case 0:
				return amount{p, func(h held) int { return h.p }}
			case 1:
				return amount{q, func(h held) int { return h.q }}
			case 2:
				return amount{b.ToRat(i), func(h held) int { return 4 * h.i }}
			case 3:
				return amount{b.Ite(b.Eq(refs[x], refs[y]), p, quarter(0)), func(h held) int {
					if h.ref[x] == h.ref[y] {
						return h.p
					}
					return 0
				}}
			default:
				return amount{b.Scale(big.NewRat(2, 1), q), func(h held) int { return 2 * h.q }}
			}
		}
		atom := func() claim {
			x, y, n := pick(), pick(), r.Intn(7)
			left := b.Add(x.term, y.term)
			switch r.Intn(4) {
			case 0:
				return claim{b.Le(left, quarter(n)), func(h held) bool { return x.eval(h)+y.eval(h) <= n }}
			case 1:
				return claim{b.Lt(left, quarter(n)), func(h held) bool { return x.eval(h)+y.eval(h) < n }}
			case 2:
				return claim{b.Eq(left, quarter(n)), func(h held) bool { return x.eval(h)+y.eval(h) == n }}
			default:
				u, v := r.Intn(3), r.Intn(3)
				return claim{b.Eq(refs[u], refs[v]), func(h held) bool { return h.ref[u] == h.ref[v] }}
			}
		}
		x, y, z := atom(), atom(), atom()
		premise := claim{b.Or(x.term, b.Not(y.term)), func(h held) bool { return x.eval(h) || !y.eval(h) }}
		goal := claim{b.Implies(y.term, z.term), func(h held) bool { return !y.eval(h) || z.eval(h) }}
		grid := func(t *logic.Term) *logic.Term {
			var eqs []*logic.Term
			for n := range 5 {
				eqs = append(eqs, b.Eq(t, quarter(n)))
			}
			return b.Or(eqs...)
		}
		expect := smt.Holds
		for _, h := range states {
			if premise.eval(h) && !goal.eval(h) {
				expect = smt.Counterexample
				break
			}
		}
		a := ask(t, b, goal.term, grid(p), grid(q), b.Le(b.Int(0), i), b.Le(i, b.Int(1)), premise.term)
		seen[a.Verdict]++
		if a.Verdict != expect {
			t.Errorf("seed %d: got %q (%s: %s), want %q\nassume %s\nprove %s", seed, a.Verdict, a.Cause, a.Reason, expect, premise.term, goal.term)
		}
	}
	if seen[smt.Holds] < 10 || seen[smt.Counterexample] < 10 {
		t.Errorf("the random queries are one-sided: %v", seen)
	}
}

// A true quantifier over a range is checked at every value of it. Where a model
// fails, the instance is added, also if no term of the query matches a trigger.
func TestModelsOfBoundedQuantifiers(t *testing.T) {
	b := logic.NewBuilder()
	z, ref := logic.IntSort(), logic.Opaque("Ref")
	elem, index := b.Func("elem", []*logic.Sort{ref, z}, ref), b.Func("index", []*logic.Sort{ref}, z)
	p, q, null := b.Const("p", ref), b.Const("q", ref), b.Const("nil", ref)
	i, j, n := b.Var("i", z), b.Var("j", z), b.Const("n", z)
	in := func(i, n *logic.Term) *logic.Term { return b.And(b.Le(b.Int(0), i), b.Lt(i, n)) }
	at := func(p, i *logic.Term) *logic.Term { return b.Apply(elem, p, i) }
	all := func(body *logic.Term, vars ...*logic.Term) *logic.Term { return b.Forall(vars, nil, body) }
	places := all(b.Implies(b.And(b.Not(b.Eq(p, null)), in(i, n)), b.Eq(b.Apply(index, at(p, i)), i)), i)
	absent := all(b.Implies(b.Eq(p, null), b.Eq(at(p, i), null)), i) // for all integers, but only of nil
	some := []*logic.Term{places, absent, b.Not(b.Eq(p, null)), b.Eq(n, b.Int(3))}
	run(t, b, []obligation{
		{"the facts have a model", smt.Counterexample, b.False(), some},
		{"different places", smt.Holds, all(b.Implies(b.And(in(i, n), in(j, n), b.Lt(i, j)), b.Not(b.Eq(at(p, i), at(p, j)))), i, j), some},
		{"places need not differ", smt.Counterexample, all(b.Implies(b.And(in(i, n), in(j, n), b.Le(i, j)), b.Not(b.Eq(at(p, i), at(p, j)))), i, j), some},
		{"outside the range", smt.Counterexample, b.Not(b.Eq(at(p, b.Int(3)), at(p, b.Int(4)))), some},
		{"another place", smt.Counterexample, b.Not(b.Eq(q, at(p, b.Int(2)))), some},
	})
	// Over all integers nothing can be checked completely.
	open := ask(t, b, b.False(), all(b.Eq(b.Apply(index, at(p, i)), i), i))
	if open.Verdict != smt.Unknown {
		t.Errorf("a fact about all integers: %+v", open)
	}
}
