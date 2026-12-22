package smt_test

import (
	"context"
	"math/big"
	"math/rand"
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
	"github.com/darrenoakey/goproof/solver/smt"
)

// ask runs a query and checks what every answer must satisfy.
func ask(t *testing.T, b *logic.Builder, prove *logic.Term, assume ...*logic.Term) smt.Answer {
	t.Helper()
	if err := b.Err(); err != nil {
		t.Fatalf("query: %v", err)
	}
	a := smt.Check(context.Background(), b, smt.Query{Assume: assume, Prove: prove}, smt.DefaultLimits())
	if (a.Model != nil) != (a.Verdict == smt.Counterexample) || (a.Cause != "") != (a.Verdict == smt.Unknown) || (a.Reason != "") != (a.Verdict == smt.Unknown) {
		t.Fatalf("inconsistent answer %+v", a)
	}
	if a.Model != nil {
		if err := logic.Replay(assume, prove, a.Model); err != nil {
			t.Fatalf("counterexample does not replay: %v", err)
		}
	}
	return a
}

func want(t *testing.T, name string, a smt.Answer, v smt.Verdict) {
	t.Helper()
	if a.Verdict != v {
		t.Errorf("%s: got %q (%s: %s), want %q", name, a.Verdict, a.Cause, a.Reason, v)
	}
}

func TestIntegersAndRationals(t *testing.T) {
	b := logic.NewBuilder()
	x, y := b.Const("x", logic.IntSort()), b.Const("y", logic.IntSort())
	p, q := b.Const("p", logic.RatSort()), b.Const("q", logic.RatSort())
	zero, half, one := b.Rat(new(big.Rat)), b.Rat(big.NewRat(1, 2)), b.Rat(big.NewRat(1, 1))
	two := big.NewRat(2, 1)
	for _, c := range []struct {
		name   string
		want   smt.Verdict
		prove  *logic.Term
		assume []*logic.Term
	}{
		{"no integer between 0 and 1", smt.Holds, b.False(), []*logic.Term{b.Lt(b.Int(0), x), b.Lt(x, b.Int(1))}},
		{"a rational between 0 and 1", smt.Counterexample, b.False(), []*logic.Term{b.Lt(zero, p), b.Lt(p, one)}},
		{"order and equality", smt.Holds, b.Eq(x, y), []*logic.Term{b.Le(x, y), b.Le(y, x)}},
		{"order alone", smt.Counterexample, b.Eq(x, y), []*logic.Term{b.Le(x, y)}},
		{"parity by the common factor", smt.Holds, b.False(), []*logic.Term{
			b.Eq(b.Scale(two, x), b.Add(b.Scale(two, y), b.Int(1)))}},
		{"halves add up", smt.Holds, b.Eq(b.Add(p, q), one), []*logic.Term{b.Eq(p, half), b.Eq(q, half)}},
		{"a wildcard is positive, not enough to write", smt.Counterexample, b.Le(one, p), []*logic.Term{b.Lt(zero, p), b.Lt(p, q), b.Le(q, one)}},
		{"strict chains", smt.Holds, b.Lt(zero, q), []*logic.Term{b.Lt(zero, p), b.Lt(p, q)}},
		{"integers inside rationals", smt.Holds, b.Le(b.Int(1), x), []*logic.Term{b.Lt(zero, b.ToRat(x))}},
		{"conditional amounts", smt.Holds, b.Le(b.Ite(b.Eq(x, y), one, zero), one), nil},
		{"conditional amount too large", smt.Counterexample, b.Le(b.Add(p, b.Ite(b.Eq(x, y), half, zero)), half), []*logic.Term{b.Eq(p, half)}},
		{"contradictory assumptions", smt.Holds, b.False(), []*logic.Term{b.False()}},
		{"nothing to prove", smt.Holds, b.True(), nil},
	} {
		want(t, c.name, ask(t, b, c.prove, c.assume...), c.want)
	}
}

func TestEqualityAndFunctions(t *testing.T) {
	b := logic.NewBuilder()
	s, z, tr := logic.Opaque("Ref"), logic.IntSort(), logic.BoolSort()
	x, y, w := b.Const("x", s), b.Const("y", s), b.Const("w", s)
	i, j := b.Const("i", z), b.Const("j", z)
	f, g := b.Func("f", []*logic.Sort{s}, s), b.Func("g", []*logic.Sort{z}, s)
	h, k := b.Func("h", []*logic.Sort{s}, z), b.Func("k", []*logic.Sort{tr}, z)
	ff := func(n int) *logic.Term {
		r := x
		for range n {
			r = b.Apply(f, r)
		}
		return r
	}
	c := b.Const("c", tr)
	want(t, "f^5 and f^3 give f", ask(t, b, b.Eq(ff(1), x), b.Eq(ff(3), x), b.Eq(ff(5), x)), smt.Holds)
	want(t, "f^4 and f^2 do not", ask(t, b, b.Eq(ff(1), x), b.Eq(ff(4), x), b.Eq(ff(2), x)), smt.Counterexample)
	want(t, "arithmetic feeds congruence", ask(t, b, b.Eq(b.Apply(g, i), b.Apply(g, j)), b.Le(i, j), b.Lt(j, b.Add(i, b.Int(1)))), smt.Holds)
	want(t, "congruence feeds arithmetic", ask(t, b, b.Le(b.Apply(h, x), b.Apply(h, y)), b.Eq(x, y)), smt.Holds)
	want(t, "no congruence without equality", ask(t, b, b.Le(b.Apply(h, x), b.Apply(h, y))), smt.Counterexample)
	want(t, "a proposition as argument", ask(t, b, b.Eq(b.Apply(k, c), b.Apply(k, b.Lt(i, j))), b.Iff(c, b.Lt(i, j))), smt.Holds)
	want(t, "three unequal references exist", ask(t, b, b.False(), b.Distinct(x, y, w)), smt.Counterexample)
	want(t, "equality is transitive", ask(t, b, b.Eq(x, w), b.Eq(x, y), b.Eq(y, w)), smt.Holds)
}

func TestUnknownSaysWhy(t *testing.T) {
	check := func(name string, a smt.Answer, cause smt.Cause) {
		t.Helper()
		if a.Verdict != smt.Unknown || a.Cause != cause || a.Reason == "" {
			t.Errorf("%s: got %+v, want cause %q", name, a, cause)
		}
	}
	b := logic.NewBuilder()
	x, y := b.Const("x", logic.IntSort()), b.Const("y", logic.IntSort())
	odd := b.Eq(b.Scale(big.NewRat(2, 1), x), b.Add(b.Scale(big.NewRat(4, 1), y), b.Int(2)))
	run := func(q smt.Query, change func(*smt.Limits)) smt.Answer {
		l := smt.DefaultLimits()
		change(&l)
		return smt.Check(context.Background(), b, q, l)
	}
	q := smt.Query{Assume: []*logic.Term{odd, b.Lt(b.Int(4), x)}, Prove: b.Lt(b.Int(9), y)}
	check("rounds", run(q, func(l *smt.Limits) { l.Rounds = 1 }), smt.CauseLimit)
	check("terms", run(q, func(l *smt.Limits) { l.Terms = 3 }), smt.CauseLimit)
	check("clauses", run(q, func(l *smt.Limits) { l.Clauses = 1 }), smt.CauseLimit)
	check("time", run(q, func(l *smt.Limits) { l.Time = 1 }), smt.CauseLimit)
	check("a zero limit", run(q, func(l *smt.Limits) { l.Bits = 0 }), smt.CauseInput)
	check("no goal", run(smt.Query{}, func(*smt.Limits) {}), smt.CauseInput)
	check("an open term", run(smt.Query{Prove: b.Le(b.Var("v", logic.IntSort()), x)}, func(*smt.Limits) {}), smt.CauseInput)
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	check("canceled", smt.Check(ctx, b, q, smt.DefaultLimits()), smt.CauseCanceled)

	b.Not(x) // badly sorted, and not part of any query
	check("a builder with an error", run(q, func(*smt.Limits) {}), smt.CauseInput)
}

// The reference check below evaluates random queries with its own closures over
// every interpretation of a domain which the assumptions make exhaustive. It
// uses nothing of the procedure or of logic's evaluator.
type world struct {
	x, y  int
	table [3]int
}

type number struct {
	term *logic.Term
	eval func(world) int
}

type claim struct {
	term *logic.Term
	eval func(world) bool
}

type random struct {
	*rand.Rand
	b *logic.Builder
	f *logic.Func
}

func (r random) number(depth int) number {
	switch n := r.Intn(6); {
	case n == 0:
		k := r.Intn(3)
		return number{r.b.Int(int64(k)), func(world) int { return k }}
	case n <= 2 || depth == 0:
		if r.Intn(2) == 0 {
			return number{r.b.Const("x", logic.IntSort()), func(w world) int { return w.x }}
		}
		return number{r.b.Const("y", logic.IntSort()), func(w world) int { return w.y }}
	case n == 3:
		a := r.atom(depth - 1)
		p, q := r.small(depth-1), r.small(depth-1)
		return number{r.b.Ite(a.term, p.term, q.term), func(w world) int {
			if a.eval(w) {
				return p.eval(w)
			}
			return q.eval(w)
		}}
	default:
		return r.small(depth)
	}
}

// small is a number that the assumptions keep between 0 and 2.
func (r random) small(depth int) number {
	if depth > 0 && r.Intn(2) == 0 {
		a := r.small(depth - 1)
		return number{r.b.Apply(r.f, a.term), func(w world) int { return w.table[a.eval(w)] }}
	}
	if r.Intn(2) == 0 {
		return number{r.b.Const("x", logic.IntSort()), func(w world) int { return w.x }}
	}
	return number{r.b.Const("y", logic.IntSort()), func(w world) int { return w.y }}
}

func (r random) atom(depth int) claim {
	p, q := r.number(depth), r.number(depth)
	k := r.Intn(5) - 2
	switch r.Intn(3) {
	case 0:
		return claim{r.b.Eq(p.term, q.term), func(w world) bool { return p.eval(w) == q.eval(w) }}
	case 1:
		return claim{r.b.Le(r.b.Add(p.term, r.b.Int(int64(k))), q.term), func(w world) bool { return p.eval(w)+k <= q.eval(w) }}
	default:
		sum := r.b.Add(p.term, r.b.Scale(big.NewRat(2, 1), q.term))
		return claim{r.b.Lt(sum, r.b.Int(int64(k+3))), func(w world) bool { return p.eval(w)+2*q.eval(w) < k+3 }}
	}
}

func (r random) claim(depth int) claim {
	if depth == 0 {
		return r.atom(2)
	}
	p, q := r.claim(depth-1), r.claim(depth-1)
	switch r.Intn(4) {
	case 0:
		return claim{r.b.And(p.term, q.term), func(w world) bool { return p.eval(w) && q.eval(w) }}
	case 1:
		return claim{r.b.Or(p.term, q.term), func(w world) bool { return p.eval(w) || q.eval(w) }}
	case 2:
		return claim{r.b.Iff(p.term, q.term), func(w world) bool { return p.eval(w) == q.eval(w) }}
	default:
		return claim{r.b.Not(p.term), func(w world) bool { return !p.eval(w) }}
	}
}

func TestAgainstEveryInterpretation(t *testing.T) {
	var worlds []world
	for n := range 243 {
		worlds = append(worlds, world{n % 3, n / 3 % 3, [3]int{n / 9 % 3, n / 27 % 3, n / 81}})
	}
	seen := make(map[smt.Verdict]int)
	for seed := range int64(300) {
		b := logic.NewBuilder()
		z := logic.IntSort()
		f := b.Func("f", []*logic.Sort{z}, z)
		r := random{rand.New(rand.NewSource(seed)), b, f}
		var assume []*logic.Term
		for _, v := range []*logic.Term{b.Const("x", z), b.Const("y", z), b.Apply(f, b.Int(0)), b.Apply(f, b.Int(1)), b.Apply(f, b.Int(2))} {
			assume = append(assume, b.Le(b.Int(0), v), b.Le(v, b.Int(2)))
		}
		premise, goal := r.claim(1), r.claim(2)
		expect := smt.Holds
		for _, w := range worlds {
			if premise.eval(w) && !goal.eval(w) {
				expect = smt.Counterexample
				break
			}
		}
		a := ask(t, b, goal.term, append(assume, premise.term)...)
		seen[a.Verdict]++
		if a.Verdict != expect {
			t.Errorf("seed %d: got %q (%s: %s), want %q\nassume %s\nprove %s", seed, a.Verdict, a.Cause, a.Reason, expect, premise.term, goal.term)
		}
	}
	if seen[smt.Holds] < 10 || seen[smt.Counterexample] < 10 {
		t.Errorf("the random queries are one-sided: %v", seen)
	}
}

// No single atom here is impossible, so the constructors cannot decide it: the
// same query over Rat has a counterexample. Only a split on a fractional value
// separates the two sorts.
func TestIntegersNeedBranching(t *testing.T) {
	build := func(s *logic.Sort) (b *logic.Builder, clash, reach []*logic.Term) {
		b = logic.NewBuilder()
		num := func(n int64) *logic.Term {
			if s.Kind() == logic.KindInt {
				return b.Int(n)
			}
			return b.Rat(big.NewRat(n, 1))
		}
		times := func(n int64, x *logic.Term) *logic.Term { return b.Scale(big.NewRat(n, 1), x) }
		x, y, z := b.Const("x", s), b.Const("y", s), b.Const("z", s)
		// y is even and odd, within bounds which make the splits end.
		clash = []*logic.Term{
			b.Eq(y, times(2, x)), b.Eq(y, b.Add(times(2, z), num(1))),
			b.Le(num(0), x), b.Le(x, num(5)),
		}
		// The least solution with x >= 2 over Rat is not integral.
		reach = []*logic.Term{b.Eq(times(3, x), b.Add(times(2, y), num(1))), b.Le(num(2), x)}
		return b, clash, reach
	}
	b, clash, reach := build(logic.IntSort())
	want(t, "even and odd", ask(t, b, b.False(), clash...), smt.Holds)
	a := ask(t, b, b.False(), reach...)
	want(t, "a solution past a fractional one", a, smt.Counterexample)
	if a.Verdict == smt.Counterexample && a.Used.Rounds == 0 {
		t.Error("the first candidate was already integral: this no longer tests branching")
	}
	b, clash, _ = build(logic.RatSort())
	want(t, "the same over Rat", ask(t, b, b.False(), clash...), smt.Counterexample)
}

func TestMin(t *testing.T) {
	b := logic.NewBuilder()
	p, q := b.Const("p", logic.RatSort()), b.Const("q", logic.RatSort())
	quarter, half := b.Rat(big.NewRat(1, 4)), b.Rat(big.NewRat(1, 2))
	if b.Min(half, quarter) != quarter || b.Min(quarter, half) != quarter {
		t.Error("the lesser of two numerals is not decided at once")
	}
	m := b.Min(p, q)
	want(t, "no more than either", ask(t, b, b.And(b.Le(m, p), b.Le(m, q))), smt.Holds)
	want(t, "one of the two", ask(t, b, b.Or(b.Eq(m, p), b.Eq(m, q))), smt.Holds)
	want(t, "symmetric", ask(t, b, b.Eq(m, b.Min(q, p))), smt.Holds)
	want(t, "not always the first", ask(t, b, b.Eq(m, p)), smt.Counterexample)
}
