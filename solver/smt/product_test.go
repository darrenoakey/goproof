package smt_test

import (
	"math/big"
	"math/rand"
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
	"github.com/darrenoakey/goproof/solver/smt"
)

// The obligations are those of the upstream fixtures named beside them, and
// false variants.
func TestProductsAndDivision(t *testing.T) {
	k := newKit()
	c := func(name string) *logic.Term { return k.Const(name, k.z) }
	x, y, w, i, n, sum := c("x"), c("y"), c("w"), c("i"), c("n"), c("sum")
	num := k.Int
	mul, div, mod := k.Mul, k.TruncDiv, k.TruncMod
	next := func(t *logic.Term) *logic.Term { return k.Add(t, num(1)) }
	prev := func(t *logic.Term) *logic.Term { return k.Sub(t, num(1)) }
	upTo := func(lo int64, t *logic.Term, hi int64) *logic.Term { return k.And(k.Le(num(lo), t), k.Le(t, num(hi))) }
	triangle := func(n *logic.Term) *logic.Term { return div(mul(n, prev(n)), num(2)) }
	fac := k.Func("fac", []*logic.Sort{k.z}, k.z)
	seqs := k.Const("seqs", logic.SeqOf(k.z))
	run(t, k.Builder, []obligation{
		{"while1: step", smt.Holds, k.Eq(k.Add(w, y), mul(next(i), y)), []*logic.Term{k.Eq(w, mul(i, y))}},
		{"while1: exit", smt.Holds, k.Eq(w, mul(x, y)), []*logic.Term{k.Eq(w, mul(i, y)), k.Le(i, x), k.Not(k.Lt(i, x))}},
		{"while1: left too early", smt.Counterexample, k.Eq(w, mul(x, y)), []*logic.Term{k.Eq(w, mul(i, y)), k.Le(i, x)}},
		{"Test2: step", smt.Holds, k.Eq(k.Scale(big.NewRat(2, 1), k.Add(sum, i)), mul(next(i), i)), []*logic.Term{k.Eq(k.Scale(big.NewRat(2, 1), sum), mul(i, prev(i)))}},
		{"Test2: exit", smt.Holds, k.Eq(k.Scale(big.NewRat(2, 1), sum), mul(next(n), n)), []*logic.Term{k.Eq(k.Scale(big.NewRat(2, 1), sum), mul(i, prev(i))), k.Le(i, next(n)), k.Lt(n, i)}},
		{"basic-annotations: step", smt.Holds, k.Eq(k.Add(sum, i), triangle(next(i))), []*logic.Term{k.Eq(sum, triangle(i)), k.Le(num(1), i)}},
		{"basic-annotations: exit", smt.Holds, k.Eq(sum, div(mul(n, next(n)), num(2))), []*logic.Term{k.Eq(sum, triangle(i)), k.Eq(i, next(n))}},
		{"basic-annotations: wrong step", smt.Counterexample, k.Eq(k.Add(sum, next(i)), triangle(next(i))), []*logic.Term{k.Eq(sum, triangle(i)), k.Le(num(1), i)}},
		{"basic-annotations: even half", smt.Holds, k.Eq(k.Scale(big.NewRat(2, 1), div(n, num(2))), n), []*logic.Term{k.Eq(mod(n, num(2)), num(0))}},
		{"basic-annotations: odd half", smt.Counterexample, k.Eq(k.Scale(big.NewRat(2, 1), div(n, num(2))), n), nil},
		{"disableNL_success", smt.Holds, upTo(0, mul(x, y), 100), []*logic.Term{upTo(0, x, 10), upTo(0, y, 10)}},
		{"disableNL_success, tighter", smt.Counterexample, upTo(0, mul(x, y), 99), []*logic.Term{upTo(0, x, 10), upTo(0, y, 10)}},
		{"blank-identifier1", smt.Holds, k.Eq(k.Add(mul(w, y), n), x), []*logic.Term{k.Not(k.Eq(y, num(0))), k.Eq(w, div(x, y)), k.Eq(n, mod(x, y))}},
		{"blank-identifier1 without its precondition", smt.Counterexample, k.Eq(k.Add(mul(w, y), n), x), []*logic.Term{k.Eq(w, div(x, y)), k.Eq(n, mod(x, y))}},
		{"collatz: the half is less", smt.Holds, k.And(k.Le(num(0), div(n, num(2))), k.Lt(div(n, num(2)), n)), []*logic.Term{k.Lt(num(1), n)}},
		{"collatz: also at zero", smt.Counterexample, k.Lt(div(n, num(2)), n), []*logic.Term{k.Le(num(0), n)}},
		{"factorial", smt.Holds, k.Eq(mul(n, k.Apply(fac, prev(n))), mul(next(i), k.Apply(fac, i))), []*logic.Term{k.Eq(n, next(i))}},
		{"multi-channel: square of an equal", smt.Holds, k.Eq(mul(w, w), mul(x, x)), []*logic.Term{k.Eq(w, x)}},
		{"square of another", smt.Counterexample, k.Eq(w, x), []*logic.Term{k.Eq(mul(w, w), mul(x, x))}},
		{"parallel_search_replace: last block", smt.Holds, k.Eq(k.Add(mul(prev(k.SeqLen(seqs)), w), w), mul(k.SeqLen(seqs), w)), nil},
		{"rows do not overlap", smt.Holds, k.Lt(k.Add(mul(i, w), x), mul(n, w)), []*logic.Term{k.Lt(i, n), k.Le(num(0), x), k.Lt(x, w)}},

		// Without bounds: only the order of the products themselves decides these.
		{"monotone", smt.Holds, k.Le(mul(i, w), mul(n, w)), []*logic.Term{k.Le(i, n), k.Le(num(0), w)}},
		{"monotone, sign unknown", smt.Counterexample, k.Le(mul(i, w), mul(n, w)), []*logic.Term{k.Le(i, n)}},
		{"antitone", smt.Holds, k.Le(mul(n, w), mul(i, w)), []*logic.Term{k.Le(i, n), k.Le(w, num(0))}},
		{"one more row", smt.Holds, k.Le(k.Add(mul(i, w), w), mul(n, w)), []*logic.Term{k.Lt(i, n), k.Le(num(0), w)}},
		{"two more rows", smt.Counterexample, k.Le(k.Add(mul(i, w), w, w), mul(n, w)), []*logic.Term{k.Lt(i, n), k.Le(num(0), w)}},
		{"with two common factors", smt.Holds, k.Le(mul(mul(i, w), w), mul(mul(n, w), w)), []*logic.Term{k.Le(num(0), i), k.Le(i, n), k.Le(num(0), w)}},
		{"cancelled", smt.Holds, k.Lt(i, n), []*logic.Term{k.Lt(mul(i, w), mul(n, w)), k.Lt(num(0), w)}},

		{"/ truncates", smt.Holds, k.Eq(div(x, num(2)), num(-3)), []*logic.Term{k.Eq(x, num(-7))}},
		{"/ is not the floor", smt.Counterexample, k.Le(k.Scale(big.NewRat(2, 1), div(x, num(2))), x), nil},
		{"% has the sign of the dividend", smt.Holds, upTo(-2, mod(x, num(-3)), 0), []*logic.Term{k.Le(x, num(0))}},
		{"% can be negative", smt.Counterexample, k.Le(num(0), mod(x, num(3))), nil},
		{"division by zero is no proof", smt.Counterexample, k.Eq(div(x, num(0)), num(0)), nil},
		{"division by zero is one value", smt.Holds, k.Eq(div(x, y), div(x, num(0))), []*logic.Term{k.Eq(y, num(0))}},
		{"6 is a product", smt.Counterexample, k.Not(k.Eq(mul(x, y), num(6))), []*logic.Term{k.Lt(num(1), x), k.Lt(x, y)}},
		{"7 is prime", smt.Holds, k.Not(k.Eq(mul(x, y), num(7))), []*logic.Term{upTo(2, x, 6), upTo(2, y, 6)}},
	})
}

func TestProductsOfAmounts(t *testing.T) {
	b := logic.NewBuilder()
	p, q, r := b.Const("p", logic.RatSort()), b.Const("q", logic.RatSort()), b.Const("r", logic.RatSort())
	n, d := b.Const("n", logic.IntSort()), b.Const("d", logic.IntSort())
	zero, one := b.Rat(new(big.Rat)), b.Rat(big.NewRat(1, 1))
	unit := func(p *logic.Term) *logic.Term { return b.And(b.Lt(zero, p), b.Le(p, one)) }
	share := b.RatDiv(b.ToRat(n), b.ToRat(d)) // dividend/divisor, as in predicates/simple3.gobra
	run(t, b, []obligation{
		{"a share of a share", smt.Holds, b.And(unit(b.Mul(p, q)), b.Le(b.Mul(p, q), p)), []*logic.Term{unit(p), unit(q)}},
		{"a strict share", smt.Counterexample, b.Lt(b.Mul(p, q), p), []*logic.Term{unit(p), unit(q)}},
		{"shares add up", smt.Holds, b.Eq(b.Add(b.Mul(p, q), b.Mul(p, r)), p), []*logic.Term{b.Eq(b.Add(q, r), one)}},
		{"a larger share", smt.Holds, b.Lt(b.Mul(p, r), b.Mul(q, r)), []*logic.Term{b.Lt(p, q), b.Lt(zero, r)}},
		{"a larger share of nothing", smt.Counterexample, b.Lt(b.Mul(p, r), b.Mul(q, r)), []*logic.Term{b.Lt(p, q), b.Le(zero, r)}},
		{"a quotient", smt.Holds, unit(share), []*logic.Term{b.Lt(b.Int(0), n), b.Le(n, d)}},
		{"a quotient above one", smt.Counterexample, unit(share), []*logic.Term{b.Lt(b.Int(0), n), b.Lt(b.Int(0), d)}},
		{"unfolding half of p", smt.Holds, b.Eq(b.Add(b.RatDiv(p, b.Rat(big.NewRat(2, 1))), b.Scale(big.NewRat(1, 2), p)), p), nil},
	})
}

type polynomial struct {
	term *logic.Term
	eval func(v [3]int) int
}

// polynomial builds x, y, z and small numerals with +, -, *, / and %. The
// divisor is z, which the assumptions keep from zero, or a numeral.
func (r random) polynomial(depth int) polynomial {
	z := logic.IntSort()
	if depth == 0 || r.Intn(5) == 0 {
		if n := r.Intn(4); n < 3 {
			return polynomial{r.b.Const([]string{"x", "y", "z"}[n], z), func(v [3]int) int { return v[n] }}
		}
		n := r.Intn(7) - 3
		return polynomial{r.b.Int(int64(n)), func([3]int) int { return n }}
	}
	p, q := r.polynomial(depth-1), r.polynomial(depth-1)
	divisor := polynomial{r.b.Const("z", z), func(v [3]int) int { return v[2] }}
	if r.Intn(2) == 0 {
		n := []int{-3, -2, 2, 3}[r.Intn(4)]
		divisor = polynomial{r.b.Int(int64(n)), func([3]int) int { return n }}
	}
	switch r.Intn(6) {
	case 0:
		return polynomial{r.b.Add(p.term, q.term), func(v [3]int) int { return p.eval(v) + q.eval(v) }}
	case 1:
		return polynomial{r.b.Sub(p.term, q.term), func(v [3]int) int { return p.eval(v) - q.eval(v) }}
	case 2:
		return polynomial{r.b.TruncDiv(p.term, divisor.term), func(v [3]int) int { return p.eval(v) / divisor.eval(v) }}
	case 3:
		return polynomial{r.b.TruncMod(p.term, divisor.term), func(v [3]int) int { return p.eval(v) % divisor.eval(v) }}
	default:
		return polynomial{r.b.Mul(p.term, q.term), func(v [3]int) int { return p.eval(v) * q.eval(v) }}
	}
}

// Go's own operators are the reference: they are what Gobra's / and % mean.
func TestPolynomialsAgainstEveryValue(t *testing.T) {
	seen := make(map[smt.Verdict]int)
	for seed := range int64(300) {
		b := logic.NewBuilder()
		r := random{Rand: rand.New(rand.NewSource(seed)), b: b}
		var assume []*logic.Term
		for _, name := range []string{"x", "y", "z"} {
			v := b.Const(name, logic.IntSort())
			assume = append(assume, b.Le(b.Int(-3), v), b.Le(v, b.Int(3)))
		}
		assume = append(assume, b.Not(b.Eq(b.Const("z", logic.IntSort()), b.Int(0))))
		p, q, s := r.polynomial(2), r.polynomial(2), r.polynomial(1)
		n := r.Intn(9) - 4
		prove := b.Le(p.term, b.Add(q.term, b.Int(int64(n))))
		holds := func(v [3]int) bool { return p.eval(v) <= q.eval(v)+n }
		if r.Intn(3) == 0 {
			prove = b.Not(b.Eq(p.term, b.Add(q.term, b.Int(int64(n)))))
			holds = func(v [3]int) bool { return p.eval(v) != q.eval(v)+n }
		}
		assume = append(assume, b.Le(b.Int(0), s.term))
		expect := smt.Holds
		for i := range 7 * 7 * 7 {
			v := [3]int{i%7 - 3, i/7%7 - 3, i/49 - 3}
			if v[2] != 0 && s.eval(v) >= 0 && !holds(v) {
				expect = smt.Counterexample
				break
			}
		}
		a := ask(t, b, prove, assume...)
		seen[a.Verdict]++
		if a.Verdict == smt.Unknown {
			t.Logf("seed %d: unknown (%s: %s), want %q", seed, a.Cause, a.Reason, expect)
		} else if a.Verdict != expect {
			t.Errorf("seed %d: got %q, want %q\nassume %s\nprove %s", seed, a.Verdict, expect, assume, prove)
		}
	}
	if seen[smt.Holds] < 10 || seen[smt.Counterexample] < 10 || seen[smt.Unknown] > 15 {
		t.Errorf("verdicts are one-sided or often unknown: %v", seen)
	}
}

func TestAmountProductsAgainstEveryValue(t *testing.T) {
	quarter := func(n int) *big.Rat { return big.NewRat(int64(n), 4) }
	seen := make(map[smt.Verdict]int)
	for seed := range int64(200) {
		b := logic.NewBuilder()
		r := rand.New(rand.NewSource(seed))
		p, q, n := b.Const("p", logic.RatSort()), b.Const("q", logic.RatSort()), b.Const("n", logic.IntSort())
		grid := func(t *logic.Term) *logic.Term {
			var eqs []*logic.Term
			for i := range 5 {
				eqs = append(eqs, b.Eq(t, b.Rat(quarter(i))))
			}
			return b.Or(eqs...)
		}
		type amount struct {
			term *logic.Term
			eval func(p, q, n *big.Rat) *big.Rat
		}
		pick := func() amount {
			switch r.Intn(4) {
			case 0:
				return amount{b.Mul(p, q), func(p, q, _ *big.Rat) *big.Rat { return new(big.Rat).Mul(p, q) }}
			case 1:
				return amount{b.RatDiv(q, b.ToRat(n)), func(_, q, n *big.Rat) *big.Rat { return new(big.Rat).Quo(q, n) }}
			case 2:
				return amount{b.Mul(p, b.ToRat(n)), func(p, _, n *big.Rat) *big.Rat { return new(big.Rat).Mul(p, n) }}
			default:
				return amount{q, func(_, q, _ *big.Rat) *big.Rat { return q }}
			}
		}
		x, y, limit := pick(), pick(), quarter(r.Intn(13))
		strict := r.Intn(2) == 0
		prove := b.Le(b.Add(x.term, y.term), b.Rat(limit))
		if strict {
			prove = b.Lt(b.Add(x.term, y.term), b.Rat(limit))
		}
		expect := smt.Holds
		for i := range 5 * 5 * 3 {
			pv, qv, nv := quarter(i%5), quarter(i/5%5), big.NewRat(int64(i/25+1), 1)
			sum := new(big.Rat).Add(x.eval(pv, qv, nv), y.eval(pv, qv, nv))
			if order := sum.Cmp(limit); order > 0 || strict && order == 0 {
				expect = smt.Counterexample
				break
			}
		}
		a := ask(t, b, prove, grid(p), grid(q), b.Le(b.Int(1), n), b.Le(n, b.Int(3)))
		seen[a.Verdict]++
		if a.Verdict != expect {
			t.Errorf("seed %d: got %q (%s: %s), want %q\nprove %s", seed, a.Verdict, a.Cause, a.Reason, expect, prove)
		}
	}
	if seen[smt.Holds] < 10 || seen[smt.Counterexample] < 10 {
		t.Errorf("the random queries are one-sided: %v", seen)
	}
}
