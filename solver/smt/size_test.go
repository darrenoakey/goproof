package smt_test

import (
	"math/big"
	"math/rand"
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
	"github.com/darrenoakey/goproof/solver/smt"
)

// The size obligations of the corpus, by fixture, and false variants.
func TestSizes(t *testing.T) {
	k := newKit()
	ss, bs, qs := logic.SetOf(k.z), logic.MultisetOf(k.z), logic.SeqOf(k.z)
	s, u := k.Const("s", ss), k.Const("u", ss)
	m, n := k.Const("m", bs), k.Const("n", bs)
	xs, x, o := k.Const("xs", qs), k.Const("x", k.z), k.Const("o", logic.OptionOf(k.z))
	card, count, num := k.SetCard, k.BagCard, k.Int
	optional := k.Ite(k.IsSome(o), k.SeqLit(k.z, k.Get(o)), k.SeqLit(k.z))
	text := logic.Opaque("string")
	hello, bye := k.Const("hello", text), k.Const("bye", text)
	greetings := k.DictPut(k.DictPut(k.DictEmpty(text, k.z), hello, num(5)), bye, num(3))
	more := k.SetUnion(s, k.SetLit(k.z, x))
	run(t, k.Builder, []obligation{
		{"set-cardinality-fail2", smt.Counterexample, k.Le(card(s), card(k.SetInter(s, u))), nil},
		{"set-cardinality-fail3", smt.Counterexample, k.SetSubset(s, u), []*logic.Term{k.Le(card(s), card(u))}},
		{"set-cardinality-simple1", smt.Holds, k.Eq(card(k.set(1, 2, 3)), num(3)), nil},
		{"set-cardinality-simple1, set and sequence", smt.Holds, k.Eq(card(k.set(1)), k.SeqLen(k.seq(2))), nil},
		{"set-multiplicity-simple1", smt.Holds, k.Le(k.Ite(k.SetHas(s, x), num(1), num(0)), card(s)), nil},
		{"set-convert-simple2", smt.Holds, k.Le(card(k.SeqToSet(xs)), k.SeqLen(xs)), nil},
		{"set-convert, no repetition assumed", smt.Counterexample, k.Eq(card(k.SeqToSet(xs)), k.SeqLen(xs)), nil},
		{"set-range-simple1", smt.Holds, k.Eq(card(k.SetRange(num(1), num(4))), num(3)), nil},
		{"multiset-cardinality-fail3", smt.Counterexample, k.Eq(count(k.BagUnion(k.bag(1, 2), k.bag(2, 3))), num(3)), nil},
		{"multiset-cardinality-fail4", smt.Counterexample, k.BagSubset(m, n), []*logic.Term{k.Le(count(m), count(n))}},
		{"multiset-cardinality-simple1", smt.Holds, k.And(k.Eq(count(k.bag(1, 2, 2)), count(k.bag(2, 2, 3))), k.Not(k.Eq(count(k.bag(1, 2, 2)), card(k.set(1, 2, 2))))), nil},
		{"multiset-convert-simple2", smt.Holds, k.Eq(count(k.SeqToBag(xs)), k.SeqLen(xs)), nil},
		{"multiset-range-simple1", smt.Holds, k.Eq(count(k.SeqToBag(k.SeqRange(num(1), num(4)))), num(3)), nil},
		{"options-simple2, at most one", smt.Holds, k.Le(k.SeqLen(optional), num(1)), nil},
		{"options-simple2, none", smt.Holds, k.Eq(o, k.None(k.z)), []*logic.Term{k.Eq(k.SeqLen(optional), num(0))}},
		{"math-maps-fail1", smt.Holds, k.Eq(card(k.DictKeys(greetings)), num(2)), []*logic.Term{k.Not(k.Eq(hello, bye))}},
		{"math-maps-fail1, the annotated line", smt.Counterexample, k.Not(k.Eq(card(k.DictKeys(greetings)), num(2))), []*logic.Term{k.Not(k.Eq(hello, bye))}},
		{"range_maps1: the measure falls", smt.Holds, k.And(k.Lt(k.Sub(card(u), card(more)), k.Sub(card(u), card(s))), k.Le(num(0), k.Sub(card(u), card(more)))),
			[]*logic.Term{k.SetSubset(s, u), k.SetHas(u, x), k.Not(k.SetHas(s, x))}},
		{"range_maps1: not for an old key", smt.Counterexample, k.Lt(card(s), card(more)), []*logic.Term{k.SetSubset(s, u), k.SetHas(u, x)}},
		{"set-elem", smt.Holds, k.Not(k.Eq(s, k.set())), []*logic.Term{k.Lt(num(0), card(s))}},

		{"included and as large", smt.Holds, k.Eq(s, u), []*logic.Term{k.SetSubset(s, u), k.Le(card(u), card(s))}},
		{"the same for multisets", smt.Holds, k.Eq(m, n), []*logic.Term{k.BagSubset(m, n), k.Le(count(n), count(m))}},
		{"as large as the common part", smt.Holds, k.SetSubset(s, u), []*logic.Term{k.Le(card(s), card(k.SetInter(s, u)))}},
		{"as large as the common part, wrong way", smt.Counterexample, k.SetSubset(u, s), []*logic.Term{k.Le(card(s), card(k.SetInter(s, u)))}},
		{"one element", smt.Holds, k.Eq(s, k.SetLit(k.z, x)), []*logic.Term{k.Eq(card(s), num(1)), k.SetHas(s, x)}},
		{"two elements", smt.Counterexample, k.Eq(s, k.SetLit(k.z, x)), []*logic.Term{k.Eq(card(s), num(2)), k.SetHas(s, x)}},
	})
}

// Sizes of two unknown sets or multisets over the elements 0, 1 and 2 are
// compared with a count over all of them, made here.
func TestSizesAgainstEveryInterpretation(t *testing.T) {
	type pair [2][3]int
	each := func(top int) (out []pair) {
		n := top + 1
		for c := range n * n * n * n * n * n {
			var p pair
			for i := range 6 {
				p[i/3][i%3] = c % n
				c /= n
			}
			out = append(out, p)
		}
		return out
	}
	domain := map[bool][]pair{true: each(1), false: each(2)}
	type part struct {
		term *logic.Term
		eval func(pair) [3]int
	}
	type claim struct {
		term *logic.Term
		eval func(pair) bool
	}
	seen := make(map[smt.Verdict]int)
	for seed := range int64(200) {
		k := newKit()
		r := rand.New(rand.NewSource(seed))
		set := r.Intn(2) == 0
		sort, all := logic.MultisetOf(k.z), k.bag(0, 0, 1, 1, 2, 2)
		size, subset := k.BagCard, k.BagSubset
		ops := []func(x, y *logic.Term) *logic.Term{k.BagUnion, k.BagInter, k.BagMinus}
		if set {
			sort, all = logic.SetOf(k.z), k.set(0, 1, 2)
			size, subset = k.SetCard, k.SetSubset
			ops = []func(x, y *logic.Term) *logic.Term{k.SetUnion, k.SetInter, k.SetMinus}
		}
		names := []part{
			{k.Const("p", sort), func(v pair) [3]int { return v[0] }},
			{k.Const("q", sort), func(v pair) [3]int { return v[1] }},
		}
		pick := func() part {
			x, y := names[r.Intn(2)], names[r.Intn(2)]
			op := r.Intn(5)
			if op > 2 {
				return x
			}
			return part{ops[op](x.term, y.term), func(v pair) [3]int {
				a, b := x.eval(v), y.eval(v)
				for i := range a {
					switch op {
					case 0:
						a[i] += b[i]
						if set {
							a[i] = min(a[i], 1)
						}
					case 1:
						a[i] = min(a[i], b[i])
					default:
						a[i] = max(a[i]-b[i], 0)
					}
				}
				return a
			}}
		}
		sum := func(a [3]int) int { return a[0] + a[1] + a[2] }
		atom := func() claim {
			x, y, c := pick(), pick(), r.Intn(5)-2
			switch r.Intn(4) {
			case 0:
				return claim{subset(x.term, y.term), func(v pair) bool {
					a, b := x.eval(v), y.eval(v)
					return a[0] <= b[0] && a[1] <= b[1] && a[2] <= b[2]
				}}
			case 1:
				return claim{k.Eq(x.term, y.term), func(v pair) bool { return x.eval(v) == y.eval(v) }}
			case 2:
				return claim{k.Eq(k.Scale(big.NewRat(2, 1), size(x.term)), k.Add(size(y.term), k.Int(int64(c)))),
					func(v pair) bool { return 2*sum(x.eval(v)) == sum(y.eval(v))+c }}
			default:
				return claim{k.Le(size(x.term), k.Add(size(y.term), k.Int(int64(c)))),
					func(v pair) bool { return sum(x.eval(v)) <= sum(y.eval(v))+c }}
			}
		}
		first, second, goal := atom(), atom(), atom()
		expect := smt.Holds
		for _, v := range domain[set] {
			if first.eval(v) && second.eval(v) && !goal.eval(v) {
				expect = smt.Counterexample
				break
			}
		}
		a := ask(t, k.Builder, goal.term, subset(names[0].term, all), subset(names[1].term, all), first.term, second.term)
		seen[a.Verdict]++
		if a.Verdict == smt.Unknown {
			t.Logf("seed %d: unknown (%s: %s), want %q", seed, a.Cause, a.Reason, expect)
		} else if a.Verdict != expect {
			t.Errorf("seed %d: got %q, want %q\nassume %s and %s\nprove %s", seed, a.Verdict, expect, first.term, second.term, goal.term)
		}
	}
	if seen[smt.Holds] < 10 || seen[smt.Counterexample] < 10 || seen[smt.Unknown] > 10 {
		t.Errorf("verdicts are one-sided or often unknown: %v", seen)
	}
}
