package smt_test

import (
	"context"
	"math/big"
	"math/rand"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
	"github.com/darrenoakey/goproof/solver/smt"
)

// None of these quantifiers has a trigger. They are the forms of
// features/quantifiers, features/slices and the examples, over sequences.
func TestInferredTriggers(t *testing.T) {
	k := newKit()
	s := logic.SeqOf(k.z)
	xs, ys := k.Const("xs", s), k.Const("ys", s)
	i, a, b := k.Var("i", k.z), k.Var("a", k.z), k.Var("b", k.z)
	n, m, o := k.Const("n", k.z), k.Const("m", k.z), k.Const("o", logic.OptionOf(k.z))
	num, at := k.Int, k.SeqAt
	size := k.SeqLen(xs)
	next := func(t *logic.Term) *logic.Term { return k.Add(t, num(1)) }
	below := func(lo, i, hi *logic.Term) *logic.Term { return k.And(k.Le(lo, i), k.Lt(i, hi)) }
	all := func(body *logic.Term, vars ...*logic.Term) *logic.Term { return k.Forall(vars, nil, body) }
	some := func(body *logic.Term, vars ...*logic.Term) *logic.Term { return k.Exists(vars, nil, body) }
	parent := k.Func("parent", []*logic.Sort{k.z}, k.z)
	up := func(i *logic.Term) *logic.Term { return k.Apply(parent, i) }
	ref := logic.Opaque("Ref")
	q, p, r := k.Var("q", ref), k.Const("p", ref), k.Const("r", ref)
	good := k.Func("good", []*logic.Sort{ref}, logic.BoolSort())

	copied := func(hi *logic.Term) *logic.Term {
		return all(k.Implies(below(num(0), i, hi), k.Eq(at(ys, i), at(xs, i))), i)
	}
	ordered := all(k.Implies(k.And(k.Le(num(0), i), k.Lt(next(i), size)), k.Lt(at(xs, i), at(xs, next(i)))), i)
	sorted := all(k.Implies(k.And(k.Le(num(0), a), k.Lt(a, b), k.Lt(b, size)), k.Lt(at(xs, a), at(xs, b))), a, b)
	heap := all(k.Implies(k.And(k.Lt(num(0), i), k.Lt(i, size)), k.Le(at(xs, i), at(xs, up(i)))), i)
	inside := []*logic.Term{k.Le(num(0), n), k.Lt(n, m), k.Lt(m, size)}

	run(t, k.Builder, []obligation{
		{"copy: step", smt.Holds, copied(next(n)), []*logic.Term{copied(n), k.Eq(at(ys, n), at(xs, n))}},
		{"copy: step without the assignment", smt.Counterexample, copied(next(n)), []*logic.Term{copied(n), k.Le(num(0), n), k.Lt(n, num(3))}},
		{"neighbours", smt.Holds, k.Lt(at(xs, num(0)), at(xs, num(2))), []*logic.Term{ordered, k.Lt(num(2), size)}},
		{"neighbours give no more", smt.Counterexample, k.Lt(next(at(xs, num(0))), at(xs, num(1))), []*logic.Term{ordered, k.Eq(size, num(3))}},
		{"pairs", smt.Holds, k.Lt(at(xs, n), at(xs, m)), append([]*logic.Term{sorted}, inside...)},
		{"pairs, other way", smt.Counterexample, k.Lt(at(xs, m), at(xs, n)), append([]*logic.Term{sorted, k.Le(size, num(4))}, inside...)},
		{"pairs give neighbours", smt.Holds, ordered, []*logic.Term{sorted}},
		{"heap", smt.Holds, k.Le(at(xs, m), at(xs, up(m))), append([]*logic.Term{heap}, inside...)},
		{"five is found", smt.Holds, some(k.And(below(num(0), i, size), k.Eq(at(xs, i), num(5))), i), []*logic.Term{below(num(0), n, size), k.Eq(at(xs, n), num(5))}},
		{"five is not there", smt.Counterexample, some(k.And(below(num(0), i, size), k.Eq(at(xs, i), num(5))), i), []*logic.Term{k.Le(size, num(2))}},
		{"content of an option", smt.Holds, some(k.Eq(o, k.Some(i)), i), []*logic.Term{k.Not(k.Eq(o, k.None(k.z)))}},

		{"only comparisons", smt.Holds, k.Lt(n, m), []*logic.Term{all(k.Implies(below(n, i, m), k.Lt(n, m)), i), k.Not(k.Eq(n, m)), k.Le(n, m)}},
		{"a number between", smt.Holds, some(below(n, i, m), i), []*logic.Term{k.Lt(n, m)}},
		{"a number between equals", smt.Counterexample, some(below(n, i, m), i), []*logic.Term{k.Le(n, m)}},
		{"i == 3 ==> i == n", smt.Holds, k.Eq(n, num(3)), []*logic.Term{all(k.Implies(k.Eq(i, num(3)), k.Eq(i, n)), i)}},
		{"q == p ==> q == r", smt.Holds, k.Eq(p, r), []*logic.Term{all(k.Implies(k.Eq(q, p), k.Eq(q, r)), q)}},
		{"by reference", smt.Holds, k.Apply(good, r), []*logic.Term{all(k.Implies(k.Not(k.Eq(q, p)), k.Apply(good, q)), q), k.Not(k.Eq(r, p))}},
	})

	// A quantifier over all references is not replayable, so this stays open.
	open := ask(t, k.Builder, k.Apply(good, p), all(k.Implies(k.Not(k.Eq(q, p)), k.Apply(good, q)), q))
	if open.Verdict != smt.Unknown || open.Cause != smt.CauseIncomplete {
		t.Errorf("a quantifier over references: %+v", open)
	}
	// Nothing in this body names a term that i could be.
	j := k.Var("j", k.z)
	two, three := big.NewRat(2, 1), big.NewRat(3, 1)
	idle := ask(t, k.Builder, k.False(), all(k.Not(k.Eq(k.Scale(two, i), next(k.Scale(three, j)))), i, j))
	if idle.Verdict != smt.Unknown || !strings.Contains(idle.Reason, "quantifier over i") {
		t.Errorf("a quantifier without instances: %+v", idle)
	}
}

func TestGivenTriggersAreNotExtended(t *testing.T) {
	k := newKit()
	i := k.Var("i", k.z)
	f, g := k.Func("f", []*logic.Sort{k.z}, k.z), k.Func("g", []*logic.Sort{k.z}, k.z)
	body := k.Lt(k.Int(0), k.Apply(f, i))
	goal := k.Lt(k.Int(0), k.Apply(f, k.Int(3)))
	want(t, "inferred", ask(t, k.Builder, goal, k.Forall([]*logic.Term{i}, nil, body)), smt.Holds)
	given := k.Forall([]*logic.Term{i}, [][]*logic.Term{{k.Apply(g, i)}}, body)
	want(t, "a trigger which does not match", ask(t, k.Builder, goal, given), smt.Unknown)
	limits := smt.DefaultLimits()
	limits.Instances = 1
	pairs := k.Forall([]*logic.Term{i}, nil, k.Lt(k.Apply(f, i), k.Apply(f, k.Add(i, k.Int(1)))))
	a := smt.Check(context.Background(), k.Builder, smt.Query{Assume: []*logic.Term{pairs}, Prove: goal}, limits)
	if a.Verdict != smt.Unknown || a.Cause != smt.CauseLimit || a.Reason != "Limits.Instances" {
		t.Errorf("out of instances: %+v", a)
	}
}

// Random bounded quantifiers over a sequence of at most 3 items in 0..2 are
// compared with loops over every such sequence.
func TestQuantifiersAgainstEveryInterpretation(t *testing.T) {
	var lists [][]int
	for n := range 4 {
		total := 1
		for range n {
			total *= 3
		}
		for c := range total {
			xs := make([]int, n)
			for i := range xs {
				xs[i] = c % 3
				c /= 3
			}
			lists = append(lists, xs)
		}
	}
	type claim struct {
		term *logic.Term
		eval func(xs []int, n int) bool
	}
	seen := make(map[smt.Verdict]int)
	for seed := range int64(200) {
		k := newKit()
		r := rand.New(rand.NewSource(seed))
		xs, n := k.Const("xs", logic.SeqOf(k.z)), k.Const("n", k.z)
		i, j := k.Var("i", k.z), k.Var("j", k.z)
		size, zero := k.SeqLen(xs), k.Int(0)
		compare := []func(x, y *logic.Term) *logic.Term{k.Le, k.Lt, k.Eq}
		meaning := []func(x, y int) bool{
			func(x, y int) bool { return x <= y },
			func(x, y int) bool { return x < y },
			func(x, y int) bool { return x == y },
		}
		pick := func() claim {
			op, c := r.Intn(3), r.Intn(3)
			is := meaning[op]
			switch r.Intn(4) {
			case 0: // every item against a number
				return claim{k.Forall([]*logic.Term{i}, nil, k.Implies(k.And(k.Le(zero, i), k.Lt(i, size)), compare[op](k.SeqAt(xs, i), k.Int(int64(c))))),
					func(xs []int, _ int) bool {
						for _, x := range xs {
							if !is(x, c) {
								return false
							}
						}
						return true
					}}
			case 1: // neighbours
				next := k.Add(i, k.Int(1))
				return claim{k.Forall([]*logic.Term{i}, nil, k.Implies(k.And(k.Le(zero, i), k.Lt(next, size)), compare[op](k.SeqAt(xs, i), k.SeqAt(xs, next)))),
					func(xs []int, _ int) bool {
						for i := range xs {
							if i+1 < len(xs) && !is(xs[i], xs[i+1]) {
								return false
							}
						}
						return true
					}}
			case 2: // pairs
				return claim{k.Forall([]*logic.Term{i, j}, nil, k.Implies(k.And(k.Le(zero, i), k.Lt(i, j), k.Lt(j, size)), compare[op](k.SeqAt(xs, i), k.SeqAt(xs, j)))),
					func(xs []int, _ int) bool {
						for i := range xs {
							for j := i + 1; j < len(xs); j++ {
								if !is(xs[i], xs[j]) {
									return false
								}
							}
						}
						return true
					}}
			default: // some item against n
				return claim{k.Exists([]*logic.Term{i}, nil, k.And(k.Le(zero, i), k.Lt(i, size), compare[op](k.SeqAt(xs, i), n))),
					func(xs []int, n int) bool {
						for _, x := range xs {
							if is(x, n) {
								return true
							}
						}
						return false
					}}
			}
		}
		premise, goal := pick(), pick()
		if r.Intn(4) == 0 {
			inner := goal
			goal = claim{k.Not(inner.term), func(xs []int, n int) bool { return !inner.eval(xs, n) }}
		}
		expect := smt.Holds
		for _, xs := range lists {
			for n := range 3 {
				if premise.eval(xs, n) && !goal.eval(xs, n) {
					expect = smt.Counterexample
				}
			}
		}
		a := ask(t, k.Builder, goal.term, premise.term,
			k.Le(size, k.Int(3)), k.SetSubset(k.SeqToSet(xs), k.set(0, 1, 2)), k.Le(zero, n), k.Le(n, k.Int(2)))
		seen[a.Verdict]++
		if a.Verdict == smt.Unknown {
			t.Logf("seed %d: unknown (%s: %s), want %q", seed, a.Cause, a.Reason, expect)
		} else if a.Verdict != expect {
			t.Errorf("seed %d: got %q, want %q\nassume %s\nprove %s", seed, a.Verdict, expect, premise.term, goal.term)
		}
	}
	if seen[smt.Holds] < 10 || seen[smt.Counterexample] < 10 || seen[smt.Unknown] > 10 {
		t.Errorf("verdicts are one-sided or often unknown: %v", seen)
	}
}

// Finding F24: matching went into a quantifier within a trigger, met its bound
// variable, and left the builder with an error for every later query.
func TestQuantifierWithinATrigger(t *testing.T) {
	k := newKit()
	i, j := k.Var("i", k.z), k.Var("j", k.z)
	g := k.Func("g", []*logic.Sort{logic.BoolSort()}, k.z)
	h := k.Func("h", []*logic.Sort{k.z, k.z}, k.z)
	inner := func(i *logic.Term) *logic.Term {
		return k.Apply(g, k.Forall([]*logic.Term{j}, nil, k.Le(k.Apply(h, i, j), k.Int(0))))
	}
	positive := k.Forall([]*logic.Term{i}, [][]*logic.Term{{inner(i)}}, k.Lt(k.Int(0), inner(i)))
	a := ask(t, k.Builder, k.Lt(k.Int(0), inner(k.Int(3))), positive)
	want(t, "no instance is found", a, smt.Unknown)
	if a.Cause == smt.CauseInternal || a.Cause == smt.CauseInput {
		t.Errorf("matching broke the query: %s: %s", a.Cause, a.Reason)
	}
	want(t, "the builder still serves other queries", ask(t, k.Builder, k.True()), smt.Holds)
}
