package smt_test

import (
	"math/big"
	"math/rand"
	"slices"
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
	"github.com/darrenoakey/goproof/solver/smt"
)

// kit shortens terms over integers.
type kit struct {
	*logic.Builder
	z *logic.Sort
}

func newKit() kit { return kit{logic.NewBuilder(), logic.IntSort()} }

func (k kit) ints(vs []int64) []*logic.Term {
	out := make([]*logic.Term, len(vs))
	for i, v := range vs {
		out[i] = k.Int(v)
	}
	return out
}
func (k kit) seq(vs ...int64) *logic.Term { return k.SeqLit(k.z, k.ints(vs)...) }
func (k kit) set(vs ...int64) *logic.Term { return k.SetLit(k.z, k.ints(vs)...) }
func (k kit) bag(vs ...int64) *logic.Term { return k.BagLit(k.z, k.ints(vs)...) }

type obligation struct {
	name   string
	want   smt.Verdict
	prove  *logic.Term
	assume []*logic.Term
}

func run(t *testing.T, b *logic.Builder, all []obligation) {
	t.Helper()
	for _, o := range all {
		want(t, o.name, ask(t, b, o.prove, o.assume...), o.want)
	}
}

// The obligations below are those of upstream's fixtures under
// features/{sequences,sets,multisets,options}, and false variants of them.

func TestSequences(t *testing.T) {
	k := newKit()
	s := logic.SeqOf(k.z)
	xs, ys, zs := k.Const("xs", s), k.Const("ys", s), k.Const("zs", s)
	x, y, n, i, j := k.Const("x", k.z), k.Const("y", k.z), k.Const("n", k.z), k.Const("i", k.z), k.Const("j", k.z)
	r := func(lo, hi int64) *logic.Term { return k.SeqRange(k.Int(lo), k.Int(hi)) }
	take := func(s *logic.Term, n int64) *logic.Term { return k.SeqTake(s, k.Int(n)) }
	drop := func(s *logic.Term, n int64) *logic.Term { return k.SeqDrop(s, k.Int(n)) }
	put := func(s *logic.Term, i, v int64) *logic.Term { return k.SeqUpdate(s, k.Int(i), k.Int(v)) }
	in := k.And(k.Le(k.Int(0), i), k.Lt(i, j), k.Lt(j, k.SeqLen(xs)))
	// Gobra's s[a:b], as upstream's Desugar.scala builds it.
	slice := func(s *logic.Term, a, b int64) *logic.Term { return take(drop(s, a), b-a) }
	run(t, k.Builder, []obligation{
		{"range as literal", smt.Holds, k.Eq(r(1, 4), k.seq(1, 2, 3)), nil},
		{"range has another item", smt.Counterexample, k.Eq(r(1, 4), k.seq(1, 2, 4)), nil},
		{"empty range", smt.Holds, k.Eq(r(4, 1), k.seq()), nil},
		{"ranges join", smt.Holds, k.Eq(k.SeqConcat(r(1, 4), r(4, 8)), r(1, 8)), nil},
		{"order matters", smt.Counterexample, k.Eq(k.seq(1, 2), k.seq(2, 1)), nil},
		{"take and drop", smt.Holds, k.Eq(slice(k.seq(1, 2, 4, 8), 1, 3), k.seq(2, 4)), nil},
		{"a negative start lengthens a slice", smt.Holds, k.Eq(slice(r(0, 3), -1, 2), r(0, 3)), nil},
		{"negative bounds", smt.Holds, k.Eq(slice(r(0, 9), -100, 100), r(0, 9)), nil},
		{"crossed bounds", smt.Holds, k.Eq(slice(r(0, 9), 100, -100), k.seq()), nil},
		{"repeated drop", smt.Holds, k.Eq(drop(drop(drop(r(0, 10), 1), 2), 3), r(6, 10)), nil},
		{"cut and join", smt.Holds, k.Eq(xs, k.SeqConcat(k.SeqTake(xs, n), k.SeqDrop(xs, n))), nil},
		{"join in the wrong order", smt.Counterexample, k.Eq(xs, k.SeqConcat(k.SeqDrop(xs, n), k.SeqTake(xs, n))), nil},
		{"concatenation is associative", smt.Holds, k.Eq(k.SeqConcat(xs, k.SeqConcat(ys, zs)), k.SeqConcat(k.SeqConcat(xs, ys), zs)), nil},
		{"concatenation does not commute", smt.Counterexample, k.Eq(k.SeqConcat(xs, ys), k.SeqConcat(ys, xs)), nil},
		{"updates", smt.Holds, k.Eq(put(put(put(k.seq(2, 3, 4), 0, 10), 1, 11), 2, 12), k.seq(10, 11, 12)), nil},
		{"updates commute", smt.Holds, k.Eq(k.SeqUpdate(k.SeqUpdate(xs, i, x), j, y), k.SeqUpdate(k.SeqUpdate(xs, j, y), i, x)), []*logic.Term{in}},
		{"updates of one place do not", smt.Counterexample, k.Eq(k.SeqUpdate(k.SeqUpdate(xs, i, x), i, y), k.SeqUpdate(k.SeqUpdate(xs, i, y), i, x)), []*logic.Term{in}},
		{"item of a part", smt.Holds, k.SeqHas(xs, x), []*logic.Term{k.SeqHas(drop(xs, 4), x)}},
		{"item of the whole", smt.Counterexample, k.SeqHas(drop(xs, 4), x), []*logic.Term{k.SeqHas(xs, x)}},
		{"in neither part", smt.Holds, k.Not(k.SeqHas(xs, x)), []*logic.Term{k.Not(k.SeqHas(drop(xs, 5), x)), k.Not(k.SeqHas(take(xs, 5), x))}},
		{"last of a range", smt.Holds, k.And(k.SeqHas(k.SeqRange(k.Int(0), n), k.Sub(n, k.Int(1))), k.Not(k.SeqHas(k.SeqRange(k.Int(0), n), n))), []*logic.Term{k.Lt(k.Int(0), n)}},
		{"length of a range", smt.Holds, k.Eq(k.SeqLen(k.SeqRange(x, k.Add(y, k.Int(1)))), k.Add(k.Sub(y, x), k.Int(1))), []*logic.Term{k.Le(x, y)}},
		{"length one, updated", smt.Holds, k.Eq(put(xs, 0, 7), k.seq(7)), []*logic.Term{k.Eq(k.SeqLen(xs), k.Int(1))}},
		{"nested", smt.Holds, k.Eq(k.SeqLen(k.SeqAt(k.SeqLit(s, k.seq(1), k.seq(17, 142)), k.Int(1))), k.Int(2)), nil},
		{"out of range is not a proof", smt.Counterexample, k.Eq(k.SeqAt(xs, k.SeqLen(xs)), k.Int(0)), nil},
	})
}

func TestSetsAndMultisets(t *testing.T) {
	k := newKit()
	ss, bs, qs := logic.SetOf(k.z), logic.MultisetOf(k.z), logic.SeqOf(k.z)
	s, u, v := k.Const("s", ss), k.Const("u", ss), k.Const("v", ss)
	l, m, n := k.Const("l", bs), k.Const("m", bs), k.Const("n", bs)
	xs, ys := k.Const("xs", qs), k.Const("ys", qs)
	x := k.Const("x", k.z)
	xy := k.SeqConcat(xs, ys)
	toBag := k.SeqToBag
	run(t, k.Builder, []obligation{
		{"literals", smt.Holds, k.Eq(k.SetUnion(k.set(1, 2), k.set(3, 2)), k.set(3, 2, 1)), nil},
		{"wrong literal", smt.Counterexample, k.Eq(k.set(1, 2), k.set(2, 3)), nil},
		{"range", smt.Holds, k.Eq(k.SetRange(k.Int(-4), k.Int(-1)), k.set(-4, -3, -2)), nil},
		{"disjoint ranges", smt.Holds, k.Eq(k.SetInter(k.SetRange(k.Int(1), k.Int(10)), k.SetRange(k.Int(11), k.Int(20))), k.set()), nil},
		{"distribution", smt.Holds, k.Eq(k.SetUnion(s, k.SetInter(u, v)), k.SetInter(k.SetUnion(s, u), k.SetUnion(s, v))), nil},
		{"De Morgan", smt.Holds, k.Eq(k.SetMinus(s, k.SetUnion(u, v)), k.SetInter(k.SetMinus(s, u), k.SetMinus(s, v))), nil},
		{"wrong De Morgan", smt.Counterexample, k.Eq(k.SetMinus(s, k.SetInter(u, v)), k.SetInter(k.SetMinus(s, u), k.SetMinus(s, v))), nil},
		{"antisymmetry", smt.Holds, k.Eq(s, u), []*logic.Term{k.SetSubset(s, u), k.SetSubset(u, s)}},
		{"inclusion one way", smt.Counterexample, k.Eq(s, u), []*logic.Term{k.SetSubset(s, u)}},
		{"equal sizes only", smt.Counterexample, k.Eq(s, u), []*logic.Term{k.Eq(k.SetCard(s), k.SetCard(u))}},
		{"an element counts", smt.Holds, k.Le(k.Int(1), k.SetCard(s)), []*logic.Term{k.SetHas(s, x)}},
		{"size zero is empty", smt.Holds, k.Eq(s, k.set()), []*logic.Term{k.Eq(k.SetCard(s), k.Int(0))}},
		{"size three exists", smt.Counterexample, k.SetHas(s, x), []*logic.Term{k.Eq(k.SetCard(s), k.Int(3))}},
		{"repetition does not count", smt.Holds, k.Eq(k.SetCard(k.set(1, 1, 2)), k.Int(2)), nil},
		{"adding an old element", smt.Counterexample, k.Eq(k.SetCard(k.SetUnion(s, k.set(42))), k.Add(k.SetCard(s), k.Int(1))), nil},
		{"adding a new one", smt.Holds, k.Eq(k.SetCard(k.SetUnion(s, k.set(42))), k.Add(k.SetCard(s), k.Int(1))), []*logic.Term{k.Not(k.SetHas(s, k.Int(42)))}},

		{"multiset counts", smt.Counterexample, k.Eq(k.BagUnion(k.bag(1, 2), k.bag(2, 3)), k.bag(1, 2, 3)), nil},
		{"multiset union", smt.Holds, k.Eq(k.BagUnion(k.bag(1, 2), k.bag(2, 3)), k.bag(3, 2, 2, 1)), nil},
		{"multiset difference", smt.Holds, k.Eq(k.BagMinus(k.bag(1, 2, 2), k.bag(2, 3)), k.bag(1, 2)), nil},
		{"multiset intersection", smt.Holds, k.Eq(k.BagInter(k.bag(1, 2, 2), k.bag(2, 3)), k.bag(2)), nil},
		{"doubled is itself", smt.Holds, k.Eq(m, k.bag()), []*logic.Term{k.Eq(k.BagUnion(m, m), m)}},
		{"monotone", smt.Holds, k.BagSubset(k.BagUnion(l, n), k.BagUnion(m, n)), []*logic.Term{k.BagSubset(l, m)}},
		{"not the converse", smt.Counterexample, k.BagSubset(m, l), []*logic.Term{k.BagSubset(l, m)}},
		{"sizes add", smt.Holds, k.Eq(k.BagCard(k.BagUnion(l, m)), k.Add(k.BagCard(l), k.BagCard(m))), nil},

		{"set of a join", smt.Holds, k.Eq(k.SeqToSet(xy), k.SeqToSet(k.SeqConcat(ys, xs))), nil},
		{"set of a doubled sequence", smt.Holds, k.Eq(k.SeqToSet(k.SeqConcat(xs, xs)), k.SeqToSet(xs)), nil},
		{"multiset of a join", smt.Holds, k.Eq(toBag(xy), k.BagUnion(toBag(xs), toBag(ys))), nil},
		{"multiset of a doubled sequence", smt.Counterexample, k.Eq(toBag(k.SeqConcat(xs, xs)), toBag(xs)), nil},
		{"set through multiset", smt.Holds, k.Eq(k.BagToSet(toBag(xs)), k.SeqToSet(xs)), nil},
		{"same items, other order", smt.Counterexample, k.Eq(xs, ys), []*logic.Term{k.Eq(toBag(xs), toBag(ys))}},
		{"multiset of a cut", smt.Holds, k.Eq(toBag(xs), k.BagUnion(toBag(k.SeqTake(xs, x)), toBag(k.SeqDrop(xs, x)))), nil},
		{"count is at most the length", smt.Holds, k.Le(k.BagCount(toBag(xs), x), k.SeqLen(xs)), nil},
	})
}

func TestOptionsArraysAndDictionaries(t *testing.T) {
	k := newKit()
	o := k.Const("o", logic.OptionOf(k.z))
	none := k.None(k.z)
	as, ds := logic.ArrayOf(k.z, k.z), logic.DictOf(k.z, k.z)
	a, c := k.Const("a", as), k.Const("c", as)
	d, f := k.Const("d", ds), k.Const("f", ds)
	x, y, v, w := k.Const("x", k.z), k.Const("y", k.z), k.Const("v", k.z), k.Const("w", k.z)
	differ := k.Not(k.Eq(x, y))
	empty := k.DictEmpty(k.z, k.z)
	run(t, k.Builder, []obligation{
		{"some is not none", smt.Holds, k.Not(k.Eq(k.Some(x), none)), nil},
		{"some is injective", smt.Holds, k.Eq(x, y), []*logic.Term{k.Eq(k.Some(x), k.Some(y))}},
		{"content", smt.Holds, k.Eq(o, k.Some(k.Get(o))), []*logic.Term{k.Not(k.Eq(o, none))}},
		{"no content", smt.Counterexample, k.Eq(o, k.Some(k.Get(o))), nil},
		{"get of none is no proof", smt.Counterexample, k.Eq(k.Get(none), k.Int(12)), nil},
		{"get of none is one value", smt.Holds, k.Eq(k.Get(o), k.Get(none)), []*logic.Term{k.Eq(o, none)}},

		{"read what was written", smt.Holds, k.Eq(k.Select(k.Store(a, x, v), x), v), nil},
		{"read elsewhere", smt.Holds, k.Eq(k.Select(k.Store(a, x, v), y), k.Select(a, y)), []*logic.Term{differ}},
		{"read perhaps there", smt.Counterexample, k.Eq(k.Select(k.Store(a, x, v), y), k.Select(a, y)), nil},
		{"writes commute", smt.Holds, k.Eq(k.Store(k.Store(a, x, v), y, w), k.Store(k.Store(a, y, w), x, v)), []*logic.Term{differ}},
		{"writes to one key do not", smt.Counterexample, k.Eq(k.Store(k.Store(a, x, v), y, w), k.Store(k.Store(a, y, w), x, v)), nil},
		{"constant arrays", smt.Counterexample, k.Eq(a, c), []*logic.Term{k.Eq(a, k.ArrayFill(k.z, k.Int(0))), k.Eq(c, k.Store(a, x, y))}},

		{"written key", smt.Holds, k.And(k.SetHas(k.DictKeys(k.DictPut(d, x, v)), x), k.Eq(k.DictGet(k.DictPut(d, x, v), x), v)), nil},
		{"old key", smt.Holds, k.Eq(k.DictGet(k.DictPut(d, x, v), y), k.DictGet(d, y)), []*logic.Term{differ, k.SetHas(k.DictKeys(d), y)}},
		{"absent key", smt.Counterexample, k.Eq(k.DictGet(k.DictPut(d, x, v), y), k.DictGet(d, y)), []*logic.Term{differ}},
		{"order of puts", smt.Holds, k.Eq(k.DictPut(k.DictPut(empty, x, v), y, w), k.DictPut(k.DictPut(empty, y, w), x, v)), []*logic.Term{differ}},
		{"same keys only", smt.Counterexample, k.Eq(d, f), []*logic.Term{k.Eq(k.DictKeys(d), k.DictKeys(f))}},
		{"size", smt.Holds, k.Eq(k.SetCard(k.DictKeys(k.DictPut(k.DictPut(empty, x, v), y, w))), k.Int(2)), []*logic.Term{differ}},
	})
}

// A list or tally is a random collection term with its meaning over concrete
// values, written here without the module: items in order, or how often each of
// 0, 1 and 2 occurs.
type list struct {
	term *logic.Term
	eval func(input) []int
}

type tally struct {
	term *logic.Term
	eval func(input) [3]int
}

type input struct {
	xs   []int
	m    [3]int
	x, n int
}

func (r random) list(depth int) list {
	b, z := r.b, logic.IntSort()
	if depth == 0 || r.Intn(4) == 0 {
		if r.Intn(3) == 0 {
			x := b.Const("x", z)
			return list{b.SeqLit(z, x, b.Int(1)), func(i input) []int { return []int{i.x, 1} }}
		}
		return list{b.Const("xs", logic.SeqOf(z)), func(i input) []int { return i.xs }}
	}
	s := r.list(depth - 1)
	n := b.Const("n", z)
	clamp := func(i input) int { return min(max(i.n, 0), len(s.eval(i))) }
	switch r.Intn(4) {
	case 0:
		u := r.list(depth - 1)
		return list{b.SeqConcat(s.term, u.term), func(i input) []int { return slices.Concat(s.eval(i), u.eval(i)) }}
	case 1:
		return list{b.SeqTake(s.term, n), func(i input) []int { return s.eval(i)[:clamp(i)] }}
	case 2:
		return list{b.SeqDrop(s.term, n), func(i input) []int { return s.eval(i)[clamp(i):] }}
	default:
		return list{b.SeqUpdate(s.term, n, b.Int(2)), func(i input) []int {
			out := slices.Clone(s.eval(i))
			if i.n >= 0 && i.n < len(out) {
				out[i.n] = 2
			}
			return out
		}}
	}
}

func (r random) tally(depth int, set bool) tally {
	b, z := r.b, logic.IntSort()
	squash := func(t [3]int) [3]int {
		for i := range t {
			t[i] = min(t[i], 1)
		}
		return t
	}
	if depth == 0 || r.Intn(4) == 0 {
		if r.Intn(3) > 0 {
			m := b.Const("m", logic.MultisetOf(z))
			if set {
				return tally{b.BagToSet(m), func(i input) [3]int { return squash(i.m) }}
			}
			return tally{m, func(i input) [3]int { return i.m }}
		}
		s := r.list(1)
		count := func(i input) (out [3]int) {
			for _, x := range s.eval(i) {
				out[x]++
			}
			return out
		}
		if set {
			return tally{b.SeqToSet(s.term), func(i input) [3]int { return squash(count(i)) }}
		}
		return tally{b.SeqToBag(s.term), count}
	}
	p, q := r.tally(depth-1, set), r.tally(depth-1, set)
	op := r.Intn(3)
	var term *logic.Term
	if set {
		term = []func(s, t *logic.Term) *logic.Term{b.SetUnion, b.SetInter, b.SetMinus}[op](p.term, q.term)
	} else {
		term = []func(s, t *logic.Term) *logic.Term{b.BagUnion, b.BagInter, b.BagMinus}[op](p.term, q.term)
	}
	return tally{term, func(i input) [3]int {
		x, y := p.eval(i), q.eval(i)
		for k := range x {
			switch op {
			case 0:
				x[k] += y[k]
			case 1:
				x[k] = min(x[k], y[k])
			default:
				x[k] = max(x[k]-y[k], 0)
			}
		}
		if set {
			return squash(x)
		}
		return x
	}}
}

type collClaim struct {
	term *logic.Term
	eval func(input) bool
}

func (r random) collClaim() collClaim {
	b, x := r.b, r.b.Const("x", logic.IntSort())
	total := func(t [3]int) int { return t[0] + t[1] + t[2] }
	switch r.Intn(7) {
	case 0:
		s, u := r.list(2), r.list(1)
		return collClaim{b.Eq(s.term, u.term), func(i input) bool { return slices.Equal(s.eval(i), u.eval(i)) }}
	case 1:
		s := r.list(2)
		return collClaim{b.SeqHas(s.term, x), func(i input) bool { return slices.Contains(s.eval(i), i.x) }}
	case 2:
		s, u := r.list(2), r.list(1)
		return collClaim{b.Le(b.SeqLen(s.term), b.SeqLen(u.term)), func(i input) bool { return len(s.eval(i)) <= len(u.eval(i)) }}
	case 3:
		s, u := r.tally(1, true), r.tally(1, true)
		return collClaim{b.SetSubset(s.term, u.term), func(i input) bool {
			p, q := s.eval(i), u.eval(i)
			return p[0] <= q[0] && p[1] <= q[1] && p[2] <= q[2]
		}}
	case 4:
		s, u := r.tally(1, false), r.tally(1, false)
		return collClaim{b.Eq(s.term, u.term), func(i input) bool { return s.eval(i) == u.eval(i) }}
	case 5:
		s := r.tally(1, false)
		return collClaim{b.Lt(b.Int(1), b.BagCount(s.term, x)), func(i input) bool { return s.eval(i)[i.x] > 1 }}
	default:
		set := r.Intn(2) == 0
		s := r.tally(1, set)
		size := b.BagCard
		if set {
			size = b.SetCard
		}
		return collClaim{b.Le(size(s.term), b.Int(1)), func(i input) bool { return total(s.eval(i)) <= 1 }}
	}
}

func TestCollectionsAgainstEveryInterpretation(t *testing.T) {
	// The assumptions keep sequences to 2 items and every element in 0..2, so
	// that the inputs listed here are all there are.
	lists := [][]int{{}}
	for i := range 3 {
		lists = append(lists, []int{i}, []int{i, 0}, []int{i, 1}, []int{i, 2})
	}
	var inputs []input
	for _, xs := range lists {
		for m := range 8 {
			for x := range 3 {
				for n := -1; n <= 3; n++ {
					inputs = append(inputs, input{xs, [3]int{m & 1, m >> 1 & 1, m >> 2 * 2}, x, n})
				}
			}
		}
	}
	seen := make(map[smt.Verdict]int)
	for seed := range int64(200) {
		k := newKit()
		b := k.Builder
		r := random{Rand: rand.New(rand.NewSource(seed)), b: b}
		xs, m := b.Const("xs", logic.SeqOf(k.z)), b.Const("m", logic.MultisetOf(k.z))
		x, n := b.Const("x", k.z), b.Const("n", k.z)
		span := func(lo int64, t *logic.Term, hi int64) *logic.Term {
			return b.And(b.Le(b.Int(lo), t), b.Le(t, b.Int(hi)))
		}
		two := b.BagCount(m, b.Int(2))
		assume := []*logic.Term{
			span(0, x, 2), span(-1, n, 3), b.Le(b.SeqLen(xs), b.Int(2)),
			b.SetSubset(b.SeqToSet(xs), k.set(0, 1, 2)), b.SetSubset(b.BagToSet(m), k.set(0, 1, 2)),
			span(0, b.BagCount(m, b.Int(0)), 1), span(0, b.BagCount(m, b.Int(1)), 1),
			b.Eq(two, b.Scale(big.NewRat(2, 1), b.Const("half", k.z))), span(0, two, 2),
		}
		premise, goal := r.collClaim(), r.collClaim()
		expect := smt.Holds
		for _, i := range inputs {
			if premise.eval(i) && !goal.eval(i) {
				expect = smt.Counterexample
				break
			}
		}
		a := ask(t, b, goal.term, append(assume, premise.term)...)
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
