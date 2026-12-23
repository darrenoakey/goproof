package smt_test

import (
	"context"
	"math/big"
	"math/rand"
	"strconv"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
	"github.com/darrenoakey/goproof/solver/smt"
)

// trees declares the types of features/adts/simple1.gobra and fields1.gobra.
func trees(k kit) (tree, list *logic.Sort) {
	tree, list = k.Datatype("tree"), k.Datatype("list")
	k.Constructors(tree,
		logic.Constructor{Name: "leaf", Fields: []logic.Field{{Name: "value", Sort: k.z}}},
		logic.Constructor{Name: "node", Fields: []logic.Field{{Name: "left", Sort: tree}, {Name: "right", Sort: tree}}})
	k.Constructors(list,
		logic.Constructor{Name: "Cons", Fields: []logic.Field{{Name: "head", Sort: k.z}, {Name: "tail", Sort: list}}},
		logic.Constructor{Name: "Nil"})
	return tree, list
}

func TestDatatypes(t *testing.T) {
	k := newKit()
	tree, list := trees(k)
	leaf := func(v *logic.Term) *logic.Term { return k.Construct(tree, "leaf", v) }
	node := func(l, r *logic.Term) *logic.Term { return k.Construct(tree, "node", l, r) }
	cons := func(h, l *logic.Term) *logic.Term { return k.Construct(list, "Cons", h, l) }
	value := func(x *logic.Term) *logic.Term { return k.Field(x, "leaf", "value") }
	left := func(x *logic.Term) *logic.Term { return k.Field(x, "node", "left") }
	right := func(x *logic.Term) *logic.Term { return k.Field(x, "node", "right") }
	tail := func(x *logic.Term) *logic.Term { return k.Field(x, "Cons", "tail") }
	x, y, u := k.Const("x", tree), k.Const("y", tree), k.Const("u", tree)
	l, m := k.Const("l", list), k.Const("m", list)
	n, i := k.Const("n", k.z), k.Const("i", k.z)
	isNode := k.Is(x, "node")
	// match x { case node{leaf{5}, _}: 4; case _: 3 }, as simple1.gobra, test2.
	picked := k.And(isNode, k.Is(left(x), "leaf"), k.Eq(value(left(x)), k.Int(5)))
	f := k.Func("f", []*logic.Sort{k.z}, tree)
	v := k.Var("v", list)
	run(t, k.Builder, []obligation{
		{"simple1, test1", smt.Holds, k.And(k.Eq(value(y), k.Int(3)), k.Is(y, "leaf")), []*logic.Term{k.Eq(y, leaf(k.Int(3)))}},
		{"simple1, test2", smt.Holds, k.Le(k.Int(3), k.Ite(picked, k.Int(4), k.Int(3))), nil},
		{"simple1, test2, always 3", smt.Counterexample, k.Eq(k.Int(3), k.Ite(picked, k.Int(4), k.Int(3))), nil},
		{"simple1, test3", smt.Holds, k.Eq(value(left(right(x))), k.Int(4)),
			[]*logic.Term{k.Eq(x, node(leaf(k.Int(3)), node(leaf(k.Int(4)), leaf(k.Int(5)))))}},
		{"every value has a constructor", smt.Holds, k.Or(isNode, k.Is(x, "leaf")), nil},
		{"but not always one", smt.Counterexample, isNode, nil},
		{"constructors differ", smt.Holds, k.Not(k.Eq(x, y)), []*logic.Term{isNode, k.Is(y, "leaf")}},
		{"constructors are injective", smt.Holds, k.Eq(n, i), []*logic.Term{k.Eq(x, leaf(n)), k.Eq(x, leaf(i))}},
		{"through functions", smt.Holds, k.False(), []*logic.Term{k.Eq(k.Apply(f, n), leaf(n)), k.Eq(k.Apply(f, i), node(x, y)), k.Eq(n, i)}},
		{"a value is its parts", smt.Holds, k.Eq(x, node(left(x), right(x))), []*logic.Term{isNode}},
		{"if it has them", smt.Counterexample, k.Eq(x, node(left(x), right(x))), nil},
		{"equal parts", smt.Holds, k.Eq(x, y), []*logic.Term{isNode, k.Is(y, "node"), k.Eq(left(x), left(y)), k.Eq(right(x), right(y))}},
		{"one equal part", smt.Counterexample, k.Eq(x, y), []*logic.Term{isNode, k.Is(y, "node"), k.Eq(left(x), left(y))}},
		{"a field of another constructor is no proof", smt.Counterexample, k.Eq(value(x), k.Int(0)), []*logic.Term{isNode}},
		{"no value contains itself", smt.Holds, k.Not(k.Eq(x, node(x, y))), nil},
		{"nor at a distance", smt.Holds, k.False(), []*logic.Term{k.Eq(x, node(y, u)), isNode, k.Is(y, "node"), k.Eq(right(y), x)}},
		{"a part may be equal to another", smt.Counterexample, k.Not(k.Eq(x, node(y, y))), nil},
		{"the tail ranks lower", smt.Holds, k.And(k.Lt(k.Rank(tail(l)), k.Rank(l)), k.Le(k.Int(0), k.Rank(tail(l)))), []*logic.Term{k.Is(l, "Cons")}},
		{"by a pattern", smt.Holds, k.Lt(k.Rank(m), k.Rank(l)), []*logic.Term{k.Eq(l, cons(n, m))}},
		{"another list need not", smt.Counterexample, k.Lt(k.Rank(m), k.Rank(l)), []*logic.Term{k.Is(l, "Cons")}},
		{"some list is empty", smt.Holds, k.Exists([]*logic.Term{v}, nil, k.Is(v, "Nil")), nil},
		{"not every list is", smt.Counterexample, k.Forall([]*logic.Term{v}, nil, k.Is(v, "Nil")), nil},
		{"in a sequence", smt.Holds, k.Eq(value(k.SeqAt(k.SeqLit(tree, x, leaf(n)), k.Int(1))), n), nil},
	})
}

func TestDatatypesWithoutValuesAreRefused(t *testing.T) {
	k := newKit()
	s := k.Datatype("endless")
	k.Constructors(s, logic.Constructor{Name: "more", Fields: []logic.Field{{Name: "rest", Sort: s}}})
	if a := smt.Check(context.Background(), k.Builder, smt.Query{Prove: k.False()}, smt.DefaultLimits()); a.Verdict != smt.Unknown || a.Cause != smt.CauseInput {
		t.Errorf("a type without a value gave %+v", a)
	}
	k = newKit()
	k.Datatype("undeclared")
	if k.Complete() == nil {
		t.Error("a type without constructors is complete")
	}
}

// Lists of 0 and 1 are Go strings here; the assumptions list all up to length
// 2, so that the loop below sees every interpretation.
func TestDatatypesAgainstEveryInterpretation(t *testing.T) {
	all := []string{"", "0", "1", "00", "01", "10", "11"}
	type claim struct {
		term *logic.Term
		eval func(x, y string, n int) bool
	}
	seen := make(map[smt.Verdict]int)
	for seed := range int64(200) {
		k := newKit()
		r := rand.New(rand.NewSource(seed))
		_, list := trees(k)
		x, y, n := k.Const("x", list), k.Const("y", list), k.Const("n", k.z)
		var literal func(s string) *logic.Term
		literal = func(s string) *logic.Term {
			if s == "" {
				return k.Construct(list, "Nil")
			}
			return k.Construct(list, "Cons", k.Int(int64(s[0]-'0')), literal(s[1:]))
		}
		oneOf := func(x *logic.Term) *logic.Term {
			var eqs []*logic.Term
			for _, s := range all {
				eqs = append(eqs, k.Eq(x, literal(s)))
			}
			return k.Or(eqs...)
		}
		pick := func() claim {
			a, b, c := x, y, all[r.Intn(len(all))]
			swap := r.Intn(2) == 0
			if swap {
				a, b = y, x
			}
			order := func(x, y string) (string, string) {
				if swap {
					return y, x
				}
				return x, y
			}
			isCons := k.Is(a, "Cons")
			switch r.Intn(6) {
			case 0:
				return claim{k.Eq(a, b), func(x, y string, _ int) bool { return x == y }}
			case 1:
				return claim{k.Eq(a, literal(c)), func(x, y string, _ int) bool { p, _ := order(x, y); return p == c }}
			case 2:
				return claim{isCons, func(x, y string, _ int) bool { p, _ := order(x, y); return p != "" }}
			case 3:
				return claim{k.And(isCons, k.Eq(k.Field(a, "Cons", "head"), n)), func(x, y string, n int) bool {
					p, _ := order(x, y)
					return p != "" && p[:1] == strconv.Itoa(n)
				}}
			case 4:
				return claim{k.And(isCons, k.Eq(k.Field(a, "Cons", "tail"), b)), func(x, y string, _ int) bool {
					p, q := order(x, y)
					return p != "" && p[1:] == q
				}}
			default:
				return claim{k.Eq(a, k.Construct(list, "Cons", n, b)), func(x, y string, n int) bool {
					p, q := order(x, y)
					return p == strconv.Itoa(n)+q
				}}
			}
		}
		p, q, g := pick(), pick(), pick()
		premise, goal := k.Or(p.term, k.Not(q.term)), k.Implies(q.term, g.term)
		expect := smt.Holds
		for _, a := range all {
			for _, b := range all {
				for n := range 2 {
					if (p.eval(a, b, n) || !q.eval(a, b, n)) && q.eval(a, b, n) && !g.eval(a, b, n) {
						expect = smt.Counterexample
					}
				}
			}
		}
		a := ask(t, k.Builder, goal, oneOf(x), oneOf(y), k.Le(k.Int(0), n), k.Le(n, k.Int(1)), premise)
		seen[a.Verdict]++
		if a.Verdict != expect {
			t.Errorf("seed %d: got %q (%s: %s), want %q\nassume %s\nprove %s", seed, a.Verdict, a.Cause, a.Reason, expect, premise, goal)
		}
		if a.Model != nil && !strings.Contains(a.Model.Consts["x"].Key(), "\"") {
			t.Errorf("seed %d: x is %s, no list", seed, a.Model.Consts["x"])
		}
	}
	if seen[smt.Holds] < 10 || seen[smt.Counterexample] < 10 {
		t.Errorf("the random queries are one-sided: %v", seen)
	}
}

// A model may rank values as it likes, but never below a part.
func TestRanksOfAModel(t *testing.T) {
	k := newKit()
	_, list := trees(k)
	l, n := k.Const("l", list), k.Const("n", k.z)
	want(t, "a rank can be large", ask(t, k.Builder, k.Not(k.Eq(k.Rank(l), k.Int(40)))), smt.Counterexample)
	want(t, "but not zero above a part", ask(t, k.Builder, k.Lt(k.Int(0), k.Rank(l)), k.Is(l, "Cons")), smt.Holds)
	want(t, "and nothing says how large", ask(t, k.Builder, k.Eq(k.Rank(k.Construct(list, "Nil")), k.Int(0))), smt.Counterexample)

	zero, err := logic.NumberValue(k.z, new(big.Rat))
	if err != nil {
		t.Fatal(err)
	}
	m := logic.NewModel()
	m.Consts["n"] = zero
	one := logic.DataValue(list, "Cons", []logic.Value{zero, logic.DataValue(list, "Nil", nil)})
	m.Consts["l"] = one
	if v, err := m.Eval(k.Rank(l)); err != nil || v.Key() != "1" {
		t.Errorf("the least rank is %s, %v", v, err)
	}
	m.Partial[logic.AccessKey(k.Rank(l), one)] = zero
	if _, err := m.Eval(k.Eq(k.Rank(l), n)); err == nil {
		t.Error("a list was ranked as low as its tail")
	}
}
