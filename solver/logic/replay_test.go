package logic_test

import (
	"errors"
	"math/big"
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
)

func number(t *testing.T, n int64) logic.Value {
	t.Helper()
	v, err := logic.NumberValue(logic.IntSort(), big.NewRat(n, 1))
	if err != nil {
		t.Fatal(err)
	}
	return v
}

func TestEvalFollowsTheDefinitions(t *testing.T) {
	b, z := logic.NewBuilder(), logic.IntSort()
	n := b.Int
	seq := func(xs ...*logic.Term) *logic.Term { return b.SeqLit(z, xs...) }
	bag := func(xs ...*logic.Term) *logic.Term { return b.BagLit(z, xs...) }
	s := seq(n(5), n(6), n(5))
	i := b.Var("i", z)
	ranged := func(limit int64) *logic.Term {
		return b.Forall([]*logic.Term{i}, nil, b.Implies(b.And(b.Le(n(0), i), b.Lt(i, n(limit))), b.Le(n(5), b.SeqAt(s, i))))
	}
	fill := func(v int64) *logic.Term { return b.ArrayFill(logic.BoolSort(), n(v)) }
	for name, c := range map[string]struct {
		term *logic.Term
		want bool
	}{
		"clamped take":            {b.Eq(b.SeqTake(s, n(-1)), seq()), true},
		"clamped drop":            {b.Eq(b.SeqDrop(s, n(9)), seq()), true},
		"update out of range":     {b.Eq(b.SeqUpdate(s, n(3), n(0)), s), true},
		"order":                   {b.Eq(seq(n(1), n(2)), seq(n(2), n(1))), false},
		"set ignores order":       {b.Eq(b.SetLit(z, n(1), n(2), n(1)), b.SetLit(z, n(2), n(1))), true},
		"multiset keeps counts":   {b.Eq(bag(n(1), n(1)), bag(n(1))), false},
		"count":                   {b.Eq(b.BagCount(b.SeqToBag(s), n(5)), n(2)), true},
		"minus stops at zero":     {b.Eq(b.BagMinus(bag(n(1)), bag(n(1), n(1))), bag()), true},
		"none differs from some":  {b.Eq(b.None(z), b.Some(n(0))), false},
		"put replaces":            {b.Eq(b.DictPut(b.DictPut(b.DictEmpty(z, z), n(1), n(2)), n(1), n(3)), b.DictPut(b.DictEmpty(z, z), n(1), n(3))), true},
		"store of the same value": {b.Eq(b.Store(b.ArrayFill(z, n(0)), n(4), n(0)), b.ArrayFill(z, n(0))), true},
		"all keys of a finite sort": {b.Eq(b.Store(b.Store(fill(1), b.True(), n(2)), b.False(), n(2)),
			fill(2)), true},
		"complete range":       {ranged(3), true},
		"range with a failure": {b.Forall([]*logic.Term{i}, nil, b.Or(b.Lt(i, n(0)), b.Lt(n(2), i), b.Le(n(6), b.SeqAt(s, i)))), false},
	} {
		v, err := logic.NewModel().Eval(c.term)
		if err != nil {
			t.Errorf("%s: %v", name, err)
		} else if got, ok := v.Bool(); !ok || got != c.want {
			t.Errorf("%s: %t, want %t", name, got, c.want)
		}
	}
	if b.Err() != nil {
		t.Fatal(b.Err())
	}
}

func TestReplayRejectsAndAbstains(t *testing.T) {
	b, z := logic.NewBuilder(), logic.IntSort()
	x, i := b.Const("x", z), b.Var("i", z)
	m := logic.NewModel()
	m.Consts["x"] = number(t, 3)
	if err := logic.Replay([]*logic.Term{b.Lt(b.Int(2), x)}, b.Lt(b.Int(3), x), m); err != nil {
		t.Errorf("a true counterexample: %v", err)
	}
	if logic.Replay([]*logic.Term{b.Lt(b.Int(3), x)}, b.False(), m) == nil {
		t.Error("accepted a model of a false assumption")
	}
	if logic.Replay(nil, b.Lt(b.Int(2), x), m) == nil {
		t.Error("accepted a model of a true goal")
	}
	if logic.Replay(nil, b.Le(b.Const("y", z), x), m) == nil {
		t.Error("accepted a model without a value for y")
	}
	open := b.Forall([]*logic.Term{i}, nil, b.Not(b.Eq(i, b.Add(x, b.Int(1)))))
	if err := logic.Replay([]*logic.Term{open}, b.False(), m); !errors.Is(err, logic.ErrUndecided) {
		t.Errorf("an unbounded quantifier: %v", err)
	}
	m.SetWitness(open, []logic.Value{number(t, 7)})
	if logic.Replay(nil, open, m) == nil {
		t.Error("accepted a witness that refutes nothing")
	}
	m.SetWitness(open, []logic.Value{number(t, 4)})
	if err := logic.Replay(nil, open, m); err != nil {
		t.Errorf("a right witness: %v", err)
	}
	if err := logic.Replay(nil, b.Eq(b.Get(b.None(z)), b.Int(1)), m); err != nil || len(m.Unspecified) != 1 {
		t.Errorf("unspecified access: %v, noted %v", err, m.Unspecified)
	}
}

func TestQuantifiersWithoutARange(t *testing.T) {
	b, z := logic.NewBuilder(), logic.IntSort()
	x, i := b.Const("x", z), b.Var("i", z)
	f := b.Func("f", []*logic.Sort{z}, z)
	m := logic.NewModel()
	m.Consts["x"] = number(t, 3)
	fi := b.Le(b.Apply(f, i), b.Int(-1)) // false, but nothing evaluates it for all i
	all := func(body *logic.Term) *logic.Term { return b.Forall([]*logic.Term{i}, nil, body) }
	if v, err := m.Eval(all(b.Or(b.Eq(x, b.Int(3)), fi))); err != nil || v.Key() != "true" {
		t.Errorf("a part that is true for every i: %s, %v", v, err)
	}
	if v, err := m.Eval(all(b.And(b.Eq(x, b.Int(4)), fi))); err != nil || v.Key() != "false" {
		t.Errorf("a part that is false for every i: %s, %v", v, err)
	}
	if _, err := m.Eval(all(b.Or(b.Eq(x, b.Int(4)), fi))); !errors.Is(err, logic.ErrUndecided) {
		t.Errorf("a body that depends on i: %v", err)
	}
	in := func(n int64) *logic.Term { return b.And(b.Le(b.Int(0), i), b.Lt(i, b.Int(n))) }
	at, err := m.Failing(all(b.Implies(in(5), b.Not(b.Eq(i, x)))))
	if err != nil || len(at) != 1 || at[0].Key() != "3" {
		t.Errorf("fails at %v, %v; want 3", at, err)
	}
	if at, err := m.Failing(all(b.Implies(in(3), b.Not(b.Eq(i, x))))); err != nil || at != nil {
		t.Errorf("a true quantifier fails at %v, %v", at, err)
	}
	if b.Err() != nil {
		t.Fatal(b.Err())
	}
}
