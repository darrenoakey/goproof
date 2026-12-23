package front

import (
	"go/ast"
	"go/token"
	"math/big"
	"slices"
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
)

func termRun() *jumpRun {
	return &jumpRun{jumpLane: &jumpLane{}, quotient: map[string]sliceInt{}, meaning: map[string]sliceBool{}}
}

func TestLinearFormsHaveExactTerms(t *testing.T) {
	r := termRun()
	b := r.logic()
	x, y := sliceAtom("x"), sliceAtom("y")
	tx, ty := b.Const("x", logic.IntSort()), b.Const("y", logic.IntSort())
	if got, want := r.intTerm(x.plus(y, -3).add(5)), b.Add(tx, b.Scale(big.NewRat(-3, 1), ty), b.Int(5)); got != want {
		t.Errorf("x - 3y + 5 is %s, want %s", got, want)
	}
	for _, c := range []struct {
		name string
		got  sliceBool
		want *logic.Term
	}{
		{"x < y", sliceRel("lt", x, y), b.Lt(tx, ty)},
		{"x >= y", sliceRel("ge", x, y), b.Le(ty, tx)},
		{"x == y", sliceRel("eq", x, y), b.Eq(b.Sub(tx, ty), b.Int(0))},
		{"not x <= y", sliceNot(sliceRel("le", x, y)), b.Lt(ty, tx)},
	} {
		if got := r.boolTerm(c.got); got != c.want {
			t.Errorf("%s is %s, want %s", c.name, got, c.want)
		}
	}
	if r.err != nil || b.Err() != nil {
		t.Fatal(r.err, b.Err())
	}
}

// A name has one value, and none after one of no known form.
func TestAVariableHasOneValue(t *testing.T) {
	s := jumpState{}.with("x", sliceNum(1)).with("y", sliceNum(2)).with("x", sliceTrue)
	if _, stale := s.ints["x"]; stale || s.bools["x"].op != "true" {
		t.Errorf("x kept its integer: %+v", s)
	}
	s = s.with("x", nil)
	if _, stale := s.bools["x"]; stale {
		t.Errorf("x kept its Boolean: %+v", s)
	}
	if n, ok := s.ints["y"].known(); !ok || n != 2 {
		t.Errorf("y changed: %+v", s)
	}
}

// A term is never lost in a negation, a conjunction or a query, and never decided by
// the linear procedure.
func TestTermsSurviveInConditions(t *testing.T) {
	r := termRun()
	b := r.logic()
	set := logic.SetOf(logic.IntSort())
	s, u := b.Const("s", set), b.Const("u", set)
	in, other := termBool(b.SetHas(s, b.Int(1))), termBool(b.SetHas(u, b.Int(1)))
	if not := sliceNot(in); not.op == "true" || not.op == "false" || r.boolTerm(not) != b.Not(in.term) || r.boolTerm(sliceNot(not)) != in.term {
		t.Errorf("negation of a term is wrong: %+v", not)
	}
	if r.boolTerm(sliceAll(in, other)) != b.And(in.term, other.term) {
		t.Error("a conjunction lost a term")
	}
	if _, err := sliceQuery([]sliceBool{in}); err == nil {
		t.Error("the linear procedure accepted a term")
	}
	size := r.termInt(b.SetCard(s))
	if again := r.termInt(b.SetCard(s)); again.String() != size.String() {
		t.Error("one term has two names")
	}
	q, terms, err := r.query([]sliceBool{in}, sliceRel("ge", size, sliceNum(1)))
	if err != nil || terms == nil || len(q.Assumptions) != 0 {
		t.Fatalf("got %+v, %+v, %v; want a query over terms", q, terms, err)
	}
	if len(terms.Assume) != 2 || terms.Assume[0] != in.term || terms.Assume[1] != b.Eq(r.intTerm(size), b.SetCard(s)) {
		t.Errorf("assumed %v; want the fact and what the name of the size means", terms.Assume)
	}
	if terms.Prove != b.Le(b.Int(1), r.intTerm(size)) {
		t.Errorf("goal is %s", terms.Prove)
	}
	if q, terms, err := r.query(nil, sliceRel("ge", sliceAtom("n"), sliceNum(1))); err != nil || terms != nil || len(q.Assumptions) != 1 {
		t.Errorf("a linear goal became %+v, %+v, %v", q, terms, err)
	}
}

// The points of a refute statement carry its number, and nothing after it does.
// One that was not declared stops the run.
func TestRefuteMarksItsPoints(t *testing.T) {
	r := termRun()
	at := token.Position{Filename: "f.gobra", Line: 3}
	r.refutes = []RefuteSite{{Position: at}}
	s := jumpState{}.with("b", sliceRel("eq", sliceAtom("b"), sliceNum(1)))
	q := jumpClause{kind: "refute", pos: at, parts: []ast.Expr{ast.NewIdent("b")}}
	r.refute(q, s)
	q.kind = "assert"
	r.demand(q, nil, s, "assertion")
	if r.err != nil || len(r.points) != 2 || r.points[0].Refute != 1 || r.points[1].Refute != 0 {
		t.Fatalf("got %+v, %v; want a marked point and a plain one", r.points, r.err)
	}
	q.pos.Line = 4
	if r.refute(q, s); r.err == nil {
		t.Error("an undeclared refute statement was accepted")
	}
	// Only a failure of the assertion itself counts for the statement.
	for reason, counts := range map[string]bool{
		"assertion": true, failure("assertion", "permission_error"): true,
		failure("precondition_error", "assertion_error"): false, "package call precondition": false,
	} {
		r := termRun()
		r.refuting = 1
		if r.check(s, s.bools["b"], reason, at); (r.err == nil) != counts || (len(r.points) == 1) != counts {
			t.Errorf("%s: %d points, %v; counts: %v", reason, len(r.points), r.err, counts)
		}
	}
}

// What defines a constant joins the queries that mention it and no others. A fact
// that always holds joins every query over terms, and no linear one.
func TestDefinitionsJoinTheirQueries(t *testing.T) {
	r := termRun()
	b := r.logic()
	x, v := b.Const("x", logic.RatSort()), b.Fresh("v", logic.RatSort())
	means, positive := b.Eq(v, x), b.Lt(b.Rat(new(big.Rat)), x)
	r.define(v, means)
	r.always(positive, positive, b.True())
	for _, c := range []struct {
		name string
		goal *logic.Term
		want []*logic.Term
	}{
		{"mentions v", b.Le(v, x), []*logic.Term{positive, means}},
		{"does not", b.Le(x, b.Rat(big.NewRat(1, 1))), []*logic.Term{positive}},
	} {
		_, terms, err := r.query(nil, termBool(c.goal))
		if err != nil || terms == nil || terms.Prove != c.goal || len(terms.Assume) != len(c.want) {
			t.Fatalf("%s: got %+v, %v; want %d facts", c.name, terms, err, len(c.want))
		}
		for _, w := range c.want {
			if !slices.Contains(terms.Assume, w) {
				t.Errorf("%s: %s is missing from %v", c.name, w, terms.Assume)
			}
		}
	}
	if q, terms, err := r.query(nil, sliceRel("ge", sliceAtom("n"), sliceNum(1))); err != nil || terms != nil || len(q.Assumptions) != 1 {
		t.Errorf("a linear goal became %+v, %+v, %v", q, terms, err)
	}
	if r.define(x, positive); r.err == nil {
		t.Error("a constant of the program was defined")
	}
}

// A query is partial if it mentions an incomplete function, also through the
// definition of a name, and no other query is.
func TestIncompleteFunctionsMarkTheirQueries(t *testing.T) {
	r := termRun()
	b := r.logic()
	in := []*logic.Sort{logic.IntSort()}
	known, open := b.Func("known", in, logic.IntSort()), b.Func("open", in, logic.IntSort())
	r.incomplete("open")
	one := b.Int(1)
	named := r.termInt(b.Apply(open, one)) // a name defined as open(1)
	for _, c := range []struct {
		name string
		goal sliceBool
		want bool
	}{
		{"known", termBool(b.Eq(b.Apply(known, one), one)), false},
		{"open", termBool(b.Eq(b.Apply(open, one), one)), true},
		{"within a conjunction", sliceAll(sliceRel("eq", sliceAtom("n"), sliceNum(1)), termBool(b.Eq(b.Apply(open, one), one))), true},
		{"by a name", sliceRel("eq", named, sliceNum(1)), true},
	} {
		_, terms, err := r.query(nil, c.goal)
		if err != nil || terms == nil || terms.Partial != c.want {
			t.Errorf("%s: got %+v, %v; want partial %v", c.name, terms, err, c.want)
		}
	}
}
