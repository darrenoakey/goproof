package front

import (
	"go/ast"
	"go/token"
	"math/big"
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
)

// With constant amounts and equal or different constant arguments, the Builder
// decides every comparison, so these rows need no solver.
func TestAbsStoreConstantAmounts(t *testing.T) {
	b := logic.NewBuilder()
	amount := func(n, d int64) *logic.Term { return b.Rat(big.NewRat(n, d)) }
	one, two := []*logic.Term{b.Int(1)}, []*logic.Term{b.Int(2)}
	chunk := func(pred string, args []*logic.Term, p *logic.Term) absChunk {
		return absChunk{pred: pred, args: args, amount: p, snap: b.Fresh("snapshot", absSnapshot)}
	}
	var s absStore
	for _, c := range []absChunk{chunk("P", one, amount(1, 1)), chunk("P", one, amount(1, 1)), chunk("P", two, amount(1, 2)), chunk("Q", one, amount(1, 3)), chunk("Q", two, amount(0, 1))} {
		s, _ = s.gain(b, c)
	}
	want := func(s absStore, pred string, args []*logic.Term, n, d int64) {
		t.Helper()
		if got := s.held(b, pred, args); got != amount(n, d) {
			t.Errorf("%s%v: held %v, want %d/%d", pred, args, got, n, d)
		}
	}
	want(s, "P", one, 2, 1) // instances have no upper bound
	want(s, "P", two, 1, 2)
	want(s, "Q", one, 1, 3)
	want(s, "Q", two, 0, 1)

	before := s.key()
	less := s.take(b, "P", one, amount(3, 2))
	want(less, "P", one, 1, 2)
	want(less, "P", two, 1, 2)
	want(less, "Q", one, 1, 3)
	want(less.take(b, "P", one, amount(1, 2)), "P", one, 0, 1)
	if s.key() != before || less.key() == before {
		t.Error("take must leave its receiver alone and give a store with another key")
	}
	if err := b.Err(); err != nil {
		t.Fatal(err)
	}
}

// P(x) and P(y) may be one instance, so neither may be missing from what is
// held of the other, and their bodies agree if they are.
func TestAbsStoreArgumentsThatMayBeEqual(t *testing.T) {
	b := logic.NewBuilder()
	x, y := []*logic.Term{b.Const("x", logic.IntSort())}, []*logic.Term{b.Const("y", logic.IntSort())}
	full := b.Rat(big.NewRat(1, 1))
	p := absChunk{pred: "P", args: x, amount: full, snap: b.Fresh("snapshot", absSnapshot)}
	q := absChunk{pred: "P", args: y, amount: full, snap: b.Fresh("snapshot", absSnapshot)}
	s, facts := absStore{}.gain(b, p)
	if len(facts) != 0 {
		t.Fatalf("one chunk needs no facts, got %v", facts)
	}
	same := b.Eq(x[0], y[0])
	if got, want := s.held(b, "P", y), b.Ite(same, full, absZero(b)); got != want {
		t.Errorf("held of P(y) is %v, want %v", got, want)
	}
	if s, facts = s.gain(b, q); len(facts) != 1 || facts[0] != b.Implies(same, b.Eq(p.snap, q.snap)) {
		t.Errorf("want one fact that equal instances have equal bodies, got %v", facts)
	}
	if len(s.chunks) != 2 {
		t.Errorf("chunks that may differ must stay apart, got %d", len(s.chunks))
	}
	if err := b.Err(); err != nil {
		t.Fatal(err)
	}
}

// A loop gives the frame back by adding. Halves of one instance make a whole,
// with one body, and the two operands stay as they were.
func TestAbsStoreFrame(t *testing.T) {
	r := &jumpRun{jumpLane: &jumpLane{}}
	b := r.logic()
	half, one := b.Rat(big.NewRat(1, 2)), []*logic.Term{b.Int(1)}
	p := absChunk{pred: "P", args: one, amount: half, snap: b.Fresh("snapshot", absSnapshot)}
	q := absChunk{pred: "P", args: one, amount: half, snap: b.Fresh("snapshot", absSnapshot)}
	frame, _ := absStore{}.gain(b, p)
	loop, _ := absStore{}.gain(b, q)
	sum, facts := frame.add(r, loop)
	if got := sum.(absStore).held(b, "P", one); got != b.Rat(big.NewRat(1, 1)) {
		t.Errorf("two halves make %v", got)
	}
	if len(facts) != 1 || r.boolTerm(facts[0]) != b.Eq(p.snap, q.snap) {
		t.Errorf("want one fact that both halves have one body, got %v", facts)
	}
	if got := frame.held(b, "P", one); got != half {
		t.Errorf("add changed the frame to %v", got)
	}
	if got := sum.empty().(absStore).held(b, "P", one); got != absZero(b) {
		t.Errorf("the empty store holds %v", got)
	}
	if _, facts = frame.add(r, frame.empty()); len(facts) != 0 || r.err != nil {
		t.Errorf("adding nothing gave %v, %v", facts, r.err)
	}
	if err := b.Err(); err != nil {
		t.Fatal(err)
	}
}

// The dynamic type of an interface variable that a loop assigns is not known.
func TestAbsInterfaceIsForgottenInLoops(t *testing.T) {
	r := &jumpRun{jumpLane: &jumpLane{}}
	old := absAnyItf(r)
	for _, v := range []jumpValue{absBoxed{typ: "T", value: sliceNum(1)}, old} {
		s := v.fresh(r, "i", jumpState{})
		if now, ok := s.values["i"].(absItf); !ok || now.t == old.t || r.err != nil {
			t.Errorf("%T: a loop head keeps %v (%v)", v, s.values["i"], r.err)
		}
	}
}

// Types with other heads have other numbers, and a type has one term.
func TestAbsTypeTerms(t *testing.T) {
	c := &feCheck{f: &feFile{file: &ast.File{Name: ast.NewIdent("p")}}, data: map[string]any{}}
	r := &jumpRun{jumpLane: &jumpLane{}, lowering: feLowered{c: c}}
	a := absOf(r)
	pointer := func(e *feType) *feType { return &feType{Kind: "pointer", Elem: e} }
	seen := map[*logic.Term]bool{}
	for _, typ := range []*feType{feInt, feBool, {Kind: "int32"}, pointer(feInt), pointer(feBool), pointer(pointer(feInt))} {
		x := a.typeTerm(typ, token.NoPos)
		if seen[x] || x != a.typeTerm(typ, token.NoPos) {
			t.Errorf("%s has not one term of its own", typ)
		}
		seen[x] = true
	}
	if r.err != nil || len(absTypes(c).heads) != 4 {
		t.Errorf("want the heads bool, int, int32 and pointer, got %v (%v)", absTypes(c).heads, r.err)
	}
	if err := r.logic().Err(); err != nil {
		t.Fatal(err)
	}
}
