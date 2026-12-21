package nativegobra_test

import (
	"context"
	"os"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func proveField(t *testing.T, name, src, fn string) nativegobra.Outcome {
	t.Helper()
	p, err := front.LoadGobraFile(name, []byte(src))
	if err != nil {
		t.Fatalf("load %s: %v", name, err)
	}
	return nativegobra.NewProver(p.Functions).Prove(context.Background(), fn)
}

// The pinned upstream fixture itself: fresh allocation, a real body
// assertion, and a fractional-permission leaf call.
func TestRawFieldPermPinnedSimple1(t *testing.T) {
	src, err := os.ReadFile("../../docs/parity-fixtures/reference/simple1.gobra")
	if err != nil {
		t.Fatal(err)
	}
	p, err := front.LoadGobraFile("reference/simple1.gobra", src)
	if err != nil {
		t.Fatalf("pinned simple1 must load: %v", err)
	}
	if len(p.Functions) != 2 {
		t.Fatalf("want main and test, got %+v", p.Functions)
	}
	prover := nativegobra.NewProver(p.Functions)
	for _, fn := range []string{"test", "main"} {
		if r := prover.Prove(context.Background(), fn); r.Status != "proved" {
			t.Fatalf("pinned simple1 %s: want proved, got %+v", fn, r)
		}
	}
}

const fieldPair = `package demo

type pair struct {
	a int
	b int
}

`

func TestRawFieldPermPositiveAccounting(t *testing.T) {
	// Full permission writes; the untouched field keeps its value and the
	// write is visible after the call only through the contract.
	src := fieldPair + `
requires acc(&p.a)
ensures acc(&p.a) && p.a == 9
func Set(p *pair) { p.a = 9 }

func Main() {
	x := &pair{3, 4}
	assert x.a == 3 && x.b == 4
	Set(x)
	assert x.a == 9 && x.b == 4
}
`
	if r := proveField(t, "set.gobra", src, "Main"); r.Status != "proved" {
		t.Fatalf("full-permission write through a call: %+v", r)
	}
	// Fractional permission reads, and a copied pointer aliases the cell.
	src = fieldPair + `
requires acc(&p.a, 1/2) && p.a == 7
ensures acc(&p.a, 1/2)
func ReadHalf(p *pair) { assert p.a == 7 }

func Main() {
	x := &pair{7, 1}
	y := x
	ReadHalf(y)
	assert x.a == 7
	assert y.b == 1
}
`
	if r := proveField(t, "half.gobra", src, "Main"); r.Status != "proved" {
		t.Fatalf("fractional read through an alias copy: %+v", r)
	}
	// Aliased formals share one location: equality of the pointers makes
	// the field values equal.
	src = fieldPair + `
requires acc(&p.a, 1/2) && acc(&q.a, 1/2) && p == q
ensures acc(&p.a, 1/2) && acc(&q.a, 1/2)
func Alias(p *pair, q *pair) { assert p.a == q.a }
`
	if r := proveField(t, "alias.gobra", src, "Alias"); r.Status != "proved" {
		t.Fatalf("aliased formals share a field location: %+v", r)
	}
}

func TestRawFieldPermNegativeAccounting(t *testing.T) {
	for _, tc := range []struct {
		name, src, fn, reason string
	}{
		{"half permission cannot write", fieldPair + `
requires acc(&p.a, 1/2)
ensures acc(&p.a, 1/2)
func Set(p *pair) { p.a = 9 }
`, "Set", "full permission"},
		{"one field grants no permission to another", fieldPair + `
requires acc(&p.a)
ensures acc(&p.a)
func Read(p *pair) { assert p.b == 0 }
`, "Read", "positive permission"},
		{"call demand exceeds held fraction", fieldPair + `
requires acc(&p.a)
ensures acc(&p.a)
func Sink(p *pair) { assert p.a == p.a }

requires acc(&p.a, 1/2)
ensures acc(&p.a, 1/2)
func Main(p *pair) { Sink(p) }
`, "Main", "sufficient permission"},
		{"aliased actuals are charged twice", fieldPair + `
requires acc(&p.a, 3/4)
ensures acc(&p.a, 1/4)
func Sink(p *pair) { assert p.a == p.a }

func Main() {
	x := &pair{5, 6}
	Sink(x)
	Sink(x)
	assert x.a == 5
}
`, "Main", "sufficient permission"},
		{"nil actual cannot satisfy a field demand", fieldPair + `
requires acc(&p.a)
ensures acc(&p.a)
func Sink(p *pair) { assert p.a == p.a }

func Main() { Sink(nil) }
`, "Main", "nonnull"},
		{"false assertion after allocation", fieldPair + `
func Main() {
	x := &pair{3, 4}
	assert x.a == 4
}
`, "Main", "assertion"},
		{"unestablished postcondition value", fieldPair + `
requires acc(&p.a)
ensures acc(&p.a) && p.a == 9
func Set(p *pair) { }
`, "Set", "postcondition"},
		{"distinct cells need not agree", fieldPair + `
requires acc(&p.a, 1/2) && acc(&q.a, 1/2)
ensures acc(&p.a, 1/2) && acc(&q.a, 1/2)
func Alias(p *pair, q *pair) { assert p.a == q.a }
`, "Alias", "assertion"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := proveField(t, "neg.gobra", tc.src, tc.fn)
			if r.Status != "counterexample" || !strings.Contains(r.Reason, tc.reason) {
				t.Fatalf("want counterexample %q, got %+v", tc.reason, r)
			}
		})
	}
}

func TestRawFieldPermCountermodelIdentifiesFieldPathsAndHavoc(t *testing.T) {
	// A countermodel names the field path and its captured entry value.
	src := fieldPair + `
requires acc(&p.a, 1/2) && acc(&q.a, 1/2)
ensures acc(&p.a, 1/2) && acc(&q.a, 1/2)
func Alias(p *pair, q *pair) { assert p.a == q.a }
`
	r := proveField(t, "model.gobra", src, "Alias")
	if r.Status != "counterexample" {
		t.Fatalf("want counterexample, got %+v", r)
	}
	found := false
	for _, p := range r.AbstractModel {
		if p.Name == "p.a (entry)" || p.Name == "q.a (entry)" {
			found = true
		}
	}
	if !found {
		t.Fatalf("countermodel must identify field paths, got %+v", r.AbstractModel)
	}
	// A value left open by a modular call is reported as a module-summary
	// value, not as a concrete execution witness.
	src = fieldPair + `
requires acc(&p.a)
ensures acc(&p.a)
func Touch(p *pair) { p.a = p.a + 1 }

func Main() {
	x := &pair{3, 4}
	Touch(x)
	assert x.a == 3
}
`
	r = proveField(t, "havoc.gobra", src, "Main")
	if r.Status != "counterexample" {
		t.Fatalf("want counterexample after fully transferred call, got %+v", r)
	}
	havoc := false
	for _, p := range r.AbstractModel {
		if strings.Contains(p.Name, "module summary, not concrete execution") {
			havoc = true
		}
	}
	if !havoc {
		t.Fatalf("countermodel must distinguish module-summary havoc from concrete execution, got %+v", r.AbstractModel)
	}
}

func TestRawFieldPermFailClosed(t *testing.T) {
	for _, tc := range []struct{ name, src string }{
		{"loop", fieldPair + "func Main() { x := &pair{1, 2}; for x.a < 3 { x.a = x.a + 1 } }\n"},
		{"non-record allocation field", fieldPair + "func Main() { x := &pair{1, 2}; assert x.c == 1 }\n"},
		{"checked mode is a separate lane", fieldPair + "func Main() { x := &pair{1, 2}; assert x.a == 1 }\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			opts := front.RawOptions{}
			if tc.name == "checked mode is a separate lane" {
				opts.Overflow = true
			}
			p, err := front.LoadGobraSnapshot("closed.gobra", []byte(tc.src), opts)
			if err == nil || p != nil {
				t.Fatalf("unsupported record source must be refused, got %+v %v", p, err)
			}
		})
	}
}
