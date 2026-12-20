package nativegobra_test

import (
	"strings"
	"testing"
)

func TestHeapCellMutationAndPermissions(t *testing.T) {
	const full = "// @ requires acc(p)\n// @ ensures acc(p)\n// @ ensures *p != old(*p)"
	body := "func Flip(p *bool) { *p = !*p }"
	if r := invoke(t, full, body); r.Status != "proved" {
		t.Fatalf("full permission should prove mutation, got %+v", r)
	}
	const half = "// @ requires acc(p, 1/2)\n// @ ensures acc(p, 1/2)"
	r := invoke(t, half, body)
	if r.Status != "counterexample" || r.Position.Filename != "inventory.go" || !strings.Contains(r.Reason, "full permission") {
		t.Fatalf("half permission does not allow writing, got %+v", r)
	}
	if len(r.Parameters) != 0 || len(r.AbstractModel) != 2 || r.AbstractModel[0].Name != "p" || r.AbstractModel[0].Value == "nil" {
		t.Fatalf("expected named abstract cell and entry value, not a concrete Go argument: %+v", r)
	}
}

func TestHeapAliasLayoutAffectsPostcondition(t *testing.T) {
	const both = "// @ requires acc(p, 1/2)\n// @ requires acc(q, 1/2)\n// @ ensures acc(p, 1/2)\n// @ ensures acc(q, 1/2)\n// @ ensures *p == *q"
	const body = "func Equal(p, q *bool) {}"
	r := invoke(t, both, body)
	if r.Status != "counterexample" || len(r.AbstractModel) != 4 || r.AbstractModel[0].Value == r.AbstractModel[2].Value {
		t.Fatalf("expected distinct modeled cells, got %+v", r)
	}
	if r := invoke(t, "// @ requires p == q\n"+both, body); r.Status != "proved" {
		t.Fatalf("aliased locations share entry value, got %+v", r)
	}
}
