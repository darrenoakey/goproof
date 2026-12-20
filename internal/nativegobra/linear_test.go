package nativegobra_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func invoke(t *testing.T, clauses, body string) nativegobra.Outcome {
	t.Helper()
	p, err := front.LoadFiles(map[string][]byte{"inventory.go": []byte("package inventory\n\n" + clauses + "\n" + body)})
	if err != nil {
		t.Fatal(err)
	}
	if len(p.Functions) != 1 {
		t.Fatalf("want one function, got %d", len(p.Functions))
	}
	return nativegobra.Prove(context.Background(), p.Functions[0])
}

func TestExactSpecificationBeyondMachineWidth(t *testing.T) {
	for _, body := range []string{
		"func Available(x int8) (available int8) { return x }",
		"func Available(x uint64) (available uint64) { return x }",
	} {
		r := invoke(t, "// @ ensures available < available+1", body)
		if r.Status != "proved" || !strings.Contains(r.Reason, "exact linear") {
			t.Fatalf("want unbounded specification proof, got %+v", r)
		}
	}
}

func TestReportsExactSpecificationCounterexample(t *testing.T) {
	r := invoke(t, "// @ requires x == 127\n// @ ensures available+1 < 0", "func Available(x int8) (available int8) { return x }")
	if r.Status != "counterexample" || len(r.Parameters) != 1 || r.Parameters[0].Value != "127" || r.Reason != "postcondition" {
		t.Fatalf("expected replayed exact postcondition failure at 127; got %+v", r)
	}
}

func TestExecutableOverflowRemainsAnObligation(t *testing.T) {
	r := invoke(t, "// @ ensures available < available+1", `func Available(x int8, rush bool) (available int8) { if rush { return x }; return x+1 }`)
	if r.Status != "counterexample" || r.Reason != "integer overflow: add" {
		t.Fatalf("expected machine overflow even after exact branch, got %+v", r)
	}
	if len(r.Parameters) != 2 || r.Parameters[0].Value != "127" || r.Parameters[1].Value != "false" {
		t.Fatalf("counterexample does not reach unchecked increment: %+v", r)
	}
}

func TestNonlinearSpecificationBoundaryStillUnknown(t *testing.T) {
	r := invoke(t, "// @ ensures available*available >= 0", "func Available(x int8) (available int8) { return x }")
	if r.Status != "unknown" || !strings.Contains(r.Reason, "unsupported nonlinear") {
		t.Fatalf("want unknown on missing nonlinear semantics, got %+v", r)
	}
}

func TestRequiresUseUnboundedArithmeticAndCheckVacuity(t *testing.T) {
	const body = "func Available(x int8) (available int8) { return x }"
	c := invoke(t, "// @ requires x+1 > 127\n// @ ensures available == 127", body+"\n")
	if c.Status != "proved" {
		t.Fatalf("requires must admit x=127, got %+v", c)
	}
	c = invoke(t, "// @ requires x+1 > 127 && x < 127\n// @ ensures false", body+"\n")
	if c.Status != "unknown" || !strings.Contains(c.Reason, "requires clauses have no satisfying input") {
		t.Fatalf("requires has no model, got %+v", c)
	}
}
