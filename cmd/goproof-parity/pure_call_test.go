package main

import (
	"context"
	"os"
	"testing"
)

func TestPinnedDiscardedPureResultReportsBothCalls(t *testing.T) {
	c, err := loadCorpus(os.DirFS(fixtureRoot))
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range c.Cases {
		if f.ID != "ref-unused-result" {
			continue
		}
		got := replayCase(context.Background(), f)
		if got.Status != matched || len(got.Observed) != 3 {
			t.Fatalf("expected both native diagnostics: %+v", got)
		}
		foo, a, b := got.Observed[0], got.Observed[1], got.Observed[2]
		if foo.Function != "foo" || foo.Verdict != unknown || !foo.InfeasiblePureEntry {
			t.Fatalf("infeasible definition cannot be proof: %+v", foo)
		}
		for i, o := range []functionResult{a, b} {
			if o.Verdict != counterexample || o.Callee != "foo" || o.Position.Line != 15+6*i || actualDiagnostic(o) != "precondition_error" {
				t.Fatalf("wrong call diagnostic: %+v", o)
			}
		}
		return
	}
	t.Fatal("pinned discarded-result fixture missing")
}

func TestNegativeDiagnosticDoesNotTurnInfeasibleIntoProof(t *testing.T) {
	const name = "reference/sample.gobra"
	out := []functionResult{{Function: "Limit", Verdict: unknown, InfeasiblePureEntry: true, Position: position{name, 2, 1}},
		{Function: "Call", Verdict: counterexample, Callee: "Limit", Position: position{name, 4, 2}}}
	for _, caseData := range []struct {
		oracle     string
		diagnostic diagnostic
		want       string
		clear      bool
	}{
		{"verification-failure", diagnostic{Kind: "precondition_error", Line: 4}, matched, false},
		{"verification-failure", diagnostic{Kind: "precondition_error", Line: 5}, mismatch, false},
		{"verification-failure", diagnostic{Kind: "assert_error:assertion_error", Line: 4}, mismatch, false},
		{"verification-failure", diagnostic{Kind: "precondition_error", Line: 4}, mismatch, true},
		{"verified", diagnostic{}, mismatch, false},
	} {
		r := &reference{Verdict: caseData.oracle}
		if caseData.diagnostic.Kind != "" {
			r.Diagnostics = []diagnostic{caseData.diagnostic}
		}
		out[0].InfeasiblePureEntry = !caseData.clear
		status, reason := compareReference(fixture{Path: name, Reference: r}, out)
		if status != caseData.want {
			t.Fatalf("%+v: %s %s", caseData, status, reason)
		}
	}
}
