package main

import (
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
)

func TestModularCallerRequiresItsOwnProofAndExactCalleeFailure(t *testing.T) {
	const path = "reference/quantity.gobra"
	for _, tc := range []struct {
		name   string
		adjust func(*fixture, []functionResult)
		want   string
	}{
		{"checked caller and pinned invalid callee", func(*fixture, []functionResult) {}, matched},
		{"generic blocked caller", func(_ *fixture, r []functionResult) { r[1].CallerObligations = nil }, mismatch},
		{"zero caller obligations", func(_ *fixture, r []functionResult) { r[1].CallerObligations.Discharged = 0 }, mismatch},
		{"caller leans on a callee promise", func(_ *fixture, r []functionResult) { r[1].CallerObligations.Unaided = false }, mismatch},
		{"inlined terms are not a contract", func(_ *fixture, r []functionResult) { r[1].CallerObligations.Modular = false }, mismatch},
		{"wrong callee diagnostic", func(_ *fixture, r []functionResult) { r[0].Position.Column++ }, mismatch},
		{"other uncaptured dependency", func(_ *fixture, r []functionResult) {
			r[1].CallerObligations.Callees = append(r[1].CallerObligations.Callees, "Other")
		}, mismatch},
		{"no actual callee witness", func(_ *fixture, r []functionResult) { r[0].Parameters = nil }, mismatch},
	} {
		t.Run(tc.name, func(t *testing.T) {
			f := fixture{Path: path, Reference: &reference{Verdict: "verification-failure", Flags: []string{"--overflow", "--int32"}, Diagnostics: []diagnostic{{Kind: "integer_overflow_error", Line: 4, Column: 3}}}}
			r := []functionResult{
				{Function: "Quantity.Multiply", Verdict: counterexample, Position: position{path, 4, 3}, Reason: "integer overflow: mul", Parameters: []nativegobra.Parameter{{Name: "q.value", Value: "2147483647"}}},
				{Function: "Quantity.Compare", Verdict: unknown, BlockedBy: "Quantity.Multiply", Position: position{path, 4, 3}, CallerObligations: &callerObligations{Kind: "proved-under-callee-contracts", Discharged: 1, Modular: true, Callees: []string{"Quantity.Multiply"}, Unaided: true}},
			}
			tc.adjust(&f, r)
			if got, why := compareReference(f, r); got != tc.want {
				t.Fatalf("want %s, got %s: %s", tc.want, got, why)
			}
		})
	}
}
