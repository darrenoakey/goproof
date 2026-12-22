package main

import (
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
)

func TestCheckedRawLoopWitnessIsNotAnOrdinaryFailure(t *testing.T) {
	path := "ref/example.gobra"
	original := functionResult{Function: "F", Verdict: abstractCounterexample, Position: position{path, 3, 5}, Reason: "integer overflow: add", AbstractModelKind: "gobra-checked-loop-head", AbstractModel: []nativegobra.Parameter{{Name: "s#1", Value: "2147483647"}}}
	for _, tc := range []struct {
		name   string
		adjust func(*fixture, *functionResult)
		want   string
	}{
		{"exact raw checked oracle", func(*fixture, *functionResult) {}, matched},
		{"wrong span", func(_ *fixture, g *functionResult) { g.Position.Column++ }, mismatch},
		{"not checked", func(f *fixture, _ *functionResult) { f.Reference.Flags = nil }, mismatch},
		{"unknown provenance", func(_ *fixture, g *functionResult) { g.AbstractModelKind = "loop" }, mismatch},
		{"no abstract witness", func(_ *fixture, g *functionResult) { g.AbstractModel = nil }, mismatch},
		{"ordinary execution claim", func(_ *fixture, g *functionResult) { g.Parameters = g.AbstractModel }, mismatch},
	} {
		t.Run(tc.name, func(t *testing.T) {
			f := fixture{Path: path, Reference: &reference{Verdict: "verification-failure", Flags: []string{"--overflow"}, Diagnostics: []diagnostic{{Kind: "integer_overflow_error", Line: 3, Column: 5}}}}
			out := original
			tc.adjust(&f, &out)
			if got, why := compareReference(f, []functionResult{out}); got != tc.want {
				t.Fatalf("want %s, got %s: %s", tc.want, got, why)
			}
		})
	}
	if err := compare([]functionResult{{Function: "F", Verdict: counterexample, Position: original.Position}}, []functionResult{original}); err == nil {
		t.Fatal("ordinary native oracle must not treat a cut witness as a failure")
	}
}
