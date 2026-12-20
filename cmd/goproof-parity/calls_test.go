package main

import (
	"context"
	"strings"
	"testing"
)

func TestRawModularReplayDistinguishesRequires(t *testing.T) {
	const src = `package panel
ensures r
func Root(x bool) (r bool) {
    y := Helper(x)
    return y
}
requires x
ensures r == old(x)
func Helper(x bool) (r bool) { return x }
`
	f := fixture{Path: "reference/calls.gobra", source: []byte(src), Reference: &reference{
		Verdict: "verification-failure", Diagnostics: []diagnostic{{Kind: "precondition_error", Line: 4, Column: 10}},
	}}
	out := replayCase(context.Background(), f)
	if out.Status != matched || len(out.Observed) != 2 || out.Observed[0].Callee != "Helper" || out.Observed[0].Reason != "callee precondition: Helper" || out.Observed[1].Verdict != proved {
		t.Fatalf("modular call diagnostic did not match: %+v", out)
	}
	f.Reference.Diagnostics[0].Kind = "assert_error:assertion_error"
	out = replayCase(context.Background(), f)
	if out.Status != mismatch {
		t.Fatalf("precondition must not match an assertion diagnostic: %+v", out)
	}
	f.Reference = &reference{Verdict: "verified"}
	f.source = []byte(strings.Replace(src, "y := Helper(x)", "if !x { return true }; y := Helper(x)", 1))
	out = replayCase(context.Background(), f)
	if out.Status != matched || len(out.Observed) != 2 || out.Observed[0].Verdict != proved || out.Observed[1].Verdict != proved {
		t.Fatalf("guarded call did not prove with its definition: %+v", out)
	}
	f.source = []byte(strings.Replace(string(f.source), "{ return x }", "{ return false }", 1))
	out = replayCase(context.Background(), f)
	if out.Status != unknown || len(out.Observed) != 2 || out.Observed[0].Verdict != unknown || out.Observed[1].Verdict != counterexample {
		t.Fatalf("invalid definition was trusted: %+v", out)
	}
}

func TestRawModularReplayUsesSelectedIntegerWidth(t *testing.T) {
	const src = `package panel
ensures r == 2147483647
func Root() (r int) { return Helper(2147483647) }
requires x+1 > 2147483647
ensures r == x
func Helper(x int) (r int) { return x }
`
	f := fixture{Path: "reference/calls.gobra", source: []byte(src), Reference: &reference{
		Verdict: "verified", Flags: []string{"--overflow", "--int32"},
	}}
	out := replayCase(context.Background(), f)
	if out.Status != matched || len(out.Observed) != 2 || out.Observed[0].Verdict != proved || out.Observed[1].Verdict != proved {
		t.Fatalf("call summary not instantiated under target width with exact arithmetic: %+v", out)
	}
}
