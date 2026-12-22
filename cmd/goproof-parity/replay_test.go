package main

import (
	"context"
	"testing"
	"time"
)

func TestNonDecisionsNeverMatch(t *testing.T) {
	const decl = "package p\n"
	const inputPath = "test.go"
	const badRequires = "// @ requires x && !x\n// @ ensures r\nfunc F(x bool) (r bool) { return false }"
	const loop = "// @ ensures r\nfunc F() (r bool) { for true { break }; return true }"
	const sound = "// @ ensures r\nfunc F() (r bool) { return true }"
	want := []functionResult{{Function: "F", Verdict: proved, Position: position{inputPath, 3, 1}}}
	ctx := context.Background()
	past, cancel := context.WithDeadline(ctx, time.Now().Add(-time.Second))
	defer cancel()
	for _, tc := range []struct {
		status, source string
		ctx            context.Context
	}{
		{unknown, badRequires, ctx},
		{unsupported, loop, ctx},
		{timedOut, sound, past},
		{matched, sound, ctx},
	} {
		t.Run(tc.status, func(t *testing.T) {
			f := fixture{Path: inputPath, Expected: want, source: []byte(decl + tc.source)}
			r := replay(tc.ctx, corpus{Cases: []fixture{f}}, time.Second)
			if len(r.Cases) != 1 || r.Cases[0].Status != tc.status || r.Complete != (tc.status == matched) {
				t.Fatalf("unexpected matrix: %+v", r)
			}
		})
	}
	if r := replay(ctx, corpus{}, time.Second); r.Complete {
		t.Fatal("empty inventory was green")
	}
	// The .gobra entry must not accidentally accept an adapted Go fixture.
	f := fixture{Path: "test.gobra", Reference: &reference{Verdict: "verified"}, source: []byte(decl + sound)}
	if r := replayCase(ctx, f); r.Status != unsupported || len(r.Observed) != 0 {
		t.Fatalf("Go annotation was not refused in raw mode: %+v", r)
	}
}

func TestExactVerdictAndPosition(t *testing.T) {
	const source = "package p\n// @ ensures r\nfunc F() (r bool) { return false }\n"
	ctx := context.Background()
	f := fixture{Path: "test.go", source: []byte(source)}
	good := functionResult{Function: "F", Verdict: counterexample, Position: position{"test.go", 2, 1}, Reason: "postcondition"}
	f.Expected = []functionResult{good}
	if r := replayCase(ctx, f); r.Status != matched {
		t.Fatalf("negative control should match its checked counterexample: %+v", r)
	}
	for _, tc := range []struct {
		name   string
		change func(*functionResult)
	}{
		{"verdict", func(f *functionResult) { f.Verdict = proved }},
		{"function", func(f *functionResult) { f.Function = "NotF" }},
		{"file", func(f *functionResult) { f.Position.File = "wrong.go" }},
		{"line", func(f *functionResult) { f.Position.Line++ }},
		{"column", func(f *functionResult) { f.Position.Column++ }},
		{"reason", func(f *functionResult) { f.Reason = "integer overflow: add" }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			f.Expected[0] = good
			tc.change(&f.Expected[0])
			if r := replayCase(ctx, f); r.Status != mismatch {
				t.Fatalf("wanted mismatch, got %+v", r)
			}
		})
	}
	f.Expected = []functionResult{good, {Function: "Missing", Verdict: proved}}
	if r := replayCase(ctx, f); r.Status != mismatch {
		t.Fatalf("missing function should not match: %+v", r)
	}
	f.Expected = nil
	if r := replayCase(ctx, f); r.Status != mismatch {
		t.Fatalf("unspecified function should not match: %+v", r)
	}
}

func TestRawReferenceDiagnosticMustMatch(t *testing.T) {
	ctx := context.Background()
	for _, tc := range []struct {
		name, status, value string
		kind                string
		line, column        int
		flags               []string
	}{
		{"match", matched, "false", "assert_error:assertion_error", 2, 11, []string{"--backend", "SILICON"}},
		{"line-only oracle", matched, "false", "assert_error:assertion_error", 2, 0, []string{"--backend", "CARBON"}},
		{"wrong kind", unported, "false", "type_error", 2, 11, nil},
		{"unsupported flags", unported, "false", "assert_error:assertion_error", 2, 11, []string{"--int32"}},
		{"wrong line", mismatch, "false", "assert_error:assertion_error", 3, 11, nil},
		{"wrong column", mismatch, "false", "assert_error:assertion_error", 2, 12, nil},
		{"proof is not a failure", mismatch, "true", "assert_error:assertion_error", 2, 11, nil},
	} {
		t.Run(tc.name, func(t *testing.T) {
			f := fixture{Path: "reference/case.gobra", source: []byte("package p\nfunc F() {assert " + tc.value + ";}\n"),
				Reference: &reference{Verdict: "verification-failure", Flags: tc.flags, Diagnostics: []diagnostic{{Kind: tc.kind, Line: tc.line, Column: tc.column}}}}
			got := replayCase(ctx, f)
			if len(tc.flags) > 0 && !supportedReferenceFlags(tc.flags) {
				if got.Status != unported || len(got.Observed) != 0 {
					t.Fatalf("must not run unsupported reference options: %+v", got)
				}
				return
			}
			if got.Status != tc.status || len(got.Observed) != 1 {
				t.Fatalf("want %s, got %+v", tc.status, got)
			}
			if tc.value == "false" {
				out := got.Observed[0]
				if out.Verdict != counterexample || out.Reason != "assertion" || out.Position != (position{f.Path, 2, 11}) {
					t.Fatalf("bad native counterexample: %+v", out)
				}
			}
		})
	}
}
