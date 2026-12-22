package main

import (
	"context"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"os"
	"testing"
	"time"
)

// Both oracles were generated and committed before the verifier supported these
// loops. Every program they call verified was decided, not only searched.
const (
	loopOracleSHA256 = "1beb75910894095f5331e76b2e4628a5b75a95d535bed6be10d3b477c7d48943"
	// Failure points of five refuted programs that lie outside the integers the
	// oracles tried. The same rules found them, over a wider range.
	loopErrataSHA256        = "9e4a809838c3b572e5452516011512b5dac1a4709ae479cbe6beecc5f5384bc4"
	terminationOracleSHA256 = "bcc64552596cb97a2d8277dc93e0f88e9a6ffc43a3676dcb88b91dd47aacd94f"
)

type loopProgram struct {
	Source  string   `json:"source"`
	Verdict string   `json:"verdict"`
	Points  [][2]any `json:"points"` // each line and error id that can fail first on some path
}

func readLoopOracle(t *testing.T, name, sum string, into any) {
	t.Helper()
	raw, err := os.ReadFile("../../docs/parity-loops/oracle/" + name)
	if err != nil {
		t.Fatal(err)
	}
	if got := fmt.Sprintf("%x", sha256.Sum256(raw)); got != sum {
		t.Fatalf("oracle changed: %s", got)
	}
	if err := json.Unmarshal(raw, into); err != nil {
		t.Fatal(err)
	}
}

func loadLoopOracle(t *testing.T, name, sum string) []loopProgram {
	t.Helper()
	var o struct {
		Programs []loopProgram `json:"programs"`
	}
	readLoopOracle(t, name, sum, &o)
	var errata []struct {
		Oracle  string   `json:"oracle"`
		Program int      `json:"program"`
		Points  [][2]any `json:"points"`
	}
	readLoopOracle(t, "errata.json", loopErrataSHA256, &errata)
	for _, e := range errata {
		if e.Oracle != name {
			continue
		}
		p := &o.Programs[e.Program]
		if p.Verdict != counterexample {
			t.Fatalf("errata may not change a verdict: %s program %d", name, e.Program)
		}
		p.Points = append(p.Points, e.Points...)
	}
	return o.Programs
}

func compareWithLoopOracle(got caseResult, want loopProgram) string {
	if len(got.Observed) != 1 {
		return fmt.Sprintf("want one function: %s %s", got.Status, got.Detail)
	}
	r := got.Observed[0]
	if want.Verdict == proved {
		if r.Verdict != proved {
			return fmt.Sprintf("want proved, got %s at %d: %s", r.Verdict, r.Position.Line, r.Reason)
		}
		return ""
	}
	if r.Verdict == counterexample || r.Verdict == abstractCounterexample {
		for _, p := range want.Points {
			if p[0].(float64) == float64(r.Position.Line) && p[1] == actualDiagnostic(r) {
				return ""
			}
		}
	}
	return fmt.Sprintf("want one of %v, got %s at %d: %s", want.Points, r.Verdict, r.Position.Line, r.Reason)
}

func TestLoopProgramsAgreeWithIndependentOracles(t *testing.T) {
	for _, tc := range []struct {
		name, sum string
		programs  int
	}{
		{"loop_oracle.json", loopOracleSHA256, 245},
		{"termination_oracle.json", terminationOracleSHA256, 130},
	} {
		programs := loadLoopOracle(t, tc.name, tc.sum)
		if len(programs) != tc.programs {
			t.Fatalf("%s: want %d programs, got %d", tc.name, tc.programs, len(programs))
		}
		for i, p := range programs {
			if diff := compareWithLoopOracle(replaySource("generated", p.Source), p); diff != "" {
				t.Errorf("%s program %d: %s\n%s", tc.name, i, diff, p.Source)
			}
		}
	}
}

// Pin what carries each row, so that none can turn green or regress unnoticed.
func TestLoopMatrixMatchesOnlyDecidedRows(t *testing.T) {
	c, err := loadLoopsCorpus(os.DirFS("../../docs/parity-loops"))
	if err != nil {
		t.Fatal(err)
	}
	r := replay(context.Background(), c, time.Minute)
	even := func(verdict string) map[string]string { return map[string]string{"count_even": verdict} }
	foo := func(verdict string) map[string]string { return map[string]string{"foo": verdict} }
	want := map[string]map[string]string{
		"loops-continue2": even(proved), "loops-continue3": foo(proved), "loops-continue5": foo(proved),
		"loops-continue-label1": foo(proved), "loops-continue-label2": foo(proved), "loops-continue-label3": foo(proved),
		"loops-continue-label4": {"foo": proved, "bar": proved}, "loops-continue-label5": even(proved), "loops-break-label1": foo(proved),
		"loops-continue-fail2": even(abstractCounterexample), "loops-continue-fail3": even(abstractCounterexample),
		"loops-continue-fail4": foo(abstractCounterexample), "loops-break-label-fail2": foo(abstractCounterexample),
		"loops-continue-label-fail2": even(abstractCounterexample),
		"loops-break-fail1":          {}, "loops-continue-fail1": {}, "loops-break-label-fail1": {}, "loops-continue-label-fail1": {}, "loops-duplicate-labels": {}, // type errors
	}
	for _, row := range r.Cases {
		functions, ok := want[row.ID]
		if !ok || row.Status != matched || len(row.Observed) != len(functions) {
			t.Errorf("%s: want matched with %d functions: %s %s", row.ID, len(functions), row.Status, row.Detail)
		}
		for _, got := range row.Observed {
			if functions[got.Function] != got.Verdict {
				t.Errorf("%s: %s: unexpected %s", row.ID, got.Function, got.Verdict)
			}
		}
	}
	if !r.Complete || len(r.Cases) != 19 {
		t.Errorf("loop inventory changed: %+v", r.Counts)
	}
}
