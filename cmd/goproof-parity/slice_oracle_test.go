package main

import (
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"os"
	"testing"
)

// Both oracles were generated and committed before the verifier supported
// slices. The loop oracle looks only at slices of up to three elements: its
// counterexamples are real, and its "proved" means that it found none.
const (
	sliceLoopOracleSHA256   = "256908f092c6a17a47629017758fef6e7c97722da6e2d1c3b0bf6cce8e39bf25"
	sliceClientOracleSHA256 = "b98544c1dd4ec67be3574ce614ec25e4de3c91b459362d0d2eefe1b74d0be31a"
)

func loadSliceOracle(t *testing.T, name, sum string) recordOracle {
	t.Helper()
	raw, err := os.ReadFile("../../docs/parity-permissions/oracle/" + name)
	if err != nil {
		t.Fatal(err)
	}
	if got := fmt.Sprintf("%x", sha256.Sum256(raw)); got != sum {
		t.Fatalf("oracle changed: %s", got)
	}
	var o recordOracle
	if err := json.Unmarshal(raw, &o); err != nil {
		t.Fatal(err)
	}
	return o
}

// compareWithSliceOracle needs the exact verdict, line and error id. A failure
// from an arbitrary loop state counts as the counterexample Gobra reports.
func compareWithSliceOracle(got caseResult, want map[string]recordExpectation) string {
	if len(got.Observed) != len(want) {
		return fmt.Sprintf("want %d functions: %s %s", len(want), got.Status, got.Detail)
	}
	for _, r := range got.Observed {
		w, ok := want[r.Function]
		verdict := r.Verdict
		if verdict == abstractCounterexample {
			verdict = counterexample
		}
		kind := actualDiagnostic(r)
		if r.Reason == "assertion permission" {
			// A program that cuts no slice runs in the array lane, whose
			// reason the matrix comparison does not map.
			kind = "assert_error:permission_error"
		}
		if !ok || verdict != w.Verdict || verdict == counterexample && (r.Position.Line != w.Line || kind != w.Kind) {
			return fmt.Sprintf("%s: want %+v, got %s at %d: %s", r.Function, w, r.Verdict, r.Position.Line, r.Reason)
		}
	}
	return ""
}

func TestSliceProgramsAgreeWithIndependentOracles(t *testing.T) {
	for _, tc := range []struct {
		name, sum string
		programs  int
	}{
		{"shared_index_oracle.json", sliceLoopOracleSHA256, 144},
		{"shared_client_oracle.json", sliceClientOracleSHA256, 150},
	} {
		o := loadSliceOracle(t, tc.name, tc.sum)
		if len(o.Programs) != tc.programs {
			t.Fatalf("%s: want %d programs, got %d", tc.name, tc.programs, len(o.Programs))
		}
		for i, p := range o.Programs {
			if diff := compareWithSliceOracle(replaySource("generated", p.Source), p.Functions); diff != "" {
				t.Errorf("%s program %d: %s\n%s", tc.name, i, diff, p.Source)
			}
		}
	}
}
