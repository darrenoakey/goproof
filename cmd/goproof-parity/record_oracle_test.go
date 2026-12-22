package main

import (
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"os"
	"testing"
)

// The oracle was generated and committed before the verifier supported shared
// struct variables, methods, or permission assertions.
const recordOracleSHA256 = "3ab7d4b4b7e248030a0dc52770f61b18d493f1f3406b5a458964e3e6b9ee65b1"

type recordExpectation struct {
	Verdict string `json:"verdict"`
	Line    int    `json:"line"`
	Kind    string `json:"kind"`
}

type recordOracle struct {
	Fixtures map[string]map[string]recordExpectation `json:"fixtures"`
	Programs []struct {
		Source    string                       `json:"source"`
		Functions map[string]recordExpectation `json:"functions"`
		Traps     []string                     `json:"traps"`
	} `json:"programs"`
}

func loadRecordOracle(t *testing.T) recordOracle {
	t.Helper()
	raw, err := os.ReadFile("../../docs/parity-permissions/oracle/record_oracle.json")
	if err != nil {
		t.Fatal(err)
	}
	if got := fmt.Sprintf("%x", sha256.Sum256(raw)); got != recordOracleSHA256 {
		t.Fatalf("oracle changed: %s", got)
	}
	var o recordOracle
	if err := json.Unmarshal(raw, &o); err != nil {
		t.Fatal(err)
	}
	return o
}

// recordKinds is Gobra's error id for each failure reason of the record lane.
// It belongs to this test. The matrix comparison accepts fewer.
var recordKinds = map[string]string{
	"assertion":                              "assert_error:assertion_error",
	"assertion: acc exceeds held permission": "assert_error:permission_error",
	"assertion: record field read requires nonnull pointer":               "assert_error:permission_error",
	"assertion: record field read requires positive permission":           "assert_error:permission_error",
	"assignment: record field read requires nonnull pointer":              "assignment_error:permission_error",
	"assignment: record field read requires positive permission":          "assignment_error:permission_error",
	"record field write requires nonnull pointer":                         "assignment_error:permission_error",
	"record field write requires full permission":                         "assignment_error:permission_error",
	"record call requires nonnull cells and feasible aliased permissions": "precondition_error:permission_error",
	"record call requires sufficient permission":                          "precondition_error:permission_error",
	"record call precondition":                                            "precondition_error:assertion_error",
	"record postcondition":                                                "postcondition_error:assertion_error",
	"record postcondition acc requires nonnull pointer":                   "postcondition_error:permission_error",
	"record postcondition acc exceeds owned permission":                   "postcondition_error:permission_error",
}

func compareWithRecordOracle(got caseResult, want map[string]recordExpectation) string {
	if len(got.Observed) != len(want) {
		return fmt.Sprintf("want %d functions: %s %s", len(want), got.Status, got.Detail)
	}
	for _, r := range got.Observed {
		w, ok := want[r.Function]
		if !ok || r.Verdict != w.Verdict || r.Verdict == counterexample && (r.Position.Line != w.Line || recordKinds[r.Reason] != w.Kind) {
			return fmt.Sprintf("%s: want %+v, got %s at %d: %s", r.Function, w, r.Verdict, r.Position.Line, r.Reason)
		}
	}
	return ""
}

func TestRecordProgramsAgreeWithIndependentOracle(t *testing.T) {
	o := loadRecordOracle(t)
	if len(o.Programs) != 320 {
		t.Fatalf("want 320 programs, got %d", len(o.Programs))
	}
	traps := 0
	for i, p := range o.Programs {
		if diff := compareWithRecordOracle(replaySource("generated", p.Source), p.Functions); diff != "" {
			t.Errorf("program %d: %s\n%s", i, diff, p.Source)
		}
		traps += len(p.Traps)
	}
	if traps < 100 {
		t.Errorf("only %d reassigned-parameter programs", traps)
	}
}

func TestRecordFixturesAgreeWithTheirAnnotations(t *testing.T) {
	for name, want := range loadRecordOracle(t).Fixtures {
		src, err := os.ReadFile("../../docs/parity-permissions/reference/" + name + ".gobra")
		if err != nil {
			t.Fatal(err)
		}
		if diff := compareWithRecordOracle(replaySource(name, string(src)), want); diff != "" || len(want) == 0 {
			t.Errorf("%s: %s", name, diff)
		}
	}
}
