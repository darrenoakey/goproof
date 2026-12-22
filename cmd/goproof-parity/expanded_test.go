package main

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"strings"
	"testing"
)

const expandedRoot = "../../docs/parity-expanded"

func TestExpandedKeepsFrozenPinAndExactEarlyExitOutcomes(t *testing.T) {
	if _, err := loadCorpus(os.DirFS(expandedRoot)); err == nil {
		t.Fatal("expanded corpus cannot replace the frozen gate")
	}
	if _, err := loadExpandedCorpus(os.DirFS(fixtureRoot)); err == nil {
		t.Fatal("frozen corpus cannot replace the expanded gate")
	}
	var stdout, stderr bytes.Buffer
	code := run(context.Background(), []string{"-expanded", "-fixtures", expandedRoot, "-json"}, &stdout, &stderr)
	if code != 0 {
		t.Fatalf("expected exact expanded matrix to exit 0; got %d: %s", code, stderr.String())
	}
	var r report
	if err := json.Unmarshal(stdout.Bytes(), &r); err != nil {
		t.Fatal(err)
	}
	if !r.Complete || len(r.Cases) != 6 || r.Counts[matched] != 6 {
		t.Fatalf("expanded inventory or outcomes changed: %+v", r.Counts)
	}
	for _, row := range r.Cases {
		switch row.ID {
		case "expanded-loops-break2":
			if row.Status != matched || len(row.Observed) != 1 || row.Observed[0].Verdict != proved || row.Observed[0].Position != (position{row.Path, 6, 1}) {
				t.Fatalf("unchanged search body must pass: %+v", row)
			}
		case "expanded-loops-break-fail2":
			if row.Status != matched || len(row.Observed) != 1 {
				t.Fatalf("unchanged negative must match its source oracle: %+v", row)
			}
			got := row.Observed[0]
			if got.Verdict != abstractCounterexample || got.Position != (position{row.Path, 25, 2}) || got.AbstractModelKind != "gobra-array-search-exit" || len(got.Parameters) != 0 {
				t.Fatalf("need exact cut witness, not execution failure: %+v", got)
			}
			model := map[string]string{}
			for _, q := range got.AbstractModel {
				model[q.Name] = q.Value
			}
			if model["$current-cell#cut"] != "6" || model["$prefix-has-match#cut"] != "false" || model["$suffix-has-match#cut"] != "true" {
				t.Fatalf("incorrect early-exit witness: %+v", got)
			}
		case "expanded-array-index-simple7":
			if row.Status != matched || len(row.Observed) != 2 {
				t.Fatalf("both original bodies must actually verify: %+v", row)
			}
			for j, want := range []string{"clear_addressable", "clear_non_addressable"} {
				out := row.Observed[j]
				if out.Function != want || out.Verdict != proved || !out.Position.validFor(row.Path) || !strings.Contains(out.Reason, "array induction obligation") {
					t.Fatalf("missing exact induction evidence: %+v", out)
				}
			}
		case "expanded-array-index-fail7":
			if row.Status != matched || len(row.Observed) != 1 {
				t.Fatalf("original symbolic index must emit a real refutation: %+v", row)
			}
			got := row.Observed[0]
			if got.Position != (position{row.Path, 9, 7}) || got.Verdict != counterexample || actualDiagnostic(got) != "assignment_error:seq_index_exceeds_length_error" || len(got.AbstractModel) != 1 || got.AbstractModel[0].Name != "i" || got.AbstractModel[0].Value != "5" {
				t.Fatalf("wrong exact array error/witness: %+v", got)
			}
		case "expanded-loops-break1":
			if row.Status != matched || len(row.Observed) != 1 || row.Observed[0].Verdict != counterexample || row.Observed[0].Position != (position{row.Path, 11, 2}) || row.Observed[0].Reason != "assertion" {
				t.Fatalf("the break must reach its actual line 11 assertion: %+v", row.Observed)
			}
		case "expanded-loops-continue1":
			if row.Status != matched || len(row.Observed) != 1 || row.Observed[0].Verdict != proved {
				t.Fatalf("the continue must leave the post-loop assertion unreachable: %+v", row.Observed)
			}
		}
	}
}

func TestExpandedCoarseAssertionAnnotationStillRequiresExactCauseAndSite(t *testing.T) {
	const name = "reference/example.gobra"
	f := fixture{Path: name, Reference: &reference{Verdict: "verification-failure", Diagnostics: []diagnostic{{Kind: "assert_error", Line: 11}}}}
	for _, tc := range []struct {
		reason string
		line   int
		want   string
	}{
		{"assertion", 11, matched}, {"assertion", 10, mismatch}, {"integer overflow: add", 11, mismatch}, {"heap postcondition", 11, mismatch},
	} {
		got, detail := compareReference(f, []functionResult{{Function: "F", Verdict: counterexample, Reason: tc.reason, Position: position{name, tc.line, 2}}})
		if got != tc.want {
			t.Fatalf("%+v: %s: %s", tc, got, detail)
		}
	}
}
