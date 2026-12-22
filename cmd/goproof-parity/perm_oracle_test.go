package main

import (
	"context"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"os"
	"strings"
	"testing"
)

// The oracle was generated and committed before the verifier had any support
// for perm values. Regenerating it to suit the verifier must be visible here.
const permOracleSHA256 = "5748b911ffc94d2743ab41a598ef63548e1c99e61d596752a637215b68ec4f72"

type permOracle struct {
	Fixtures map[string]map[string]json.RawMessage `json:"fixtures"`
	Programs []struct {
		Source  string `json:"source"`
		Verdict string `json:"verdict"`
		Line    int    `json:"line"`
		Kind    string `json:"kind"`
	} `json:"programs"`
}

func loadPermOracle(t *testing.T) permOracle {
	t.Helper()
	raw, err := os.ReadFile("../../docs/parity-permissions/oracle/oracle.json")
	if err != nil {
		t.Fatal(err)
	}
	if got := fmt.Sprintf("%x", sha256.Sum256(raw)); got != permOracleSHA256 {
		t.Fatalf("oracle changed: %s", got)
	}
	var o permOracle
	if err := json.Unmarshal(raw, &o); err != nil {
		t.Fatal(err)
	}
	return o
}

func replaySource(name, src string) caseResult {
	path := "reference/" + name + ".gobra"
	return replayCase(context.Background(), fixture{ID: name, Path: path, source: []byte(src), Reference: &reference{Verdict: "verified"}})
}

func TestPermProgramsAgreeWithIndependentOracle(t *testing.T) {
	o := loadPermOracle(t)
	if len(o.Programs) != 470 {
		t.Fatalf("want 470 programs, got %d", len(o.Programs))
	}
	seen := map[string]int{}
	for i, p := range o.Programs {
		got := replaySource("generated", p.Source)
		if len(got.Observed) != 1 {
			t.Errorf("program %d not checked: %s %s\n%s", i, got.Status, got.Detail, p.Source)
			continue
		}
		r := got.Observed[0]
		same := r.Verdict == p.Verdict
		if same && p.Verdict == counterexample {
			same = r.Position.Line == p.Line && actualDiagnostic(r) == p.Kind
		}
		if !same {
			t.Errorf("program %d: want %s %d %s, got %s %d %s (%s)\n%s", i, p.Verdict, p.Line, p.Kind, r.Verdict, r.Position.Line, actualDiagnostic(r), r.Reason, p.Source)
		}
		seen[r.Verdict]++
	}
	if seen[proved] != 150 || seen[unknown] != 30 || seen[counterexample] != 290 {
		t.Errorf("unexpected totals: %v", seen)
	}
}

func TestPermFixturesAgreeWithTheirAnnotations(t *testing.T) {
	o := loadPermOracle(t)
	for name, functions := range o.Fixtures {
		src, err := os.ReadFile("../../docs/parity-permissions/reference/" + name + ".gobra")
		if err != nil {
			t.Fatal(err)
		}
		got := replaySource(name, string(src))
		if len(functions) == 0 || len(got.Observed) != len(functions) {
			t.Fatalf("%s: want %d functions: %+v", name, len(functions), got)
		}
		for _, r := range got.Observed {
			var id string
			var line int
			if err := json.Unmarshal(functions[r.Function], &[]any{&id, &line}); err != nil {
				id = proved
			}
			if id == proved {
				if string(functions[r.Function]) != `"proved"` || r.Verdict != proved {
					t.Errorf("%s: %s: want proved, got %+v", name, r.Function, r)
				}
				continue
			}
			// The annotation names an error class. Every failure here is of its
			// permission kind, except assertions.
			want := id + ":permission_error"
			if id == "assert_error" {
				want = "assert_error:assertion_error"
			}
			if r.Verdict != counterexample || r.Position.Line != line || actualDiagnostic(r) != want {
				t.Errorf("%s: %s: want %s at %d, got %+v", name, r.Function, want, line, r)
			}
		}
	}
}

// One edit to an unchanged fixture must break its match.
func TestPermFixtureEditsStopTheMatch(t *testing.T) {
	c, err := loadPermissionsCorpus(os.DirFS("../../docs/parity-permissions"))
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ row, old, new string }{
		{"perm-simple1", "1/4 + 1/4", "1/4 + 1/8"},
		{"perm-simple1", "requires p > 0", "requires p >= 0"},
		{"perm-simple1", "requires p > 1/2", "requires p > 1/3"},
		{"perm-simple1", "requires p == 1", "requires p >= 1/2"},
		{"perm-simple1", "requires acc(i, writePerm)", "requires acc(i, 3/4)"},
		{"perm-simple1", "assert m4 == noPerm", "assert m4 == writePerm"},
		{"perm-simple1", "assert m6 == 0", "assert m6 == 1/2"},
		{"perm-simple1", "return 3/4", "return 1/2 + 1/8"},
		{"perm-simple1", "ensures acc(i, (1/2)/4)", "ensures acc(i, 1/8)"},
		{"perm-fail1", "requires acc(i, 1/4)", "requires acc(i, 2/4)"},
		{"perm-fail1", "requires 0 <= p && p < 1/2", "requires 0 < p && p < 1/2"}, // fails later, at ensures
		{"perm-fail1", "requires p == 0", "requires p == 1"},
		{"perm-fail1", "requires p == 0", "requires p == -1"},
		{"perm-fail1", "assert m2 == noPerm", "assert m2 == writePerm"},
		{"perm-fail1", "ensures acc(i, 1/4)\nfunc test15", "ensures acc(i, 0)\nfunc test15"},
		{"perm-fail1", "return 3/4", "return 1/4"},
	} {
		for _, f := range c.Cases {
			if f.ID != "permissions-"+tc.row {
				continue
			}
			if strings.Count(string(f.source), tc.old) != 1 {
				t.Fatalf("%s: edit site %q is not unique", tc.row, tc.old)
			}
			f.source = []byte(strings.Replace(string(f.source), tc.old, tc.new, 1))
			if got := replayCase(context.Background(), f); got.Status == matched {
				t.Errorf("%s: %q -> %q still matches", tc.row, tc.old, tc.new)
			}
		}
	}
}
