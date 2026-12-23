package nativegobra_test

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// Controls of docs/parity-lanes/types/own for statements and values of this lane, each
// written before the code. Not compiled.

func TestAssignSuchThat(t *testing.T) {
	const none = "assign_such_that_error:assign_such_that_no_witness_error"
	callVerdicts(t, "../../types/own/suchthat.gobra", 12, map[string]string{
		"suchthat.onlyTheCondition":     "assert_error:assertion_error",
		"suchthat.noneFits":             none,
		"suchthat.onlySometimes":        none,
		"suchthat.twice":                "assert_error:assertion_error",
		"suchthat.hiding":               "assert_error:assertion_error",
		"suchthat.inALoop":              "assert_error:assertion_error",
		"suchthat.eachTimeAnother":      "assert_error:assertion_error",
		"suchthat.hasNoValueEverywhere": none,
	})
	pinnedVerdicts(t, "assign such that", nil)
}

// pinnedVerdicts compares the unchanged upstream files of a slice of PINS.json with the
// annotations in them. open names those that may stay undecided, with the reason; a
// verdict that differs is an error for them too.
func pinnedVerdicts(t *testing.T, slice string, open map[string]string) {
	t.Helper()
	docs := filepath.Join("..", "..", "docs", "parity-lanes", "types")
	raw, err := os.ReadFile(filepath.Join(docs, "PINS.json"))
	if err != nil {
		t.Fatal(err)
	}
	var pins struct {
		Slices []struct {
			Slice string
			Files []struct {
				Path        string
				Annotations []struct {
					Target      int
					Annotations []struct{ ID string }
				}
			}
		}
	}
	if err := json.Unmarshal(raw, &pins); err != nil {
		t.Fatal(err)
	}
	found := false
	for _, s := range pins.Slices {
		if s.Slice != slice {
			continue
		}
		found = true
		for _, f := range s.Files {
			base := filepath.Base(f.Path)
			var sites []string
			for _, a := range f.Annotations {
				for _, x := range a.Annotations {
					sites = append(sites, fmt.Sprintf("%s:%d %s", base, a.Target, x.ID))
				}
			}
			slices.Sort(sites)
			want := strings.Join(slices.Compact(sites), ", ")
			if want == "" {
				want = "proved"
			}
			got, reason := decideFlow(t, filepath.Join(docs, "upstream", filepath.FromSlash(f.Path)), nil)
			switch {
			case got == "undecided" && open[base] != "":
				t.Logf("%s: undecided (%s): %s", base, open[base], reason)
			case got != want:
				t.Errorf("%s: %s (%s), want %s", base, got, reason, want)
			}
		}
	}
	if !found {
		t.Fatalf("no slice %q is pinned", slice)
	}
}
