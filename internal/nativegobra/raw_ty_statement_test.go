package nativegobra_test

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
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

func TestStrings(t *testing.T) {
	const wrong, undefined = "assert_error:assertion_error", "precondition_error:assertion_error"
	callVerdicts(t, "../../types/own/strings.gobra", 20, map[string]string{
		"strings.otherLiteral": wrong,
		"strings.sameLength":   wrong,
		"strings.otherOrder":   wrong,
		"strings.allBefore":    wrong,
		"strings.otherByte":    wrong,
		"strings.beyond":       undefined,
		"strings.negative":     undefined,
		"strings.badPart":      undefined,
		"strings.otherPart":    wrong,
		"strings.otherName":    wrong,
		"strings.inALoop":      wrong,
	})
	pinnedVerdicts(t, "strings", map[string]string{
		"string-conv-simple1.gobra": "[]byte(s) and quantified permission",
		"strings0.gobra":            "[]byte(s), and a string in memory",
	})
}

// TestStringConstants: a named constant has the value of its whole expression, and nothing
// else is folded (review T73). It needs the second hunk of REQUESTS.md, 20.
func TestStringConstants(t *testing.T) {
	const wrong = "assert_error:assertion_error"
	callVerdicts(t, "../../types/own/stringconstants.gobra", 4, map[string]string{
		"stringconstants.wrongValue": wrong,
		"stringconstants.notFolded":  wrong,
		"stringconstants.hidden":     wrong,
	})
}

// TestSizedIntegers needs the hunks of docs/parity-lanes/types/REQUESTS.md, 20. A bound
// that is stated where Gobra states none would prove one of the first five functions.
func TestSizedIntegers(t *testing.T) {
	const wrong = "assert_error:assertion_error"
	callVerdicts(t, "../../types/own/sized.gobra", 15, map[string]string{
		"sized.noUpperBound":         wrong,
		"sized.noLowerBound":         wrong,
		"sized.noBoundInAField":      wrong,
		"sized.noBoundInAQuantifier": wrong,
		"sized.noBoundInAnArray":     wrong,
		"sized.otherValue":           wrong,
		"sized.inALoop":              wrong,
		"sized.calls":                wrong,
	})
	pinnedVerdicts(t, "sized integer values", map[string]string{
		"conversion-simple01.gobra":    "[]byte(s)",
		"iota-simple-02.gobra":         "strings as results of a switch",
		"range-fail2.gobra":            "a slice in memory",
		"000339.gobra":                 "<<= and +=",
		"overflow_int32.gobra":         "--overflow",
		"overflow_int64.gobra":         "--overflow",
		"subexpression_overflow.gobra": "--overflow",
		"000157-4.gobra":               "--overflow",
	})
}

// TestSizedIntegersWithOverflow: with --overflow the bounds are asked for and assumed, which
// the shared executor does not do. So nothing may be decided there about these functions.
func TestSizedIntegersWithOverflow(t *testing.T) {
	const src = "package p\n\nfunc f(x uint8) (y uint8) {\n\treturn x + 1\n}\n"
	p, err := front.LoadGobraPackage([]front.PackageSource{{Name: "p.gobra", Src: []byte(src)}}, front.PackageOptions{RawOptions: front.RawOptions{Overflow: true}})
	if err != nil {
		return
	}
	prover := nativegobra.NewProver(p.Functions)
	for _, f := range p.Functions {
		if out := prover.Prove(context.Background(), f.Name); out.Status == "proved" {
			t.Errorf("%s is proved, but x + 1 may overflow", f.Name)
		}
	}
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
			case !sameSites(got, want):
				t.Errorf("%s: %s (%s), want %s", base, got, reason, want)
			}
		}
	}
	if !found {
		t.Fatalf("no slice %q is pinned", slice)
	}
}

// sameSites compares sites with ids as Silver's test library does: an annotation without
// a reason, such as assert_error, stands for every reason.
func sameSites(got, want string) bool {
	g, w := strings.Split(got, ", "), strings.Split(want, ", ")
	return slices.EqualFunc(g, w, func(g, w string) bool { return g == w || strings.HasPrefix(g, w+":") })
}
