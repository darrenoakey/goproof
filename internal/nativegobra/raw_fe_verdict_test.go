package nativegobra_test

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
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

// TestSharedExecutorVerdicts runs whole functions. The false assertions in
// hiding.gobra would be proved if an inner name overwrote the one it hides.
func TestSharedExecutorVerdicts(t *testing.T) {
	for _, row := range []struct {
		file    string
		refuted map[string]bool
	}{
		{"hiding.gobra", map[string]bool{"hiding.parameter": true, "hiding.header": true}},
		{"values.gobra", nil},
	} {
		src, err := os.ReadFile(filepath.Join("..", "..", "docs", "parity-lanes", "frontend", "own", row.file))
		if err != nil {
			t.Fatal(err)
		}
		p, err := front.LoadGobraPackage([]front.PackageSource{{Name: row.file, Src: src}}, front.PackageOptions{})
		if err != nil {
			t.Fatalf("%s: %v", row.file, err)
		}
		if len(p.Outside) != 0 || len(p.Functions) == 0 {
			t.Fatalf("%s: %d functions, outside %v", row.file, len(p.Functions), p.Outside)
		}
		prover := nativegobra.NewProver(p.Functions)
		for _, f := range p.Functions {
			want := "proved"
			if row.refuted[f.Name] {
				want = "counterexample"
			}
			if out := prover.Prove(context.Background(), f.Name); out.Status != want {
				t.Errorf("%s: %s (%s), want %s", f.Name, out.Status, out.Reason, want)
			}
		}
	}
}

// callVerdicts checks every function of a fixture. refuted has Gobra's id for those
// that are wrong themselves; blocked are those that only rely on such a function.
func callVerdicts(t *testing.T, file string, count int, refuted map[string]string, blocked ...string) {
	t.Helper()
	src, err := os.ReadFile(filepath.Join("..", "..", "docs", "parity-lanes", "frontend", "own", file))
	if err != nil {
		t.Fatal(err)
	}
	p, err := front.LoadGobraPackage([]front.PackageSource{{Name: file, Src: src}}, front.PackageOptions{})
	if err != nil {
		t.Fatal(err)
	}
	if len(p.Functions) != count || len(p.Outside) != 0 {
		t.Fatalf("%d functions, want %d; outside: %v", len(p.Functions), count, p.Outside)
	}
	prover := nativegobra.NewProver(p.Functions)
	for _, f := range p.Functions {
		out := prover.Prove(context.Background(), f.Name)
		switch want, wrong := refuted[f.Name]; {
		case slices.Contains(blocked, f.Name):
			if out.Status == "proved" || out.Status == "counterexample" {
				t.Errorf("%s: %s (%s), want undecided", f.Name, out.Status, out.Reason)
			}
		case wrong:
			if out.Status != "counterexample" || nativegobra.GobraError(out) != want {
				t.Errorf("%s: %s %s (%s), want %s", f.Name, out.Status, nativegobra.GobraError(out), out.Reason, want)
			}
		case out.Status != "proved":
			t.Errorf("%s: %s (%s), want proved", f.Name, out.Status, out.Reason)
		}
	}
}

func TestSharedCalls(t *testing.T) {
	callVerdicts(t, "calls.gobra", 22, map[string]string{
		"calls.badArgument":     "precondition_error:assertion_error",
		"calls.badPureArgument": "precondition_error:assertion_error",
		"calls.onlyTheContract": "assert_error:assertion_error",
		"calls.same":            "function_termination_error",
		"calls.mayNotEnd":       "function_termination_error",
		"calls.badContract":     "postcondition_error:assertion_error",
		"calls.three":           "function_termination_error",
		"calls.meaningless":     "precondition_error:assertion_error",
	}, "calls.trustsBadContract", "calls.four", "calls.callsMeaningless")
}

// TestSharedPureReads needs the heap lane's rules too. A pure function asks for read
// access only, whatever amount its requires has, and may assume no more.
func TestSharedPureReads(t *testing.T) {
	callVerdicts(t, "pure_heap.gobra", 9, map[string]string{
		"pureheap.withoutPermission": "precondition_error:permission_error",
		"pureheap.distinct":          "postcondition_error:assertion_error",
		"pureheap.wrongValue":        "assert_error:assertion_error",
	}, "pureheap.usesDistinct")
}

// TestSharedCallsWithPermissions needs the heap lane's rules for acc and *p.
func TestSharedCallsWithPermissions(t *testing.T) {
	callVerdicts(t, "calls_heap.gobra", 7, map[string]string{
		"callsheap.readsWhatWasGivenAway": "assert_error:permission_error",
		"callsheap.givesItAwayTwice":      "precondition_error:permission_error",
		"callsheap.keepsTheOldValue":      "assert_error:assertion_error",
	})
}

// TestSharedVariables needs the heap lane's memory for variables declared with @.
func TestSharedVariables(t *testing.T) {
	callVerdicts(t, "shared.gobra", 7, map[string]string{
		"shared.keepsTheOldValue":   "assert_error:assertion_error",
		"shared.forgottenByTheLoop": "assert_error:assertion_error",
		"shared.otherField":         "assert_error:assertion_error",
	})
}

// TestSharedRecursion: a recursive pure function is proved by induction over its measure,
// and one whose measure does not decrease gives its callers nothing. In
// outside the measure is fine, since 0 is a bound for n itself, and the requires fails.
// wrongEnsures is wrong upstream and undecided here: its point mentions the inner call.
func TestSharedRecursion(t *testing.T) {
	callVerdicts(t, "recursion.gobra", 9, map[string]string{
		"recursion.forever":   "pure_function_termination_error",
		"recursion.unbounded": "pure_function_termination_error",
		"recursion.outside":   "precondition_error:assertion_error",
	}, "recursion.notKnown", "recursion.fromForever", "recursion.wrongEnsures")
}

// TestSharedWildcardMeasure: decreases _ is assumed, so nothing is asked of its calls
// (finding X4).
func TestSharedWildcardMeasure(t *testing.T) {
	callVerdicts(t, "wildcard.gobra", 4, map[string]string{"wildcard.promises": "function_termination_error"})
}

// TestSharedInterfaceCalls: a call through an interface is asked first whether it ends,
// then whether its receiver is nil (finding X3). The fifth function is the contract of m.
func TestSharedInterfaceCalls(t *testing.T) {
	callVerdicts(t, "interface_calls.gobra", 5, map[string]string{
		"interfacecalls.promises":    "function_termination_error",
		"interfacecalls.assumed":     "precondition_error:receiver_is_nil_error",
		"interfacecalls.nilReceiver": "precondition_error:receiver_is_nil_error",
	})
}

// TestSharedIntegers: every integer type is the unbounded one for Gobra without --overflow
// (request 20 of the types lane). Only the dynamic type of an interface tells them apart.
func TestSharedIntegers(t *testing.T) {
	callVerdicts(t, "integers.gobra", 11, map[string]string{
		"integers.upperBound": "assert_error:assertion_error",
		"integers.lowerBound": "assert_error:assertion_error",
		"integers.sameNumber": "assert_error:assertion_error",
		"integers.mayNotEnd":  "function_termination_error",
	})
}

// TestBitsAreNotFolded: Gobra computes 1 | 2 in the declaration of a constant only
// (Desugar.scala:565). In code nothing is known of it, so nothing here may be proved.
func TestBitsAreNotFolded(t *testing.T) {
	for _, claim := range []string{
		"1 | 2 == 3", "1 & 3 == 1", "3 ^ 1 == 2", "3 &^ 1 == 2", "1 << 3 == 8", "8 >> 1 == 4", "^uint8(1) == 254", "^5 == -6",
		"(1 | 2) + 1 == 4", "int8(1 | 2) == 3", "-(1 | 2) == -3", "(1 | 2) * 2 < 7",
	} {
		src := []byte("package p\n\nfunc f() {\n\tassert " + claim + "\n}\n")
		p, err := front.LoadGobraPackage([]front.PackageSource{{Name: "p.gobra", Src: src}}, front.PackageOptions{})
		if err != nil {
			t.Errorf("%s: %v", claim, err)
			continue
		}
		for _, f := range p.Functions {
			if out := nativegobra.NewProver(p.Functions).Prove(context.Background(), f.Name); out.Status == "proved" {
				t.Errorf("%s is proved", claim)
			}
		}
	}
}

// TestSharedBits: the operations on bits are functions of which nothing is known, but for
// a shift count, which must not be negative.
func TestSharedBits(t *testing.T) {
	callVerdicts(t, "bits.gobra", 12, map[string]string{
		"bits.literals":         "assert_error:assertion_error",
		"bits.inASum":           "assert_error:assertion_error",
		"bits.otherOrder":       "assert_error:assertion_error",
		"bits.otherOperation":   "assert_error:assertion_error",
		"bits.complement":       "assert_error:assertion_error",
		"bits.negativeCount":    "shift_precondition_error",
		"bits.negativeAssigned": "shift_precondition_error",
	})
}

// TestSharedChoices: c ? a : b, old of a pointer and === of slices. Each side of a choice
// is evaluated under its own condition.
func TestSharedChoices(t *testing.T) {
	callVerdicts(t, "choices.gobra", 10, map[string]string{
		"choices.otherSequence": "assert_error:assertion_error",
		"choices.noCondition":   "assignment_error:seq_index_negative_error",
		"choices.otherPointer":  "postcondition_error:assertion_error",
		"choices.otherSlices":   "assert_error:assertion_error",
		"choices.notTheSame":    "assert_error:assertion_error",
	})
}

// TestSharedVerdictsUpstream: unchanged upstream files, whose errors come from their
// annotations (pin_verdicts.py). Those in open also need what other lanes are writing.
// They may be undecided, but not decided otherwise.
func TestSharedVerdictsUpstream(t *testing.T) {
	root := filepath.Join("..", "..", "docs", "parity-lanes", "frontend")
	b, err := os.ReadFile(filepath.Join(root, "manifest_verdicts.json"))
	if err != nil {
		t.Fatal(err)
	}
	var m struct {
		Rows []struct {
			File, SHA256 string
			Errors       []struct {
				Line int
				ID   string
			}
		}
	}
	if err := json.Unmarshal(b, &m); err != nil || len(m.Rows) != 13 {
		t.Fatalf("%d files, %v", len(m.Rows), err)
	}
	open := []string{"examples/tutorial-examples/ghost-code.gobra", "issues/000182.gobra", "features/options/options-nested-maps.gobra"}
	for _, row := range m.Rows {
		path := filepath.Join(root, "upstream", filepath.FromSlash(row.File))
		src, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		if sum := sha256.Sum256(src); hex.EncodeToString(sum[:]) != row.SHA256 {
			t.Errorf("%s is not the pinned file", row.File)
		}
		var sites []string
		for _, e := range row.Errors {
			sites = append(sites, fmt.Sprintf("%s:%d %s", filepath.Base(path), e.Line, e.ID))
		}
		want := "proved"
		if slices.Sort(sites); len(sites) != 0 {
			want = strings.Join(sites, ", ")
		}
		switch got, reason := decideFlow(t, path, nil); {
		case got == want:
		case got == "undecided" && slices.Contains(open, row.File):
			t.Logf("%s: undecided: %s", row.File, reason)
		default:
			t.Errorf("%s: %s (%s), want %s", row.File, got, reason, want)
		}
	}
}
