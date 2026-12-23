package nativegobra_test

import (
	"context"
	"os"
	"path/filepath"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// The controls of docs/parity-lanes/types/own, written before the lowering of struct
// and array values. Each wrong function would be proved if a write to one part changed
// another, if a copy were the same variable, if == left out a part, or if a loop kept
// what it writes. Not compiled.

func TestStructValues(t *testing.T) {
	callVerdicts(t, "../../types/own/structs.gobra", 17, map[string]string{
		"structs.otherField":        "assert_error:assertion_error",
		"structs.copied":            "assert_error:assertion_error",
		"structs.sameWithOneOther":  "assert_error:assertion_error",
		"structs.oneFieldIsNotAll":  "assert_error:assertion_error",
		"structs.nestedOther":       "assert_error:assertion_error",
		"structs.arbitrary":         "assert_error:assertion_error",
		"structs.ghostFieldInGhost": "assert_error:assertion_error",
	})
}

func TestArrayValues(t *testing.T) {
	callVerdicts(t, "../../types/own/arrays.gobra", 17, map[string]string{
		"arrays.otherElement":       "assert_error:assertion_error",
		"arrays.maybeTheSame":       "assert_error:assertion_error",
		"arrays.negative":           "assignment_error:seq_index_negative_error",
		"arrays.beyond":             "assignment_error:seq_index_exceeds_length_error",
		"arrays.beyondInside":       "assert_error:seq_index_negative_error",
		"arrays.copied":             "assert_error:assertion_error",
		"arrays.oneElementIsNotAll": "assert_error:assertion_error",
		"arrays.ofStructsOther":     "assert_error:assertion_error",
		"arrays.arbitrary":          "assert_error:assertion_error",
	})
}

// refusedAndProved checks a fixture in which exactly the functions in refused must be
// refused, and those in want have the given verdict.
func refusedAndProved(t *testing.T, file string, refused map[string]bool, want map[string]string) {
	t.Helper()
	src, err := os.ReadFile(filepath.Join("..", "..", "docs", "parity-lanes", "types", "own", file))
	if err != nil {
		t.Fatal(err)
	}
	p, err := front.LoadGobraPackage([]front.PackageSource{{Name: file, Src: src}}, front.PackageOptions{})
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range p.Outside {
		if !refused[f.Name] {
			t.Errorf("%s is refused: %s", f.Name, f.Reason)
		}
		delete(refused, f.Name)
	}
	for name := range refused {
		t.Errorf("%s is not refused", name)
	}
	prover := nativegobra.NewProver(p.Functions)
	for name, status := range want {
		if out := prover.Prove(context.Background(), name); out.Status != status {
			t.Errorf("%s: %s (%s), want %s", name, out.Status, out.Reason, status)
		}
	}
}

// TestZeroSizePointers: Go does not say whether two pointers to a type of size zero are
// equal, and Gobra gives the comparison an unknown value unless one is nil (review T54).
// The functions that make one have to be refused; proved or refuted would both be wrong.
func TestZeroSizePointers(t *testing.T) {
	refusedAndProved(t, "pointers.gobra", map[string]bool{
		"pointers.sameZeroSize": true, "pointers.differZeroSize": true, "pointers.sameZeroSizeNested": true,
		"pointers.sameZeroSizeGhost": true, "pointers.inAnArray": true, "pointers.inAnArrayOfStructs": true,
	}, map[string]string{"pointers.bothNil": "proved", "pointers.oneIsNil": "counterexample", "pointers.noElements": "proved", "pointers.withASize": "proved"})
}

// TestArraysInMemory: review-2, P19.
func TestArraysInMemory(t *testing.T) {
	refusedAndProved(t, "arrays_memory.gobra", map[string]bool{
		"arraysmemory.shared": true, "arraysmemory.behindAPointer": true, "arraysmemory.bothShared": true,
	}, map[string]string{"arraysmemory.values": "proved", "arraysmemory.ghostField": "proved"})
}
