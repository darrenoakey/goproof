package main

import (
	"context"
	"os"
	"testing"
	"time"
)

// The array matrix is still incomplete. Pin exactly which rows match and
// which functions carry them, so a row can neither regress nor turn green
// without its own functions being decided.
func TestArrayMatrixMatchesOnlyDecidedRows(t *testing.T) {
	c, err := loadArraysCorpus(os.DirFS("../../docs/parity-arrays"))
	if err != nil {
		t.Fatal(err)
	}
	r := replay(context.Background(), c, time.Minute)
	want := map[string]map[string]string{
		"arrays-array-index-fail5":   {"foo": counterexample},
		"arrays-array-index-simple4": {"test1": proved, "test2": proved, "test3": proved, "test4": proved},
		"arrays-array-index-simple3": {"test1": proved, "test2": proved, "test3": proved, "test4": proved},
	}
	for _, row := range r.Cases {
		functions, ok := want[row.ID]
		if !ok {
			if row.Status != unsupported {
				t.Errorf("%s: want unsupported, got %s: %s", row.ID, row.Status, row.Detail)
			}
			continue
		}
		if row.Status != matched || len(row.Observed) != len(functions) {
			t.Errorf("%s: want matched with %d functions: %+v", row.ID, len(functions), row)
		}
		for _, got := range row.Observed {
			if functions[got.Function] != got.Verdict {
				t.Errorf("%s: %s: unexpected %s", row.ID, got.Function, got.Verdict)
			}
		}
	}
	if r.Complete || r.Counts[matched] != len(want) || len(r.Cases) != 6 {
		t.Errorf("array inventory changed: %+v", r.Counts)
	}
}
