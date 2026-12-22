package main

import (
	"context"
	"os"
	"testing"
	"time"
)

// The permission matrix is incomplete. Pin exactly which rows match and which
// functions carry them, so no row can regress or turn green unnoticed.
func TestPermissionMatrixMatchesOnlyDecidedRows(t *testing.T) {
	c, err := loadPermissionsCorpus(os.DirFS("../../docs/parity-permissions"))
	if err != nil {
		t.Fatal(err)
	}
	r := replay(context.Background(), c, time.Minute)
	want := map[string]map[string]string{
		"permissions-fields-simple1": {"main": proved, "test": proved},
	}
	for _, row := range r.Cases {
		functions, ok := want[row.ID]
		if !ok {
			if row.Status != unsupported && row.Status != unknown {
				t.Errorf("%s: want no decision, got %s: %s", row.ID, row.Status, row.Detail)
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
	if r.Complete || r.Counts[matched] != len(want) || len(r.Cases) != 14 {
		t.Errorf("permission inventory changed: %+v", r.Counts)
	}
}
