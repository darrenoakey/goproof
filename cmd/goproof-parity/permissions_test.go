package main

import (
	"context"
	"os"
	"strings"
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
		"permissions-fields-simple1":       {"main": proved, "test": proved},
		"permissions-fields-simple2":       {"constPerm": proved},
		"permissions-fields-simple3":       {"exprPerm": proved},
		"permissions-fields-fail1":         {"main": counterexample, "test": counterexample, "test2": counterexample},
		"permissions-fields-fail2":         {}, // two type errors
		"permissions-fields-fail3":         {"zeroDividend1": counterexample, "zeroDividend2": counterexample},
		"permissions-structs-simple3":      {"foo": counterexample},
		"permissions-tutorial-permissions": {"pair.incr": proved, "client1": proved, "client2": proved},
		"permissions-perm-simple1": {"test1": proved, "test2": proved, "test3": proved, "test4": proved, "test5": proved,
			"test6": proved, "test7": proved, "test8": proved, "getPerm": proved, "test9": proved},
		"permissions-perm-fail1": {"test1": counterexample, "test2": counterexample, "test3": counterexample, "test4": counterexample,
			"test5": counterexample, "test6": counterexample, "test7": counterexample, "test8": counterexample, "test9": counterexample,
			"test10": counterexample, "test11": counterexample, "test12": counterexample, "test13": counterexample, "test14": counterexample,
			"getPerm": proved, "test15": counterexample},
		"permissions-fields-wildcard-fail1": {"main": unknown, "test": counterexample}, // main is proved under test's contract only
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

// Edits to the pinned negatives. None may still match: not a missing or moved
// diagnostic, not another kind, and not a caller that is itself wrong.
func TestPermissionNegativesNeedTheirExactDiagnostics(t *testing.T) {
	c, err := loadPermissionsCorpus(os.DirFS("../../docs/parity-permissions"))
	if err != nil {
		t.Fatal(err)
	}
	rows := map[string]fixture{}
	for _, f := range c.Cases {
		rows[strings.TrimPrefix(f.ID, "permissions-")] = f
	}
	for _, tc := range []struct{ row, old, new string }{
		{"fields-fail1", "x := &cell{42};\n    assert x.val == 42\n    test(x)\n    test(x)", "x := &cell{42};\n    assert x.val == 42\n    test(x)\n"}, // main no longer fails
		{"fields-fail1", "assert false", "assert x.val == 42"},
		{"fields-fail1", "assert false", "x.val = 1"}, // another kind on the same line
		{"fields-fail2", "1/true", "1/1"},
		{"fields-fail2", "true/2", "(1/2)/2"},
		{"fields-fail3", "1/0", "1/1"},
		{"fields-wildcard-fail1", "x.val = 0", "assert x.val == 0"},
		{"fields-wildcard-fail1", "test(x)\n    assert x.val == 42", "test(x)\n    assert x.val == 41"}, // the blocked caller is wrong too
	} {
		f := rows[tc.row]
		if got := replayCase(context.Background(), f); got.Status != matched {
			t.Fatalf("%s: %+v", tc.row, got)
		}
		if strings.Count(string(f.source), tc.old) != 1 {
			t.Fatalf("%s: edit site %q is not unique", tc.row, tc.old)
		}
		f.source = []byte(strings.Replace(string(f.source), tc.old, tc.new, 1))
		if got := replayCase(context.Background(), f); got.Status == matched {
			t.Errorf("%s: %q -> %q still matches: %+v", tc.row, tc.old, tc.new, got)
		}
	}
}
