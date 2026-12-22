package main

import (
	"context"
	"os"
	"strings"
	"testing"
	"time"
)

// Pin which functions carry each row, so none can regress or turn green
// without its own functions, or its exact type error, being decided.
func TestArrayMatrixMatchesOnlyDecidedRows(t *testing.T) {
	c, err := loadArraysCorpus(os.DirFS("../../docs/parity-arrays"))
	if err != nil {
		t.Fatal(err)
	}
	r := replay(context.Background(), c, time.Minute)
	want := map[string]map[string]string{
		"arrays-array-index-fail5":       {"foo": counterexample},
		"arrays-array-index-simple3":     {"test1": proved, "test2": proved, "test3": proved, "test4": proved},
		"arrays-array-index-simple4":     {"test1": proved, "test2": proved, "test3": proved, "test4": proved},
		"arrays-array-index-simple8":     {"test1": proved, "test2": proved},
		"arrays-array-ownership-simple1": {"test1": proved, "test2": proved, "test3": proved, "test5": proved, "test6": proved},
		"arrays-array-ownership-fail1":   {},
	}
	for _, row := range r.Cases {
		functions, ok := want[row.ID]
		if !ok || row.Status != matched || len(row.Observed) != len(functions) {
			t.Errorf("%s: want matched with %d functions: %+v", row.ID, len(functions), row)
		}
		for _, got := range row.Observed {
			if functions[got.Function] != got.Verdict {
				t.Errorf("%s: %s: unexpected %s", row.ID, got.Function, got.Verdict)
			}
		}
		if row.ID == "arrays-array-ownership-fail1" {
			at := position{row.Path, 9, 15}
			if len(row.Diagnostics) != 1 || row.Diagnostics[0].Kind != "type_error" || row.Diagnostics[0].Position != at {
				t.Errorf("want one type error at %+v, got %+v", at, row.Diagnostics)
			}
		}
	}
	if !r.Complete || len(r.Cases) != 6 {
		t.Errorf("array inventory changed: %+v", r.Counts)
	}
}

// The pinned negative's verdict label is broader than its diagnostic. Neither
// another diagnostic, another site, nor a proof may satisfy it.
func TestArrayOwnershipNegativeNeedsItsExactTypeError(t *testing.T) {
	src, err := os.ReadFile("../../docs/parity-arrays/reference/array-ownership-fail1.gobra")
	if err != nil {
		t.Fatal(err)
	}
	typeError := diagnostic{Kind: "type_error", Line: 9}
	for _, tc := range []struct {
		name, old, new, verdict string
		want                    []diagnostic
		status                  string
	}{
		{"exact", "", "", "verification-failure", []diagnostic{typeError}, matched},
		{"wrong line", "", "", "verification-failure", []diagnostic{{Kind: "type_error", Line: 7}}, mismatch},
		{"assertion failure expected", "", "", "verification-failure", []diagnostic{{Kind: "assert_error:assertion_error", Line: 9}}, unported},
		{"one site missing", "", "", "verification-failure", []diagnostic{typeError, {Kind: "type_error", Line: 10}}, mismatch},
		{"reference verified", "", "", "verified", nil, mismatch},
		{"shared array is accepted", "var a [4]int", "var a@ [4]int", "verification-failure", []diagnostic{typeError}, unported},
		{"permission failure is not a type error", "var a [4]int\n  //:: ExpectedOutput(type_error)\n  assert ", "var a@ [4]int\n\n  assert acc(&a[2]) && ", "verification-failure", []diagnostic{typeError}, unported},
		{"permission failure is not an assertion failure", "var a [4]int\n  //:: ExpectedOutput(type_error)\n  assert ", "var a@ [4]int\n\n  assert acc(&a[2]) && ", "verification-failure", []diagnostic{{Kind: "assert_error:assertion_error", Line: 9}}, mismatch},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if tc.old != "" && strings.Count(string(src), tc.old) != 1 {
				t.Fatal("edit site is not unique")
			}
			text := strings.Replace(string(src), tc.old, tc.new, 1)
			got := replayCase(context.Background(), fixture{ID: "x", Path: "reference/x.gobra", source: []byte(text), Reference: &reference{Verdict: tc.verdict, Diagnostics: tc.want}})
			if got.Status != tc.status {
				t.Fatalf("want %s, got %+v", tc.status, got)
			}
		})
	}
}
