package main

import (
	"bytes"
	"context"
	"encoding/json"
	"strings"
	"testing"
)

func TestStrictReportsAllPinnedCases(t *testing.T) {
	var stdout, stderr bytes.Buffer
	if code := run(context.Background(), []string{"-fixtures", fixtureRoot, "-json"}, &stdout, &stderr); code != 0 {
		t.Fatalf("exit %d, want 0 for all pinned rows: %s\n%s", code, stdout.String(), stderr.String())
	}
	var r report
	if err := json.Unmarshal(stdout.Bytes(), &r); err != nil {
		t.Fatal(err)
	}
	if !r.Complete || len(r.Cases) != 25 || r.Counts[matched] != 25 {
		t.Fatalf("invalid strict report: complete=%v cases=%d", r.Complete, len(r.Cases))
	}
	checked := map[string]bool{
		"native-increment-overflow": true, "native-increment-safe": true, "native-increment-int32": true,
		"native-assertion": true, "native-old": true, "native-constant-bitwise": true, "native-heap-half-read": true, "native-heap-half-write": true,
		"native-scalar-loop": true, "native-scalar-loop-unestablished": true, "ref-silicon": true, "ref-carbon": true, "ref-overflow_int32": true, "ref-forall-simple2": true, "ref-simple1": true, "ref-subexpression_overflow": true, "ref-defer-simple-01": true, "ref-unused-result": true, "ref-bitwise-or-assign": true, "ref-bitwise-operators-fail1": true, "ref-bitwise-operators-const-simple1": true, "ref-bitwise-operators-const-fail1": true, "ref-integer_bitwise_rejected": true, "ref-loops-ghost-simple1": true, "ref-overflow_int64": true,
	}
	for _, row := range r.Cases {
		if row.Reference != nil && row.Status == matched && !checked[row.ID] {
			t.Errorf("raw reference was incorrectly marked matched: %s", row.ID)
		}
		if checked[row.ID] {
			delete(checked, row.ID)
			if row.Status != matched {
				t.Errorf("expected match %s: %s, %s", row.ID, row.Status, row.Detail)
			}
		}
	}
	if len(checked) != 0 {
		t.Fatalf("checked controls missing: %v", checked)
	}
	stdout.Reset()
	if code := run(context.Background(), []string{"-fixtures", fixtureRoot}, &stdout, &stderr); code != 0 {
		t.Fatalf("text report exit %d: %s", code, stderr.String())
	}
	for _, row := range r.Cases {
		if !strings.Contains(stdout.String(), row.ID+" ["+row.Category+"]") {
			t.Errorf("text report did not include %s [%s]", row.ID, row.Category)
		}
	}
}

func TestMissingCaseFailsBeforeReplay(t *testing.T) {
	root := copyCorpus(t)
	removeFixture(t, root, "reference/silicon.gobra")
	var stdout, stderr bytes.Buffer
	if code := run(context.Background(), []string{"-fixtures", root, "-json"}, &stdout, &stderr); code != 2 || stdout.Len() != 0 || !strings.Contains(stderr.String(), "reference/silicon.gobra") {
		t.Fatalf("exit %d: %s\n%s", code, stdout.String(), stderr.String())
	}
}
