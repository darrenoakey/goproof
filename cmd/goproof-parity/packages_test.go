package main

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"testing"
)

// The pinned multi-file rows are a matrix like the others: every row must
// match, exactly as its annotations say, for exit 0.
func TestPinnedPackageRowsMatch(t *testing.T) {
	var stdout, stderr bytes.Buffer
	if code := run(context.Background(), []string{"-packages", "-fixtures", "../../docs/parity-packages", "-json"}, &stdout, &stderr); code != 0 {
		t.Fatalf("exit %d: %s\n%s", code, stdout.String(), stderr.String())
	}
	var r report
	if err := json.Unmarshal(stdout.Bytes(), &r); err != nil {
		t.Fatal(err)
	}
	if !r.Complete || len(r.Cases) != 21 || r.Counts[matched] != 21 {
		t.Fatalf("invalid report: complete=%v cases=%d counts=%v", r.Complete, len(r.Cases), r.Counts)
	}
	proved, typeErrors, refuted := 0, 0, 0
	for _, row := range r.Cases {
		switch row.Reference.Verdict {
		case "verified":
			proved++
		case "type-error":
			typeErrors++
		case "verification-failure":
			refuted++
		}
	}
	if proved != 10 || typeErrors != 10 || refuted != 1 {
		t.Fatalf("rows: %d verified, %d type errors, %d verification failures; want 10, 10, 1", proved, typeErrors, refuted)
	}
}

// A changed pinned file is refused before anything is replayed.
func TestPackagesPinMismatchFailsClosed(t *testing.T) {
	root := copyCorpus(t)
	if err := os.MkdirAll(root+"/reference/same_package/basic", 0o755); err != nil {
		t.Fatal(err)
	}
	b, err := os.ReadFile("../../docs/parity-packages/manifest.json")
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(root+"/manifest.json", b, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(root+"/reference/same_package/basic/same-package1a.gobra", []byte("package pkg\n\nfunc foo() {\n}\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	var stdout, stderr bytes.Buffer
	if code := run(context.Background(), []string{"-packages", "-fixtures", root}, &stdout, &stderr); code != 2 || stdout.Len() != 0 {
		t.Fatalf("exit %d, stdout %q, stderr %q", code, stdout.String(), stderr.String())
	}
}
