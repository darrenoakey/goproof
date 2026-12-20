package main

import (
	"encoding/json"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const fixtureRoot = "../../docs/parity-fixtures"

func TestCorpusPin(t *testing.T) {
	c, err := loadCorpus(os.DirFS(fixtureRoot))
	if err != nil {
		t.Fatal(err)
	}
	if got := len(c.Cases); got != 25 {
		t.Fatalf("loaded %d cases, want 25", got)
	}
	for _, test := range []struct {
		name, match string
		change      func(*testing.T, string)
	}{
		{"missing manifest", "manifest.json", func(t *testing.T, root string) { removeFixture(t, root, "manifest.json") }},
		{"missing original", "reference/silicon.gobra", func(t *testing.T, root string) { removeFixture(t, root, "reference/silicon.gobra") }},
		{"missing adaptation", "native/assertion.go.txt", func(t *testing.T, root string) { removeFixture(t, root, "native/assertion.go.txt") }},
		{"missing historical evidence", "historical-smoke.txt", func(t *testing.T, root string) { removeFixture(t, root, "historical-smoke.txt") }},
		{"shortened inventory", "manifest.json: pin mismatch", func(t *testing.T, root string) {
			short := c
			short.Cases = short.Cases[:len(short.Cases)-1]
			b, err := json.Marshal(short)
			if err != nil {
				t.Fatal(err)
			}
			writeFixture(t, root, "manifest.json", b)
		}},
		{"changed fixture", "native/old.go.txt: pin mismatch", func(t *testing.T, root string) {
			writeFixture(t, root, "native/old.go.txt", []byte("package fixture\n"))
		}},
		{"unlisted fixture", "unlisted fixture: native/unlisted.go.txt", func(t *testing.T, root string) {
			writeFixture(t, root, "native/unlisted.go.txt", []byte("package fixture\n"))
		}},
	} {
		t.Run(test.name, func(t *testing.T) {
			root := copyCorpus(t)
			test.change(t, root)
			if _, err := loadCorpus(os.DirFS(root)); err == nil || !strings.Contains(err.Error(), test.match) {
				t.Fatalf("wanted %q, got %v", test.match, err)
			}
		})
	}
}

func copyCorpus(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	original := os.DirFS(fixtureRoot)
	if err := fs.WalkDir(original, ".", func(p string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		b, err := fs.ReadFile(original, p)
		if err != nil {
			return err
		}
		writeFixture(t, root, p, b)
		return nil
	}); err != nil {
		t.Fatal(err)
	}
	return root
}

func removeFixture(t *testing.T, root, name string) {
	t.Helper()
	if err := os.Remove(filepath.Join(root, name)); err != nil {
		t.Fatal(err)
	}
}

func writeFixture(t *testing.T, root, name string, b []byte) {
	t.Helper()
	p := filepath.Join(root, name)
	if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(p, b, 0o600); err != nil {
		t.Fatal(err)
	}
}
