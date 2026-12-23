package front

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"go/token"
	"os"
	"path/filepath"
	"slices"
	"testing"
)

// Every file pinned for typing gets type errors on the lines that upstream
// annotates, and on no other. A refused file fails the test.
func TestAbsTypingAsAnnotated(t *testing.T) {
	const dir = "../../../docs/parity-lanes/abstraction"
	b, err := os.ReadFile(filepath.Join(dir, "manifest.json"))
	if err != nil {
		t.Fatal(err)
	}
	var m struct {
		Typing []struct {
			Path   string `json:"path"`
			SHA256 string `json:"sha256"`
			Part   string `json:"part"`
			Errors []int  `json:"type_errors"`
		} `json:"typing"`
	}
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	if len(m.Typing) == 0 {
		t.Fatal("the manifest lists no files")
	}
	for _, r := range m.Typing {
		t.Run(r.Part+"/"+filepath.Base(r.Path), func(t *testing.T) {
			src, err := os.ReadFile(filepath.Join(dir, r.Path))
			if err != nil {
				t.Fatal(err)
			}
			if sum := sha256.Sum256(src); hex.EncodeToString(sum[:]) != r.SHA256 {
				t.Fatal("the file is not the pinned one")
			}
			f, err := parseGobra(token.NewFileSet(), filepath.Base(r.Path), src)
			if err != nil {
				t.Fatalf("not parsed: %v", err)
			}
			c, err := feCheckFile(f)
			if err != nil {
				t.Fatalf("refused: %v", err)
			}
			var got []int
			for _, i := range c.issues {
				got = append(got, i.Position.Line)
			}
			if !slices.Equal(got, r.Errors) {
				t.Errorf("type errors on lines %v, want %v: %v", got, r.Errors, c.issues)
			}
		})
	}
}
