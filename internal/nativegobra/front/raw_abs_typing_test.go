package front

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"go/parser"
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

// The files in which q.P{..} is a constructor or a literal have no type error, also
// when predicates may be imported. They may be refused.
func TestAbsImportedConstructors(t *testing.T) {
	const flow = "../../../docs/parity-lanes/flow/reference/features/defunc"
	had, set := flowImportable["pred"]
	flowImportable["pred"] = true
	defer func() {
		if flowImportable["pred"] = had; !set {
			delete(flowImportable, "pred")
		}
	}()
	for _, path := range []string{
		filepath.Join(flow, "import-preds.gobra"),
		filepath.Join(flow, "import-preds-shadowed.gobra"),
		filepath.Join(flow, "import-preds-shadowed-mpred.gobra"),
		"../../../docs/parity-lanes/abstraction/controls/imported-literal.gobra",
	} {
		t.Run(filepath.Base(path), func(t *testing.T) {
			src, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			_, err = LoadGobraPackage([]PackageSource{{Name: filepath.Base(path), Src: src}}, PackageOptions{Include: []string{filepath.Join(flow, "includes")}})
			var typed *RawTypeErrors
			if errors.As(err, &typed) {
				t.Fatalf("type errors: %v", err)
			}
			t.Logf("%v", err)
		})
	}
}

// Two trees are the same or not, and a kind of node that has no rule leaves it open.
func TestAbsSameTree(t *testing.T) {
	for _, r := range []struct {
		a, b        string
		same, known bool
	}{
		{"c", "c", true, true},
		{"c", "d", false, true},
		{"c", "(c)", true, true},
		{"a.f", "a.f", true, true},
		{"a.f", "b.f", false, true},
		{"a.f", "a", false, true},
		{"S{10}.f", "S{10}.f", true, true},
		{"S{10}.f", "S{11}.f", false, true},
		{"S{10}.f", "T{10}.f", false, true},
		{"S{10}.f", "S{10, 11}.f", false, true},
		{"S{x: 10}.f", "S{10}.f", false, true},
		{"S{x: 10}.f", "S{y: 10}.f", false, true},
		{"S{}.f", "S{}.f", true, true},
		{"(&S{-1}).f", "(&S{-1}).f", true, true},
		{"(&S{-1}).f", "S{-1}.f", false, true},
		{"S{10}.f", "S{0xa}.f", false, false}, // Gobra keeps the base
		{"S{10}.f", "S{0xb}.f", false, true},
		{"S{'a'}.f", "S{97}.f", false, false},
		{`S{"a"}.f`, `S{"b"}.f`, false, true},
		{`S{"a"}.f`, "S{`a`}.f", false, false},
		{"S{1.5}.f", "S{1.50}.f", false, false},
		{"S{1.5}.f", "S{1}.f", false, true},
		{"g(1).f", "g(1).f", false, false},
		{"g(1).f", "g(1).h", false, true},
		{"g(1).f", "a.f", false, false},
	} {
		a, err := parser.ParseExpr(r.a)
		if err != nil {
			t.Fatal(err)
		}
		b, err := parser.ParseExpr(r.b)
		if err != nil {
			t.Fatal(err)
		}
		if same, known := absSameTree(a, b); same != r.same || known != r.known {
			t.Errorf("%s and %s: same %v, known %v", r.a, r.b, same, known)
		}
	}
}
