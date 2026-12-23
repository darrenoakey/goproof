package nativegobra_test

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

const absDir = "../../docs/parity-lanes/abstraction"

// absExpected lists what a file annotates. An annotation is about the next line.
func absExpected(src, base string) []string {
	var out []string
	for i, line := range strings.Split(src, "\n") {
		if _, id, ok := strings.Cut(line, "//:: ExpectedOutput("); ok {
			id, _, _ = strings.Cut(id, ")")
			out = append(out, base+":"+strconv.Itoa(i+2)+" "+id)
		}
	}
	slices.Sort(out)
	return out
}

// The pinned files of the state statements and of interfaces decide as the inventory read their
// annotations.
func TestAbsStateFilesDecideAsAnnotated(t *testing.T) {
	b, err := os.ReadFile(filepath.Join(absDir, "manifest.json"))
	if err != nil {
		t.Fatal(err)
	}
	type file struct {
		Path  string `json:"path"`
		Hash  string `json:"sha256"`
		Sites []struct {
			Line  int    `json:"line"`
			Error string `json:"error"`
		} `json:"sites"`
	}
	var m struct{ State, Interfaces, Go []file }
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	if len(m.State) == 0 || len(m.Interfaces) == 0 || len(m.Go) == 0 {
		t.Fatal("the manifest lists no files")
	}
	for _, r := range slices.Concat(m.State, m.Interfaces, m.Go) {
		t.Run(filepath.Base(r.Path), func(t *testing.T) {
			path := filepath.Join(absDir, r.Path)
			src, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			if sum := sha256.Sum256(src); hex.EncodeToString(sum[:]) != r.Hash {
				t.Fatal("the file is not the pinned one")
			}
			var want []string
			for _, s := range r.Sites {
				want = append(want, filepath.Base(path)+":"+strconv.Itoa(s.Line)+" "+s.Error)
			}
			slices.Sort(want)
			got, proved, err := decideOneFile(t, path)
			if err != nil {
				t.Fatalf("undecided: %v", err)
			}
			if !slices.Equal(got, want) || proved != (len(want) == 0) {
				t.Errorf("got %q, proved %v; want %q", got, proved, want)
			}
		})
	}
}

// Every pinned file of the slice decides as Gobra annotates it, and every
// control as SEMANTICS.md derives. An undecided function fails the test.
func TestAbsFixturesDecideAsAnnotated(t *testing.T) {
	b, err := os.ReadFile(filepath.Join(absDir, "manifest.json"))
	if err != nil {
		t.Fatal(err)
	}
	type row struct {
		Path    string `json:"path"`
		SHA256  string `json:"sha256"`
		InSlice bool   `json:"in_slice"`
		// NotProved names functions that may be undecided, but not proved, and
		// NotRefuted those that may be undecided, but not refuted.
		NotProved  []string `json:"not_proved"`
		NotRefuted []string `json:"not_refuted"`
		// Include has directories for imports, from absDir.
		Include []string `json:"include"`
	}
	var m struct{ Cases, Controls []row }
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	if len(m.Cases) == 0 || len(m.Controls) == 0 {
		t.Fatal("the manifest lists no files")
	}
	for i := range m.Controls {
		m.Controls[i].InSlice = true
	}
	for _, r := range slices.Concat(m.Cases, m.Controls) {
		t.Run(r.Path, func(t *testing.T) {
			path := filepath.Join(absDir, r.Path)
			src, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			if sum := sha256.Sum256(src); hex.EncodeToString(sum[:]) != r.SHA256 {
				t.Fatal("the file is not the pinned one")
			}
			if !r.InSlice {
				return // pinned for a later slice
			}
			if len(r.NotProved)+len(r.NotRefuted) != 0 {
				include := []string{filepath.Dir(path)}
				for _, d := range r.Include {
					include = append(include, filepath.Join(absDir, d))
				}
				absNever(t, path, src, include, r.NotProved, "proved")
				absNever(t, path, src, include, r.NotRefuted, "counterexample", "abstract-counterexample")
				return
			}
			want := absExpected(string(src), filepath.Base(path))
			got, proved, err := decideOneFile(t, path)
			if err != nil {
				t.Fatalf("undecided: %v", err)
			}
			// As upstream, an annotation may leave out the last parts of an id.
			same := slices.EqualFunc(got, want, func(got, want string) bool {
				return got == want || strings.HasPrefix(got, want+":")
			})
			if !same || proved != (len(want) == 0) {
				t.Errorf("got %q, proved %v; want %q", got, proved, want)
			}
		})
	}
}

// absNever checks that no function of the list has one of the verdicts. A file that
// is refused as a whole has none; one with a type error is not what the list is for.
func absNever(t *testing.T, path string, src []byte, include, names []string, verdicts ...string) {
	t.Helper()
	p, err := front.LoadGobraPackage([]front.PackageSource{{Name: filepath.Base(path), Src: src}}, front.PackageOptions{Include: include})
	var typed *front.RawTypeErrors
	if errors.As(err, &typed) {
		t.Fatalf("type errors: %v", err)
	}
	if err != nil {
		t.Logf("refused: %v", err)
		return
	}
	prover := nativegobra.NewProver(p.Functions)
	for _, name := range names {
		if !slices.ContainsFunc(p.Functions, func(f front.Function) bool { return f.Name == name }) {
			t.Errorf("%s is not in the program", name)
			continue
		}
		if out := prover.Prove(context.Background(), name); slices.Contains(verdicts, out.Status) {
			t.Errorf("%s has the verdict %s: %s", name, out.Status, out.Reason)
		}
	}
}

// The check of a predicate depends on what its body calls and opens, and whatever
// opens the predicate depends on the check. This does not need the prover.
func TestAbsPredicateDependencies(t *testing.T) {
	path := filepath.Join(absDir, "controls", "predicate-callee.gobra")
	src, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	p, err := front.LoadGobraPackage([]front.PackageSource{{Name: filepath.Base(path), Src: src}}, front.PackageOptions{Include: []string{filepath.Dir(path)}})
	if err != nil {
		t.Fatal(err)
	}
	deps := map[string][]string{}
	for _, f := range p.Functions {
		deps[f.Name] = f.Dependencies
	}
	for _, want := range [][2]string{
		{"(predicate R)", "controls.wrong"}, {"(predicate S)", "(predicate R)"},
		{"controls.opensR", "(predicate R)"}, {"controls.opensS", "(predicate S)"},
	} {
		if !slices.Contains(deps[want[0]], want[1]) {
			t.Errorf("%s depends on %q, want %s among them", want[0], deps[want[0]], want[1])
		}
	}
}
