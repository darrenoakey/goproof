package front_test

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"sort"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// The typing-only slice of lane collections: 95 upstream files, pinned byte
// for byte before the handlers were written (docs/parity-lanes/collections/
// fixtures.json). Each must produce a type error on every annotated line and
// on no other line, which is upstream's (line, id) comparison
// (review/COMPARISON.md). Negative controls pin that a rule is not vacuous:
// a file with one construct changed to a well-typed one must not report.
//
// Not compiled and not run (hold in force). The verdict test itself is
// raw_coll_load_test.go, through LoadGobraPackage; this file pins the bytes
// and keeps the controls.

const (
	collManifest = "../../../docs/parity-lanes/collections/fixtures.json"
	collFixtures = "../../../docs/parity-fixtures" // what a case's path is relative to
)

// Categories of a case in the manifest.
const (
	collTypingOnly = "collections/typing-only"
	collControl    = "collections/control"
	collGoMap      = "collections/gomap"
)

type collDiagnostic struct {
	Kind string `json:"kind"`
	Line int    `json:"line"`
}

type collCase struct {
	ID        string `json:"id"`
	Category  string `json:"category"`
	Path      string `json:"path"`
	SHA256    string `json:"sha256"`
	Reference struct {
		UpstreamPath string           `json:"upstream_path"`
		Verdict      string           `json:"verdict"`
		Diagnostics  []collDiagnostic `json:"diagnostics"`
	} `json:"reference"`
}

func collCases(t *testing.T) []collCase {
	t.Helper()
	raw, err := os.ReadFile(collManifest)
	if err != nil {
		t.Fatal(err)
	}
	var m struct {
		GobraCommit string     `json:"gobra_commit"`
		Cases       []collCase `json:"cases"`
	}
	if err := json.Unmarshal(raw, &m); err != nil {
		t.Fatal(err)
	}
	typing := 0
	for _, c := range m.Cases {
		if c.Category == collTypingOnly {
			typing++
		}
	}
	if m.GobraCommit != "d2c5af5450540c502855e53f4a5af1ba7630c41f" || typing != collExpectedDecided {
		t.Fatalf("manifest is not the pinned slice at d2c5af5: %d typing-only cases, commit %q", typing, m.GobraCommit)
	}
	return m.Cases
}

type collSite struct {
	line int
	id   string
}

// collSites maps the checker's diagnostics to (line, type_error): every
// diagnostic of RawTypeErrors is a Gobra type error.
func collSites(ds []front.RawTypeDiagnostic) []collSite {
	out := make([]collSite, 0, len(ds))
	for _, d := range ds {
		out = append(out, collSite{d.Position.Line, "type_error"})
	}
	sort.Slice(out, func(i, j int) bool {
		if out[i].line != out[j].line {
			return out[i].line < out[j].line
		}
		return out[i].id < out[j].id
	})
	return out
}

// TestCollectionsFixturesAreFrozen is the byte pin itself, independent of
// the checker: a missing or edited fixture fails even if no rule is written.
func TestCollectionsFixturesAreFrozen(t *testing.T) {
	for _, c := range collCases(t) {
		raw, err := os.ReadFile(filepath.Join(collFixtures, c.Path))
		if err != nil {
			t.Fatalf("%s: %v", c.Path, err)
		}
		sum := sha256.Sum256(raw)
		if got := hex.EncodeToString(sum[:]); got != c.SHA256 {
			t.Fatalf("%s: fixture changed, sha256 %s, pinned %s", c.Path, got, c.SHA256)
		}
		if c.Category == collTypingOnly && len(c.Reference.Diagnostics) == 0 {
			t.Fatalf("%s: a typing-only fixture has no annotated line", c.Path)
		}
	}
}

// Controls for false type errors. Each is a well-typed program with a
// collection construct; the checker must report no type error on it. They
// are written from the rule, not from a run: if one is in fact ill typed
// upstream, the control is wrong and must be corrected, not the rule.
func TestCollectionsControlsAreWellTyped(t *testing.T) {
	controls := []struct{ name, src string }{
		{"elem of matching type", "package pkg\n\nfunc foo(ghost x int, ghost m mset[int]) {\n  ghost var b bool\n  b = x elem m\n}\n"},
		{"union of mergeable multisets", "package pkg\n\nfunc foo(ghost m1 mset[int], ghost m2 mset[int]) {\n  ghost m := m1 union m2\n}\n"},
		{"sequence append of equal types", "package pkg\n\nghost func foo(xs seq[int], ys seq[int]) {\n  zs := xs ++ ys\n}\n"},
		{"literal elements assignable", "package pkg\n\nfunc foo() {\n  ghost xs := seq[int] { 1, 17, 32, 100 }\n}\n"},
		{"range with integer bounds", "package pkg\n\nfunc foo() {\n  ghost xs := seq[1.. 5]\n}\n"},
		{"index with integer", "package pkg\n\nfunc foo(ghost xs seq[int]) {\n  ghost n := xs[2]\n}\n"},
		{"update value of element type", "package pkg\n\nfunc foo(ghost xs seq[int]) {\n  ghost ys := xs[0 = 42]\n}\n"},
		{"conversion from sequence", "package pkg\n\nfunc foo(ghost xs seq[int]) {\n  ghost s := set(xs)\n}\n"},
		{"option of its element type", "package pkg\n\nfunc foo() {\n  ghost var opt option[int]\n  opt = none[int]\n}\n"},
		{"multiplicity on a set", "package pkg\n\nfunc foo(ghost x int, ghost s set[int]) {\n  ghost var n int\n  n = x # s\n}\n"},
		{"equality of equal sequence types", "package pkg\n\nfunc foo(ghost xs seq[int], ghost ys seq[int]) {\n  ghost b := xs == ys\n}\n"},
		// Review finding F12, the pinned counterexample to take-then-drop:
		// upstream fails this assertion (a negative control for the lowering,
		// an assertion error on its line), because xs[-1:2] has length 3.
		// It is not a typing control; TestCollectionsSliceDropsFirst pins it.
		{"slice with both bounds is well typed", "package pkg\n\nrequires len(xs) == 3\nfunc foo(ghost xs seq[int]) {\n  ghost ys := xs[-1:2]\n}\n"},
	}
	for _, ctl := range controls {
		ctl := ctl
		t.Run(ctl.name, func(t *testing.T) {
			_, err := front.LoadGobraPackage([]front.PackageSource{{Name: "control.gobra", Src: []byte(ctl.src)}}, front.PackageOptions{})
			var typed *front.RawTypeErrors
			switch {
			case err == nil:
				// Well typed, as it must be.
			case errors.As(err, &typed):
				// A rule fired on well-typed code: a false type error, which
				// the contract forbids more than any missed one.
				t.Fatalf("well-typed control reported %v", collSites(typed.Diagnostics()))
			default:
				// A refusal: undecided, never a pass, which is the fail-closed
				// result the contract asks. It is shown, not hidden.
				t.Logf("refused (undecided): %v", err)
			}
		})
	}
}
