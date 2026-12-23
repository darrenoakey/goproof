package front_test

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// The typing-only slice of lane collections through the real entry point:
// each pinned file is loaded with LoadGobraPackage, the path the parity
// survey uses, and its type errors are compared with upstream's annotations
// by (line, id), as review/COMPARISON.md does. The bytes are pinned by
// TestCollectionsFixturesAreFrozen.
//
// Not compiled and not run (hold in force). It is written to be the first
// thing that runs when the hold is lifted, so each outcome is named:
//
//   - decided: a *front.RawTypeErrors whose (line, type_error) multiset
//     equals the annotations.
//   - missed: a program came back with no type error. That is a false
//     negative on an ill-typed file, and it fails the test.
//   - refused: any other error. Undecided, never a pass: the test reports
//     it per file and fails, with the refusal's text, so that what holds a
//     file back is read from the failure and not guessed.
//
// All 95 have every key they need owned: the frontend's arithmetic
// (raw_fe_arith.go) reports `m1 - m2` and `m1 + m2` on a multiset operand,
// and lane/types' comparison reports `m1 <= m2`. A refusal is a gap in some
// lane, named by its text, never an expected outcome.

const collExpectedDecided = 95

func TestCollectionsTypingOnlyFilesThroughLoadGobraPackage(t *testing.T) {
	refused := map[string]string{}
	decided := 0
	for _, c := range collCases(t) {
		if c.Category != collTypingOnly {
			continue
		}
		t.Run(c.ID, func(t *testing.T) {
			raw, err := readCollFixture(t, c)
			if err != nil {
				t.Fatal(err)
			}
			p, err := front.LoadGobraPackage([]front.PackageSource{{Name: c.Reference.UpstreamPath, Src: raw}}, front.PackageOptions{})
			var typed *front.RawTypeErrors
			switch {
			case errors.As(err, &typed):
				want := make([]collSite, 0, len(c.Reference.Diagnostics))
				for _, d := range c.Reference.Diagnostics {
					want = append(want, collSite{d.Line, d.Kind})
				}
				got := collSites(typed.Diagnostics())
				if len(got) != len(want) {
					t.Fatalf("want errors on %v, got %v", want, got)
				}
				for i := range want {
					if got[i] != want[i] {
						t.Fatalf("error %d: want %v, got %v (all got %v)", i, want[i], got[i], got)
					}
				}
				decided++
			case err == nil:
				t.Fatalf("missed: %s has an annotated type error but loaded as a program of %d functions", c.Path, len(p.Functions))
			default:
				refused[c.Path] = err.Error()
				t.Errorf("refused (undecided): %v", err)
			}
		})
	}
	// Every subtest has run by the time control is here, so the count is of
	// all 95. A refused file is undecided: reported, and never a pass.
	if decided < collExpectedDecided {
		t.Errorf("decided %d of %d typing-only files; refused:\n%s", decided, collExpectedDecided, collRefusals(refused))
	}
}

func collRefusals(refused map[string]string) string {
	if len(refused) == 0 {
		return "(none)"
	}
	paths := make([]string, 0, len(refused))
	for path := range refused {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	out := ""
	for _, path := range paths {
		out += "  " + path + ": " + refused[path] + "\n"
	}
	return out
}

// readCollFixture reads a pinned fixture and verifies its sha256, so a
// changed file fails before any verdict is read.
func readCollFixture(t *testing.T, c collCase) ([]byte, error) {
	t.Helper()
	raw, err := os.ReadFile(filepath.Join(collFixtures, c.Path))
	if err != nil {
		return nil, err
	}
	sum := sha256.Sum256(raw)
	if got := hex.EncodeToString(sum[:]); got != c.SHA256 {
		return nil, errors.New("fixture changed: sha256 " + got + ", pinned " + c.SHA256)
	}
	return raw, nil
}

// TestCollectionsControlsAreTypedThroughLoadGobraPackage compares the type errors
// of the lane's own controls, and of the upstream files about Go maps that have type
// errors, by line, through the real entry point. A control
// without an annotated type error must load as a program: an error there is a false
// type error on a correct program. A refusal is undecided and is reported. Not
// compiled and not run.
func TestCollectionsControlsAreTypedThroughLoadGobraPackage(t *testing.T) {
	for _, c := range collCases(t) {
		if c.Category != collControl && (c.Category != collGoMap || len(c.Reference.Diagnostics) == 0) {
			continue
		}
		t.Run(c.ID, func(t *testing.T) {
			raw, err := readCollFixture(t, c)
			if err != nil {
				t.Fatal(err)
			}
			var want, got []collSite
			for _, d := range c.Reference.Diagnostics {
				want = append(want, collSite{d.Line, d.Kind})
			}
			_, loadErr := front.LoadGobraPackage([]front.PackageSource{{Name: "control.gobra", Src: raw}}, front.PackageOptions{})
			var typed *front.RawTypeErrors
			if errors.As(loadErr, &typed) {
				got = collSites(typed.Diagnostics())
			} else if loadErr != nil {
				t.Fatalf("refused (undecided): %v", loadErr)
			}
			if !slices.Equal(got, want) {
				t.Fatalf("want type errors %v, got %v", want, got)
			}
		})
	}
}
