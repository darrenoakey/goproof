package nativegobra_test

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// Typing of ghost pointers. The controls in docs/parity-lanes/types/own and the unchanged
// upstream files in docs/parity-lanes/types/upstream came before the code. Not compiled.

// typeErrorLines is the lines with a type error, each once. refused is why the file was
// not decided, if it was not.
func typeErrorLines(name string, src []byte) (lines []int, refused error) {
	_, err := front.LoadGobraPackage([]front.PackageSource{{Name: name, Src: src}}, front.PackageOptions{})
	var typed *front.RawTypeErrors
	if !errors.As(err, &typed) {
		return nil, err
	}
	for _, d := range typed.Diagnostics() {
		lines = append(lines, d.Position.Line)
	}
	slices.Sort(lines)
	return slices.Compact(lines), nil
}

func TestGhostPointerControls(t *testing.T) {
	for _, file := range []string{"ghostpointers.gobra", "ghostpointers_fail.gobra"} {
		src, err := os.ReadFile(filepath.Join("..", "..", "docs", "parity-lanes", "types", "own", file))
		if err != nil {
			t.Fatal(err)
		}
		var want []int
		for i, line := range strings.Split(string(src), "\n") {
			if strings.HasSuffix(line, "// ERR") {
				want = append(want, i+1)
			}
		}
		if (len(want) != 0) != strings.Contains(file, "fail") {
			t.Fatalf("%s: %d lines are marked", file, len(want))
		}
		got, refused := typeErrorLines(file, src)
		if refused != nil {
			t.Errorf("%s: refused: %v", file, refused)
		} else if !slices.Equal(got, want) {
			t.Errorf("%s: type errors on %v, want %v", file, got, want)
		}
	}
}

// TestGhostPointerUpstream: a pinned file has type errors on the annotated lines and on no
// other. It may be refused only if it needs something else that is not typed yet.
func TestGhostPointerUpstream(t *testing.T) {
	refusable := map[string]string{
		"ghost-array-range-fail01.gobra":        "range with an enumerator",
		"ghost-array-range-simple01.gobra":      "range with an enumerator",
		"ghost-location-fail01.gobra":           "ghost slices",
		"ghost-pointer-receiver-fail01.gobra":   "method expressions",
		"ghost-pointer-receiver-simple01.gobra": "a value receiver called on a pointer",
		"bounded.gobra":                         "a package of several files",
		"spinlock.gobra":                        "critical",
		"ghost-list.gobra":                      "a predicate of a ghost pointer",
		"parallel_sum.gobra":                    "ghost slices",
	}
	docs := filepath.Join("..", "..", "docs", "parity-lanes", "types")
	raw, err := os.ReadFile(filepath.Join(docs, "PINS.json"))
	if err != nil {
		t.Fatal(err)
	}
	var pins struct {
		Slices []struct {
			Slice string
			Files []struct {
				Path, Sha256, Expected string
				Annotations            []struct{ Target int }
			}
		}
	}
	if err := json.Unmarshal(raw, &pins); err != nil {
		t.Fatal(err)
	}
	count := 0
	for _, s := range pins.Slices {
		if s.Slice != "ghost pointers" {
			continue
		}
		for _, f := range s.Files {
			count++
			src, err := os.ReadFile(filepath.Join(docs, "upstream", filepath.FromSlash(f.Path)))
			if err != nil {
				t.Fatal(err)
			}
			if sum := sha256.Sum256(src); hex.EncodeToString(sum[:]) != f.Sha256 {
				t.Fatalf("%s is not the pinned file", f.Path)
			}
			var want []int
			if f.Expected == "type-error" {
				for _, a := range f.Annotations {
					want = append(want, a.Target)
				}
			}
			got, refused := typeErrorLines(f.Path, src)
			switch why := refusable[filepath.Base(f.Path)]; {
			case refused != nil && why == "":
				t.Errorf("%s: refused: %v", f.Path, refused)
			case refused != nil:
				t.Logf("%s: undecided (%s): %v", f.Path, why, refused)
			case !slices.Equal(got, want):
				t.Errorf("%s: type errors on %v, want %v", f.Path, got, want)
			}
		}
	}
	if count != 24 {
		t.Errorf("%d pinned files, want 24", count)
	}
}
