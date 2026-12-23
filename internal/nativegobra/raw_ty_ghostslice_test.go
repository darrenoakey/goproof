package nativegobra_test

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// TestGhostSliceControls: the type ghost []T, in docs/parity-lanes/types/own, written
// before the code. Not compiled.
func TestGhostSliceControls(t *testing.T) {
	for _, file := range []string{"ghostslices.gobra", "ghostslices_fail.gobra"} {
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
		// Without type errors the file goes on to the lowering, which may refuse it.
		got, refused := typeErrorLines(file, src)
		if refused != nil && len(want) != 0 {
			t.Errorf("%s: refused: %v", file, refused)
		} else if !slices.Equal(got, want) {
			t.Errorf("%s: type errors on %v, want %v (%v)", file, got, want, refused)
		}
	}
	pinnedVerdicts(t, "ghost slices", map[string]string{
		"slice-to-seq-simple1.gobra":  "seq of a slice, quantified permission",
		"slice-to-seq-simple2.gobra":  "seq of a slice, quantified permission",
		"termination-simple-01.gobra": "termination clauses",
	})
}
