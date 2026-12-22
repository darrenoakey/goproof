package nativegobra_test

import (
	"context"
	"os"
	"path/filepath"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// TestSharedExecutorVerdicts runs whole functions. The false assertions in
// hiding.gobra would be proved if an inner name overwrote the one it hides.
func TestSharedExecutorVerdicts(t *testing.T) {
	for _, row := range []struct {
		file    string
		refuted map[string]bool
	}{
		{"hiding.gobra", map[string]bool{"hiding.parameter": true, "hiding.header": true}},
		{"values.gobra", nil},
	} {
		src, err := os.ReadFile(filepath.Join("..", "..", "docs", "parity-lanes", "frontend", "own", row.file))
		if err != nil {
			t.Fatal(err)
		}
		p, err := front.LoadGobraPackage([]front.PackageSource{{Name: row.file, Src: src}}, front.PackageOptions{})
		if err != nil {
			t.Fatalf("%s: %v", row.file, err)
		}
		if len(p.Outside) != 0 || len(p.Functions) == 0 {
			t.Fatalf("%s: %d functions, outside %v", row.file, len(p.Functions), p.Outside)
		}
		prover := nativegobra.NewProver(p.Functions)
		for _, f := range p.Functions {
			want := "proved"
			if row.refuted[f.Name] {
				want = "counterexample"
			}
			if out := prover.Prove(context.Background(), f.Name); out.Status != want {
				t.Errorf("%s: %s (%s), want %s", f.Name, out.Status, out.Reason, want)
			}
		}
	}
}
