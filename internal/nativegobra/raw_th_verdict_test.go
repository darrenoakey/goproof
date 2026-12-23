package nativegobra_test

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// TestTheoryVerdicts runs this lane's controls. The name of a function says
// what is expected: bad_ is wrong, open_ stays undecided, all others hold.
func TestTheoryVerdicts(t *testing.T) {
	for file, atLeast := range map[string]int{"quant_ints.gobra": 15, "quant_seqs.gobra": 9, "adts.gobra": 13, "matches.gobra": 6, "domains.gobra": 4, "quant_facts.gobra": 15, "products.gobra": 20, "matches_acc.gobra": 9} {
		src, err := os.ReadFile(filepath.Join("..", "..", "docs", "parity-lanes", "solver", "theories", "own", file))
		if err != nil {
			t.Fatal(err)
		}
		p, err := front.LoadGobraPackage([]front.PackageSource{{Name: file, Src: src}}, front.PackageOptions{})
		if err != nil {
			t.Errorf("%s: %v", file, err)
			continue
		}
		if len(p.Outside) != 0 || len(p.Functions) < atLeast {
			t.Errorf("%s: %d functions, outside %v", file, len(p.Functions), p.Outside)
		}
		prover := nativegobra.NewProver(p.Functions)
		for _, f := range p.Functions {
			out := prover.Prove(context.Background(), f.Name)
			_, name, _ := strings.Cut(f.Name, ".")
			ok, want := out.Status == "proved", "proved"
			switch {
			case strings.HasPrefix(name, "bad_"):
				ok, want = out.Status == "counterexample" || out.Status == "abstract-counterexample", "a counterexample" // abstract behind a loop
			case strings.HasPrefix(name, "open_"):
				ok, want = out.Status != "proved" && out.Status != "counterexample", "undecided"
			}
			if !ok {
				t.Errorf("%s: %s (%s), want %s", f.Name, out.Status, out.Reason, want)
			}
		}
	}
}
