package nativegobra_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

const searchInventory = `package inventory
func Find() {
    var stock [17]int
    invariant 0 <= p && p <= len(stock)
    for p := 0; p < len(stock); p++ {
        stock[p] = p
    }
    var seen = false
    invariant 0 <= j && j <= len(stock)
    invariant seen == (exists k int :: { stock[k] } 0 <= k && k < j && stock[k] == 8)
    decreases len(stock) - j
    for j := 0; j < len(stock); j++ {
        if stock[j] == 8 {
            seen = true
            break
        }
    }
    assert seen == (exists k int :: 0 <= k && k < len(stock) && stock[k] == 8)
}
`

func TestRawArraySearchInitiationPreservationAndBreakExit(t *testing.T) {
	for _, tc := range []struct{ name, src, status, why string }{
		{"ordinary positive search", searchInventory, "proved", "independent array induction obligation"},
		{"wrong initialization", strings.Replace(searchInventory, "seen = false", "seen = true", 1), "counterexample", "search existential prefix establishment"},
		{"bad back edge not hidden by exit", strings.Replace(searchInventory, "if stock[j] == 8", "if stock[j] == 9", 1), "unknown", "search existential prefix preservation"},
		{"premature break", strings.Replace(searchInventory, "        if stock[j] == 8", "        if stock[j] == 9 { break }\n        if stock[j] == 8", 1), "abstract-counterexample", "assertion"},
		{"wrong flag at matching break", strings.Replace(searchInventory, "seen = true", "seen = false", 1), "abstract-counterexample", "assertion"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := front.LoadGobraFile("inventory.gobra", []byte(tc.src))
			if err != nil || len(p.Functions) != 1 || len(p.Functions[0].Goals) < 9 {
				t.Fatalf("expected actual search obligations: %+v %v", p, err)
			}
			out := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Find")
			if out.Status != tc.status || !strings.Contains(out.Reason, tc.why) {
				t.Fatalf("expected %s %s: %+v", tc.status, tc.why, out)
			}
			if tc.status == "abstract-counterexample" && (out.AbstractModelKind != "gobra-array-search-exit" || len(out.AbstractModel) < 4 || len(out.Parameters) != 0 || out.Position.Filename != "inventory.gobra") {
				t.Fatalf("expected replayed loop-cut exit model, not native arguments: %+v", out)
			}
		})
	}
}

func TestRawArraySearchUnmodeledSyntaxFailsClosed(t *testing.T) {
	for _, edit := range [][2]string{
		{"stock[p] = p", "stock[0] = p"},
		{"j++", "j += 2"},
		{"k < j && stock[k] == 8", "k <= j && stock[k] == 8"},
		{"{ stock[k] }", "{ stock[0] }"},
		{"decreases len(stock) - j", "decreases j"},
		{"seen = true", "stock[j] = 0; seen = true"},
		{"assert seen == (exists k int :: 0 <= k && k < len(stock) && stock[k] == 8)", "assert seen == (exists k int :: 0 <= k && k < len(stock) && stock[k] == 9)"},
	} {
		src := strings.Replace(searchInventory, edit[0], edit[1], 1)
		if src == searchInventory {
			t.Fatalf("test mutation did not match %q", edit[0])
		}
		if p, err := front.LoadGobraFile("unsupported.gobra", []byte(src)); p != nil || err == nil {
			t.Fatalf("must refuse %q: %+v %v", edit, p, err)
		}
	}
}
