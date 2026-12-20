package main

import (
	"context"
	"os"
	"testing"
)

func TestPinnedSubexpressionOverflowChecksEveryOriginalBody(t *testing.T) {
	c, err := loadCorpus(os.DirFS(fixtureRoot))
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range c.Cases {
		if f.ID != "ref-subexpression_overflow" {
			continue
		}
		r := replayCase(context.Background(), f)
		if r.Status != matched || len(r.Observed) != 6 {
			t.Fatalf("unchecked inventory: %s %s %+v", r.Status, r.Detail, r.Observed)
		}
		lines := map[string]int{"subExp1": 12, "subExp": 19, "pointerDerefOverflow": 27, "indexedSlice": 41}
		for _, out := range r.Observed {
			if line, ok := lines[out.Function]; ok {
				if actualDiagnostic(out) != "integer_overflow_error" || out.Position.Line != line || out.Verdict != counterexample {
					t.Fatalf("wrong overflow diagnostic: %+v", out)
				}
				delete(lines, out.Function)
			} else if (out.Function != "head" && out.Function != "pointerDerefNonOverflow") || out.Verdict != proved {
				t.Fatalf("wrong safe result: %+v", out)
			}
		}
		if len(lines) != 0 {
			t.Fatalf("missed original overflow sites: %v", lines)
		}
		return
	}
	t.Fatal("missing pinned overflow reference")
}
