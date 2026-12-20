package main

import (
	"context"
	"os"
	"slices"
	"testing"
)

func TestPinnedDeferAllOriginalFunctionsProve(t *testing.T) {
	c, err := loadCorpus(os.DirFS(fixtureRoot))
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range c.Cases {
		if f.ID != "ref-defer-simple-01" {
			continue
		}
		r := replayCase(context.Background(), f)
		if r.Status != matched {
			t.Fatalf("pinned raw defer must actually prove: %s: %s; observed=%+v", r.Status, r.Detail, r.Observed)
		}
		var got []string
		for _, x := range r.Observed {
			if x.Verdict != proved || !x.Position.validFor(f.Path) {
				t.Fatalf("unchecked or misplaced original body: %+v", x)
			}
			got = append(got, x.Function)
		}
		if !slices.Equal(got, []string{"add", "mult", "test1", "test2", "test3", "test4", "test5", "test6"}) {
			t.Fatalf("raw body inventory changed: %v", got)
		}
		return
	}
	t.Fatal("pinned defer reference is missing")
}
