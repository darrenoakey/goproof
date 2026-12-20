package main

import (
	"context"
	"os"
	"strings"
	"testing"
)

func TestPinnedDeferScopesPassButUncheckedHeapStillRefuses(t *testing.T) {
	c, err := loadCorpus(os.DirFS(fixtureRoot))
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range c.Cases {
		if f.ID != "ref-defer-simple-01" {
			continue
		}
		r := replayCase(context.Background(), f)
		if r.Status != unsupported || len(r.Observed) != 0 || !strings.Contains(r.Detail, "reference/defer-simple-01.gobra:8:9:") || !strings.Contains(r.Detail, "raw integer heap requires --overflow") {
			t.Fatalf("raw scope lowering must not promote unsupported unchecked heap: %s: %s", r.Status, r.Detail)
		}
		return
	}
	t.Fatal("pinned defer reference is missing")
}
