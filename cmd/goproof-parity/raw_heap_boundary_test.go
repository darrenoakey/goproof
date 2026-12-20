package main

import (
	"context"
	"os"
	"strings"
	"testing"
)

func TestPinnedDeferParsesConditionalButDoesNotPromoteUnsupportedLocalDeclaration(t *testing.T) {
	c, err := loadCorpus(os.DirFS(fixtureRoot))
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range c.Cases {
		if f.ID != "ref-defer-simple-01" {
			continue
		}
		r := replayCase(context.Background(), f)
		if r.Status != unsupported || len(r.Observed) != 0 || !strings.Contains(r.Detail, "reference/defer-simple-01.gobra:68:7:") || !strings.Contains(r.Detail, "no new variables on left side of :=") {
			t.Fatalf("raw condition must parse without rewriting unsupported local declarations: %s: %s", r.Status, r.Detail)
		}
		return
	}
	t.Fatal("pinned defer reference is missing")
}
