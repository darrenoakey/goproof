package main

import (
	"context"
	"os"
	"testing"
)

func TestPinnedRecordFieldPermissionChecksBothBodies(t *testing.T) {
	c, err := loadCorpus(os.DirFS(fixtureRoot))
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range c.Cases {
		if f.ID != "ref-simple1" {
			continue
		}
		r := replayCase(context.Background(), f)
		if r.Status != matched || len(r.Observed) != 2 || r.Observed[0].Function != "main" || r.Observed[1].Function != "test" {
			t.Fatalf("want native proof of both original bodies: %s %+v", r.Status, r.Observed)
		}
		for _, out := range r.Observed {
			if out.Verdict != proved || !out.Position.validFor(f.Path) {
				t.Fatal(out)
			}
		}
		return
	}
	t.Fatal("pinned field permission fixture missing")
}
