package main

import (
	"context"
	"os"
	"strings"
	"testing"
)

func TestPinnedQuantifiedRecordRetainsInfeasibleRequires(t *testing.T) {
	c, err := loadCorpus(os.DirFS(fixtureRoot))
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range c.Cases {
		if f.ID != "ref-forall-simple2" {
			continue
		}
		r := replayCase(context.Background(), f)
		if r.Status != unknown || len(r.Observed) != 2 {
			t.Fatalf("expected two original body outcomes with a nonmatch: %s %s %+v", r.Status, r.Detail, r.Observed)
		}
		p, q := r.Observed[0], r.Observed[1]
		if p.Function != "test1" || p.Verdict != unknown || p.Position.Line != 11 || !strings.Contains(p.Reason, "false closed universal") || p.AbstractModelKind != "universal-requires" || len(p.AbstractModel) != 2 || q.Function != "test2" || q.Verdict != proved {
			t.Fatalf("wrong original obligations: %+v", r.Observed)
		}
		if len(p.UniversalEntries) != 2 {
			t.Fatalf("expected evidence for both original universal clauses: %+v", p.UniversalEntries)
		}
		for i, c := range p.UniversalEntries {
			if c.Status != counterexample || c.Position.Line != 11+i || c.Position.Column != 1 || len(c.Witness) != 2 {
				t.Fatalf("universal #%d needs a replayed falsifying record at its source site: %+v", i, c)
			}
		}
		return
	}
	t.Fatal("original pinned raw quantified record missing")
}
