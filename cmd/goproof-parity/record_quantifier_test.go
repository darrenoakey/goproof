package main

import (
	"context"
	"os"
	"strings"
	"testing"
)

func TestPinnedQuantifiedRecordVerifiesConditionallyAndRetainsInfeasibility(t *testing.T) {
	c, err := loadCorpus(os.DirFS(fixtureRoot))
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range c.Cases {
		if f.ID != "ref-forall-simple2" {
			continue
		}
		r := replayCase(context.Background(), f)
		if r.Status != matched || len(r.Observed) != 2 {
			t.Fatalf("expected original conditional and ordinary outcomes: %s %s %+v", r.Status, r.Detail, r.Observed)
		}
		p, q := r.Observed[0], r.Observed[1]
		if p.Function != "test1" || p.Verdict != "proved-conditionally" || !strings.Contains(p.Reason, "entry infeasible") || p.AbstractModelKind != "universal-requires" || len(p.AbstractModel) != 2 || q.Function != "test2" || q.Verdict != proved {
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

func TestConditionalWithoutExactEvidenceCannotMatch(t *testing.T) {
	path := "generic.gobra"
	f := fixture{Path: path, Reference: &reference{Verdict: "verified"}}
	result := functionResult{Function: "Check", Verdict: "proved-conditionally", Position: position{File: path, Line: 1, Column: 1}}
	if status, _ := compareReference(f, []functionResult{result}); status == matched {
		t.Fatal("conditional label without independent infeasibility evidence matched")
	}
}
