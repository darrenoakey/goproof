package nativegobra_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

const rawRecord = "package parcels\ntype Window struct { begin, finish int }\n"

func TestRawRecordUniversalAssertions(t *testing.T) {
	const yes = `func Check(w Window) {
   assert forall n int :: w.begin <= n && n < w.finish ==> w.begin < w.finish
}`
	for _, row := range []struct{ body, want string }{{yes, "proved"}, {strings.Replace(yes, "< w.finish\n}", "> w.finish\n}", 1), "counterexample"}} {
		p, err := front.LoadGobraFile("windows.gobra", []byte(rawRecord+row.body+"\n"))
		if err != nil {
			t.Fatal(err)
		}
		r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Check")
		if r.Status != row.want {
			t.Fatalf("want %s: %+v", row.want, r)
		}
		if row.want == "counterexample" && (len(r.AbstractModel) != 3 || r.AbstractModelKind != "mathematical" || r.Position.Line != 4 || len(r.Parameters) != 0) {
			t.Fatalf("expected record fields and bound witness with actual site: %+v", r)
		}
	}
}

func TestClosedUniversalRequiresIsNotVacuousProof(t *testing.T) {
	for _, row := range []struct{ clause, want string }{{"p.begin <= p.begin", "proved"}, {"p.begin < p.finish", nativegobra.ConditionalProof}} {
		src := rawRecord + "requires forall p Window :: { p.begin, p.finish } " + row.clause + "\nfunc Check() {}\n"
		p, err := front.LoadGobraFile("windows.gobra", []byte(src))
		if err != nil {
			t.Fatal(err)
		}
		r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Check")
		if r.Status != row.want {
			t.Fatalf("want %s: %+v", row.want, r)
		}
		if row.want == nativegobra.ConditionalProof && (r.AbstractModelKind != "universal-requires" || len(r.AbstractModel) != 2 || len(r.UniversalEntries) != 1 || r.UniversalEntries[0].Position.Line != 3 || !strings.Contains(r.Reason, "entry infeasible")) {
			t.Fatalf("infeasible universal requires needs exact replay witness, not proof: %+v", r)
		}
	}
}

func TestRawRecordQuantifierRefusesBeyondSoundFragment(t *testing.T) {
	for _, code := range []string{
		"requires forall p Window :: { p.missing } true\nfunc Check() {}",
		"requires forall p Window :: p.begin < w.finish\nfunc Check(w Window) {}",
		"requires forall p Window :: forall n int :: p.begin < n\nfunc Check() {}",
		"requires forall p Window :: p.begin*p.finish > 0\nfunc Check() {}",
		"func Check(w Window) { assert forall n int :: n == n; w.begin = 3 }",
		"requires forall p Window :: p.begin == p.begin\nfunc Check() {}\nfunc Other() {}",
	} {
		if p, err := front.LoadGobraFile("refused.gobra", []byte(rawRecord+code+"\n")); p != nil || err == nil {
			t.Fatalf("unsupported source was accepted: %+v %v", p, err)
		}
	}
}

func TestRawFalseUniversalDistinguishesImplicationFromExecutableProof(t *testing.T) {
	src := rawRecord + "requires forall p Window :: p.begin < p.finish\nfunc Check() {\n assert forall n int :: n != n\n}\n"
	p, err := front.LoadGobraFile("conditional.gobra", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	got := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Check")
	if got.Status != nativegobra.ConditionalProof || len(got.UniversalEntries) != 1 || got.UniversalEntries[0].Status != "counterexample" || !strings.Contains(got.Reason, "not unconditional proof") {
		t.Fatalf("want only conditional verification: %+v", got)
	}
	noPre := strings.Replace(src, "requires forall p Window :: p.begin < p.finish\n", "", 1)
	p, err = front.LoadGobraFile("ordinary.gobra", []byte(noPre))
	if err != nil {
		t.Fatal(err)
	}
	got = nativegobra.NewProver(p.Functions).Prove(context.Background(), "Check")
	if got.Status != "counterexample" {
		t.Fatalf("without the requires the assertion is false: %+v", got)
	}
}
