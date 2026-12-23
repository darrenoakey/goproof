package front

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
)

func theoryDoc(t *testing.T, path ...string) []byte {
	t.Helper()
	b, err := os.ReadFile(filepath.Join(append([]string{"..", "..", "..", "docs", "parity-lanes", "solver", "theories"}, path...)...))
	if err != nil {
		t.Fatal(err)
	}
	return b
}

// TestPinnedQuantifierFiles checks every pin, and that no file gets a type error
// where upstream has none. A file of the group "decided" must get exactly
// upstream's type errors; one of the group "open" may be refused.
func TestPinnedQuantifierFiles(t *testing.T) {
	var m struct {
		Rows []struct {
			File, SHA256, Group string
			Ignored             bool `json:"ignored_upstream"`
			Errors              []struct {
				Line int
				ID   string
			}
		}
	}
	if err := json.Unmarshal(theoryDoc(t, "manifest.json"), &m); err != nil {
		t.Fatal(err)
	}
	if len(m.Rows) == 0 {
		t.Fatal("no pinned file")
	}
	for _, row := range m.Rows {
		t.Run(row.File, func(t *testing.T) {
			src := theoryDoc(t, "upstream", filepath.FromSlash(row.File))
			if sum := sha256.Sum256(src); hex.EncodeToString(sum[:]) != row.SHA256 {
				t.Fatal("the pinned file was changed")
			}
			if row.Ignored {
				return // upstream does not run it, so it has no expected result
			}
			var want []int
			for _, e := range row.Errors {
				if e.ID == "type_error" {
					want = append(want, e.Line)
				}
			}
			got, _, err := sharedLines(row.File, src)
			if len(got) == 0 && err != nil && row.Group == "open" {
				t.Logf("refused: %v", err)
				return
			}
			if !slices.Equal(got, want) {
				t.Errorf("type errors in lines %v (%v), want %v", got, err, want)
			}
		})
	}
}

// bodyOf closes a condition over the integers named, as thQuantifier does.
func bodyOf(t *testing.T, r *jumpRun, body func(i sliceInt) sliceBool) (*logic.Term, error) {
	t.Helper()
	from := thMark{names: r.terms.next, terms: r.logic().Size()}
	i := r.terms.fresh("i")
	b := r.logic()
	return thClose(r, from, []*logic.Term{r.intTerm(i)}, nil, b.True(), r.boolTerm(body(i)), false)
}

func TestValuesInABodyDependOnItsVariable(t *testing.T) {
	r := termRun()
	b := r.logic()
	z := logic.IntSort()
	f := b.Func("f", []*logic.Sort{z}, z)
	v := b.Var("0.0 Int", z)
	forall := func(body *logic.Term) *logic.Term { return b.Forall([]*logic.Term{v}, nil, body) }

	// termInt gives f(i) a name. As a constant it would have one value for all i.
	got, err := bodyOf(t, r, func(i sliceInt) sliceBool {
		return sliceRel("eq", r.termInt(b.Apply(f, r.intTerm(i))), i)
	})
	if err != nil || got != forall(b.Eq(b.Apply(f, v), v)) {
		t.Errorf("f(i) == i became %v, %v", got, err)
	}

	// A choice, as the lowering of ?: records it: i < 2 ? i : f(i).
	got, err = bodyOf(t, r, func(i sliceInt) sliceBool {
		c, p, q := sliceRel("lt", i, sliceNum(2)), i, r.termInt(b.Apply(f, r.intTerm(i)))
		n := r.terms.fresh("(choice)")
		r.meaning[n.names()[0]] = sliceAny(sliceAll(c, sliceRel("eq", n, p)), sliceAll(sliceNot(c), sliceRel("eq", n, q)))
		return sliceRel("le", n, sliceNum(1))
	})
	one := b.Int(1)
	a, c := forall(b.Le(b.Ite(b.Lt(v, b.Int(2)), v, b.Apply(f, v)), one)), forall(b.Le(b.Ite(b.Le(b.Int(2), v), b.Apply(f, v), v), one))
	if err != nil || got != a && got != c {
		t.Errorf("the choice became %v, %v", got, err)
	}

	// A value that is not a function of i, such as an unknown read, is refused.
	if q, err := bodyOf(t, r, func(i sliceInt) sliceBool { return sliceRel("eq", r.terms.fresh("read"), i) }); err == nil {
		t.Errorf("an unknown value was closed over: %s", q)
	}
	if q, err := bodyOf(t, r, func(i sliceInt) sliceBool {
		return termBool(b.Eq(b.Fresh("read", z), r.intTerm(i)))
	}); err == nil {
		t.Errorf("an unknown value of the builder was closed over: %s", q)
	}
	// One from before the quantifier is the same for all i, and stays.
	n := r.terms.fresh("n")
	if q, err := bodyOf(t, r, func(i sliceInt) sliceBool { return sliceRel("le", i, n) }); err != nil || q != forall(b.Le(v, r.intTerm(n))) {
		t.Errorf("i <= n became %v, %v", q, err)
	}
	if b.Err() != nil {
		t.Fatal(b.Err())
	}
}

// A fact of r.always about a bound value would be missing for the variable (F40, P15).
func TestFactsAboutBoundValuesAreNotLost(t *testing.T) {
	r := termRun()
	b := r.logic()
	z := logic.IntSort()
	f := b.Func("f", []*logic.Sort{z}, z)
	n := r.intTerm(r.terms.fresh("n"))
	r.always(b.Le(b.Int(0), b.Apply(f, n)))
	from, known := thMark{names: r.terms.next, terms: b.Size()}, len(r.valid)
	r.always(b.Le(b.Int(1), b.Apply(f, n)))
	if len(r.valid) != known+1 || thLost(r, from, known) {
		t.Errorf("a fact about a value from before the quantifier counts as lost")
	}
	i := r.intTerm(r.terms.fresh("i"))
	r.always(b.Le(b.Int(0), b.Apply(f, i)))
	if !thLost(r, from, known) {
		t.Errorf("a fact about the bound value was not noticed")
	}
	if b.Err() != nil {
		t.Fatal(b.Err())
	}
}

func TestQuantifiersInsideQuantifiers(t *testing.T) {
	r := termRun()
	b := r.logic()
	z := logic.IntSort()
	got, err := bodyOf(t, r, func(i sliceInt) sliceBool {
		in, err := bodyOf(t, r, func(j sliceInt) sliceBool { return sliceRel("le", i, j) })
		if err != nil {
			t.Fatal(err)
		}
		return termBool(in)
	})
	outer, inner := b.Var("1.0 Int", z), b.Var("0.0 Int", z)
	want := b.Forall([]*logic.Term{outer}, nil, b.Forall([]*logic.Term{inner}, nil, b.Le(outer, inner)))
	if err != nil || b.Err() != nil || got != want {
		t.Errorf("got %v (%v, %v), want %s", got, err, b.Err(), want)
	}
}

// What a body needs is an obligation of the function; what a trigger names is not.
func TestObligationsOfABody(t *testing.T) {
	_, p, err := sharedLines("quant_seqs.gobra", theoryDoc(t, "own", "quant_seqs.gobra"))
	if err != nil {
		t.Skipf("the collections lane is not merged: %v", err)
	}
	found := map[string]bool{}
	for _, f := range p.Functions {
		if f.Loops == nil {
			continue
		}
		for _, o := range f.Loops.Obligations {
			if id, ok := GobraID(o.Reason); ok && strings.HasPrefix(id, "assert_error:seq_index") {
				found[f.Name] = true
			}
		}
	}
	if !found["quant.bad_index"] || found["quant.trigger_only"] {
		t.Errorf("index obligations: %v", found)
	}
}

func TestQuantifiedPermissionsAreRefused(t *testing.T) {
	_, p, err := sharedLines("p.gobra", []byte("package p\n\nrequires forall p *int :: { *p } acc(p)\nfunc f() {\n}\n"))
	if err == nil && (p == nil || len(p.Outside) == 0) {
		t.Errorf("a quantified permission was accepted: %+v", p)
	}
}
