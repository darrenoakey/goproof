package front

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"go/ast"
	"math/big"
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

// valid lists what r.always knows, as terms.
func validTerms(r *jumpRun) (out []*logic.Term) {
	for _, f := range r.valid {
		out = append(out, r.boolTerm(f))
	}
	return out
}

// A fact of r.always about a bound value has to hold for the variable (F40, P15).
func TestFactsAboutBoundValuesAreClosed(t *testing.T) {
	r := termRun()
	b := r.logic()
	z := logic.IntSort()
	f, g := b.Func("f", []*logic.Sort{z}, z), b.Func("g", []*logic.Sort{z, z, z}, z)
	v := func(level string) *logic.Term { return b.Var(level+".0 Int", z) }
	zero := b.Int(0)
	n := r.intTerm(r.terms.fresh("n"))
	before := b.Le(zero, b.Apply(f, n))
	r.always(before)

	// One about a value from before the quantifier stays as it is.
	_, err := bodyOf(t, r, func(i sliceInt) sliceBool {
		r.always(b.Le(b.Int(1), b.Apply(f, n)), b.Le(zero, b.Apply(f, r.intTerm(i))))
		return sliceRel("le", i, i)
	})
	about := func(vars []*logic.Term, x *logic.Term) *logic.Term {
		return b.Forall(vars, [][]*logic.Term{{x}}, b.Le(zero, x))
	}
	want := []*logic.Term{before, b.Le(b.Int(1), b.Apply(f, n)), about([]*logic.Term{v("0")}, b.Apply(f, v("0")))}
	if got := validTerms(r); err != nil || !slices.Equal(got, want) {
		t.Errorf("got %v (%v), want %v", got, err, want)
	}

	// Three quantifiers: each closes over its own variable, and the result is one
	// fact over all three, with names that do not meet.
	r.valid = nil
	in := func(body func(sliceInt)) func(sliceInt) sliceBool {
		return func(i sliceInt) sliceBool { body(i); return sliceTrue }
	}
	_, err = bodyOf(t, r, in(func(i sliceInt) {
		_, err := bodyOf(t, r, in(func(j sliceInt) {
			if _, err := bodyOf(t, r, in(func(k sliceInt) {
				r.always(b.Le(zero, b.Apply(g, r.intTerm(i), r.intTerm(j), r.intTerm(k))))
			})); err != nil {
				t.Error(err)
			}
		}))
		if err != nil {
			t.Error(err)
		}
	}))
	want = []*logic.Term{about([]*logic.Term{v("2"), v("1"), v("0")}, b.Apply(g, v("2"), v("1"), v("0")))}
	if got := validTerms(r); err != nil || !slices.Equal(got, want) {
		t.Errorf("nested: got %v (%v), want %v", got, err, want)
	}
	if b.Err() != nil {
		t.Fatal(b.Err())
	}
}

func TestClosedFactsKeepTheirTypes(t *testing.T) {
	r := termRun()
	b := r.logic()
	z := logic.IntSort()
	f := b.Func("f", []*logic.Sort{z}, z)
	from := thMark{names: r.terms.next, terms: b.Size()}
	i, k := r.intTerm(r.terms.fresh("i")), r.intTerm(r.terms.fresh("k"))
	range8 := func(x *logic.Term) *logic.Term { return b.And(b.Le(b.Int(0), x), b.Le(x, b.Int(255))) }
	r.always(b.Lt(b.Apply(f, i), b.Int(256)))
	_, err := thClose(r, from, []*logic.Term{i, k}, nil, b.And(range8(i), range8(k)), b.Eq(i, k), false)
	v := b.Var("0.0 Int", z)
	want := b.Forall([]*logic.Term{v}, [][]*logic.Term{{b.Apply(f, v)}}, b.Implies(range8(v), b.Lt(b.Apply(f, v), b.Int(256))))
	if got := validTerms(r); err != nil || b.Err() != nil || !slices.Equal(got, []*logic.Term{want}) {
		t.Errorf("got %v (%v, %v), want %s", got, err, b.Err(), want)
	}
}

func TestFactsThatCannotBeClosedRefuseTheQuantifier(t *testing.T) {
	z := logic.IntSort()
	for name, body := range map[string]func(r *jumpRun, b *logic.Builder, i *logic.Term) sliceBool{
		"an unknown value in the fact": func(r *jumpRun, b *logic.Builder, i *logic.Term) sliceBool {
			r.always(b.Le(i, b.Fresh("read", z)))
			return sliceTrue
		},
		// r.define gives c one of two values; taking the first would be a false proof.
		"a definition with two solutions": func(r *jumpRun, b *logic.Builder, i *logic.Term) sliceBool {
			c := b.Fresh("c", z)
			r.define(c, b.Or(b.Eq(c, b.Int(1)), b.Eq(c, b.Int(2))))
			return termBool(b.Le(c, i))
		},
		"a definition that is a bound": func(r *jumpRun, b *logic.Builder, i *logic.Term) sliceBool {
			c := b.Fresh("c", z)
			r.define(c, b.Le(b.Int(0), c))
			return termBool(b.Le(c, i))
		},
	} {
		r := termRun()
		b := r.logic()
		if q, err := bodyOf(t, r, func(i sliceInt) sliceBool { return body(r, b, r.intTerm(i)) }); err == nil {
			t.Errorf("%s: closed to %s", name, q)
		}
	}
	r := termRun()
	b := r.logic()
	q, err := bodyOf(t, r, func(i sliceInt) sliceBool {
		c := b.Fresh("c", z)
		r.define(c, b.Eq(c, b.Add(r.intTerm(i), b.Int(1))))
		return termBool(b.Le(c, b.Int(9)))
	})
	v := b.Var("0.0 Int", z)
	if want := b.Forall([]*logic.Term{v}, nil, b.Le(b.Add(v, b.Int(1)), b.Int(9))); err != nil || q != want {
		t.Errorf("a definition by an equation: got %v, %v", q, err)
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

// A Fresh handler that states the range of its value with r.define, not in the state,
// would lose it: thBound refuses the variable.
func TestABoundConstantWithADefinitionIsRefused(t *testing.T) {
	id := ast.NewIdent("p")
	typ := &feType{Kind: "domain"} // a kind that thLosesType lets through
	defer func(f func(*jumpRun, string, *feType, jumpState) (any, jumpState)) { feLowerings.Fresh[typ.Kind] = f }(feLowerings.Fresh[typ.Kind])
	c := &feCheck{types: map[ast.Expr]*feType{id: typ}, data: map[string]any{}, uses: map[*ast.Ident]*feEntity{}, meaning: map[ast.Node]any{}}
	z := logic.IntSort()
	for _, defines := range []bool{false, true} {
		r := termRun()
		r.lowering = feLowered{c: c}
		feLowerings.Fresh[typ.Kind] = func(r *jumpRun, name string, _ *feType, s jumpState) (any, jumpState) {
			b := r.logic()
			v := b.Fresh(name, z)
			if defines {
				r.define(v, b.Le(b.Int(0), v))
			}
			return thData{v}, s
		}
		got, _ := thBound(r, ast.NewIdent("x"), id, jumpState{})
		if r.err != nil || (got == nil) != defines {
			t.Errorf("defined %t: got %v, %v", defines, got, r.err)
		}
	}
}

// The length of an array comes from its type, which a bound reference does not have here
// (F41): closed over it, the fact would be one about every array.
func TestLengthsOfBoundArraysAreRefused(t *testing.T) {
	r := termRun()
	b := r.logic()
	three := big.NewInt(3)
	from := thMark{names: r.terms.next, terms: b.Size()}
	p := b.Fresh("p", heapRefSort())
	r.always(heapArrayFacts(b, HeapRef{t: p}, three)...)
	if q, err := thClose(r, from, []*logic.Term{p}, nil, b.True(), b.Eq(p, p), false); err == nil {
		t.Errorf("a length was closed over a reference: %v, facts %v", q, validTerms(r))
	}

	// Behind an integer the array keeps its type, so the fact holds for every index.
	r = termRun()
	b = r.logic()
	a := b.Const("a", heapRefSort())
	at := b.Func("at", []*logic.Sort{heapRefSort(), logic.IntSort()}, heapRefSort())
	if _, err := bodyOf(t, r, func(i sliceInt) sliceBool {
		r.always(heapArrayFacts(b, HeapRef{t: b.Apply(at, a, r.intTerm(i))}, three)...)
		return sliceRel("le", i, i)
	}); err != nil || b.Err() != nil {
		t.Errorf("a length behind an index was refused: %v, %v", err, b.Err())
	}

	pointer := func(e *feType) *feType { return &feType{Kind: "pointer", Elem: e} }
	seq := func(e *feType) *feType { return &feType{Kind: "seq", Elem: e} }
	array := &feType{Kind: "array", Elem: feInt, Len: three}
	record := &feType{Kind: "struct", Fields: []feFieldType{{Name: "x", Type: feInt}}}
	c := &feCheck{data: map[string]any{}}
	for _, typ := range []*feType{
		pointer(array), pointer(record), pointer(feInt), pointer(pointer(record)), seq(pointer(record)), seq(pointer(feInt)),
		{Kind: "dict", Key: feInt, Elem: pointer(array)}, {Kind: "array", Elem: pointer(feInt), Len: three}, {Kind: "array", Elem: pointer(record), Len: three},
		{Kind: "gomap", Key: feInt, Elem: feInt}, {Kind: "struct", Fields: []feFieldType{{Name: "p", Type: pointer(feInt)}}}, {Kind: "a kind of the future"},
	} {
		if !thLosesType(c, typ, map[*thAdt]bool{}) {
			t.Errorf("a quantifier over %v would take in values of other types", typ)
		}
	}
	for _, typ := range []*feType{feInt, seq(feInt), array, record, {Kind: "interface"}} {
		if thLosesType(c, typ, map[*thAdt]bool{}) {
			t.Errorf("a quantifier over %v is refused without need", typ)
		}
	}
}

// All but the last were, or could be, proved by a length that a quantifier gave to all
// arrays, or by a quantifier that took in pointers of another type (F41, P28, P29). The last
// one holds in Gobra too, and can be decided once pointers have the sorts of Gobra.
func TestQuantifiersOverPointersToCellsAreRefused(t *testing.T) {
	for name, src := range map[string]string{
		"another array": `func f(q *[4]int) {
	assert forall p *[3]int :: p != nil ==> len(p) == 3
	if q != nil {
		assert len(q) == 4
		assert false
	}
}`,
		"a slice": `func f(s []int) {
	assert forall p *[3]int :: p != nil ==> len(p) == 3
	if len(s) == 5 {
		assert false
	}
}`,
		"assumed": `requires forall p *[3]int :: p == nil
func f(q *[4]int) {
	assert q == nil
}`,
		"another struct": `type S struct { x int }
type T struct { y, z int }

ensures forall p *S :: { &p.x } &p.x == nil
func g()

func f(q *T) {
	g()
	assert &q.y == nil
}`,
		"arrays of pointers to another struct": `type S struct { x int }
type T struct { y, z int }

ensures forall a [1]*S :: { &a[0].x } &a[0].x == nil
func g()

func f(b [1]*T) {
	g()
	assert &b[0].y == nil
}`,
		"arrays of other pointers": `type S struct { x int }

ensures forall a [1]*int :: { a[0] } a[0] == nil
func h()

func k(b [1]*S) {
	h()
	assert b[0] == nil
}`,
		"fields of one struct": `type pair struct { f, g int }

func f() {
	assert forall p, q *pair :: p != nil && q != nil && p != q ==> &p.f != &q.f
}`,
	} {
		lines, p, err := sharedLines("p.gobra", []byte("package p\n\n"+src+"\n"))
		if len(lines) != 0 {
			t.Errorf("%s: type errors in lines %v", name, lines)
		}
		if err == nil && (p == nil || len(p.Outside) == 0) {
			t.Errorf("%s: accepted: %+v", name, p)
		}
	}
}
