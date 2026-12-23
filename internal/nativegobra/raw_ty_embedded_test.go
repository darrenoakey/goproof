package nativegobra_test

import (
	"crypto/sha256"
	"encoding/hex"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// Members that a struct has from an embedded interface, and predicates that it has from
// any embedded type (review T63). Written before the code. Not compiled.

const embeddedInterface = `package embedded

type I interface {
	pred Mem()

	M()
}

type Foo struct {
	f int
}

pred (r Foo) Inv() {
	r.f == 1
}

pred (r *Foo) Own() {
	acc(r)
}

`

// TestEmbeddedMembers has one source for each case, since one refusal in a file would hide
// a false type error in it. A case without // ERR is legal in Gobra: it may be refused, and
// must not have a type error. The others must have errors on the marked lines only.
func TestEmbeddedMembers(t *testing.T) {
	for name, src := range map[string]string{
		"method of an interface": `
type S struct{ I }

func f(s S) {
	s.M()
}
`,
		"predicate of an interface": `
type S struct{ I }

requires s.Mem()
func f(s S) {
}
`,
		"two levels": `
type S struct{ I }

type T struct{ S }

func f(t T, p *T) {
	t.M()
	p.M()
}
`,
		"predicate of a struct": `
type S struct{ Foo }

requires s.Inv()
func f(s S) {
}
`,
		"predicate of an embedded pointer": `
type S struct{ *Foo }

requires s.Own()
func f(s S) {
}
`,
		"a named pointer": `
type S struct{ I }

type P *S

func f(p P) {
	p.M()
}
`,
		// g.M is the interface's: a method of *S is not one of gpointer[S].
		"a ghost pointer": `
type G interface {
	ghost
	decreases
	N()
}

type S struct{ G }

ghost
decreases
func (r *S) N() {
}

ghost
decreases
func f(g gpointer[S]) {
	g.N()
}
`,
		// The method of the interface is at depth 1 and that of A at depth 2.
		"before a deeper method": `
type A struct{}

func (a A) M(x int) {
}

type B struct{ A }

type S struct {
	B
	I
}

func f(s S) {
	s.M()
}
`,
		// Gobra looks for a method at any depth before it looks for a field.
		"before a field": `
type S struct {
	I
	M int
}

func f(s S) {
	s.M()
}
`,
		"not a member": `
type S struct {
	I
	Foo
}

func f(s S, p *S) {
	x := s.f
	i := s.I
	y := s.missing // ERR
	p.N() // ERR
}
`,
	} {
		src = embeddedInterface + strings.TrimPrefix(src, "\n")
		var want []int
		for i, line := range strings.Split(src, "\n") {
			if strings.HasSuffix(line, "// ERR") {
				want = append(want, i+1)
			}
		}
		got, refused := typeErrorLines("embedded.gobra", []byte(src))
		switch {
		case refused != nil && len(want) != 0:
			t.Errorf("%s: refused: %v", name, refused)
		case refused != nil:
			t.Logf("%s: undecided: %v", name, refused)
		case !slices.Equal(got, want):
			t.Errorf("%s: type errors on %v, want %v", name, got, want)
		}
	}
}

// TestEmbeddedInterfaceUpstream: the unchanged file of the finding has no type error.
func TestEmbeddedInterfaceUpstream(t *testing.T) {
	const file, sum = "issues/001053-1.gobra", "0db806dee0cc27ae51752a0cad8cf1fa54daef4311eb3af39f2ebb3431c6276c"
	src, err := os.ReadFile(filepath.Join("..", "..", "docs", "parity-lanes", "types", "upstream", filepath.FromSlash(file)))
	if err != nil {
		t.Fatal(err)
	}
	if got := sha256.Sum256(src); hex.EncodeToString(got[:]) != sum {
		t.Fatalf("%s is not the pinned file", file)
	}
	lines, refused := typeErrorLines(file, src)
	if len(lines) != 0 {
		t.Errorf("%s: type errors on %v, want none", file, lines)
	} else if refused != nil {
		t.Logf("%s: undecided: %v", file, refused)
	}
}

// TestDeeperInterface: a promoted method that is shallower than the member of an embedded
// interface is the one that counts, so the file is typed (V3 of CROSS-inventory.md). One as
// deep as the method, or less deep, is refused as before. Written before the code.
func TestDeeperInterface(t *testing.T) {
	const types = `package deeper

type I interface {
	m() (r int)
}

type B struct{}

func (b B) m() (r int) {
	return 1
}

type C struct{ I }

type D struct{ B }

`
	for _, row := range []struct {
		name, src string
		typed     bool
	}{
		{"deeper", "type T struct {\n\tB\n\tC\n}\n", true},
		{"two deeper", "type E struct{ C }\n\ntype T struct {\n\tD\n\tE\n}\n", true},
		{"as deep", "type T struct {\n\tD\n\tC\n}\n", false},
		{"less deep", "type T struct {\n\tD\n\tI\n}\n", false},
	} {
		src := types + row.src + "\nfunc f(t T) {\n\tx := t.m()\n}\n"
		lines, refused := typeErrorLines("deeper.gobra", []byte(src))
		switch {
		case row.name == "as deep": // two of one depth are an error at the struct
			if refused == nil && len(lines) == 0 {
				t.Errorf("%s: accepted", row.name)
			}
		case len(lines) != 0:
			t.Errorf("%s: type errors on %v", row.name, lines)
		case row.typed && refused != nil:
			t.Errorf("%s: refused: %v", row.name, refused)
		case !row.typed && refused == nil:
			t.Errorf("%s: accepted, and the promoted method is the wrong one", row.name)
		}
	}
}
