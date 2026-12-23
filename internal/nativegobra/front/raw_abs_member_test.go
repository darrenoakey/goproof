package front

import (
	"go/token"
	"testing"
)

const absMemberSource = `package members

type I interface {
	M()
}

type J interface {
	N()
}

type Deep struct{}

func (d Deep) M() {
}

type B struct{ Deep }

// I has M at depth 1 and Deep has it at depth 2.
type Both struct {
	B
	I
}

type NotAsked struct {
	B
	J
}

type Own struct {
	B
	I
}

func (o Own) M() {
}

type Pointer struct{ a int }

func (p *Pointer) M() {
}

// The method set of PointerOver has M of Deep, that of *PointerOver has its own.
type PointerOver struct{ Deep }

func (p *PointerOver) M() {
}
`

// A receiver gpointer[T] puts the method into the set of neither T nor *T.
const absGhostMemberSource = `
type Ghost struct{ a int }

ghost
func (g gpointer[Ghost]) M() {
}

type GhostOver struct{ Deep }

ghost
func (g gpointer[GhostOver]) M() {
}

type InGhost struct{ Ghost }
`

type absMemberCase struct {
	typ     string
	pointer bool
	want    string // the type that declares the method, "" for none, "?" if refused
}

// absMembersOf compares the method M of each type with nonAddressableMethodSet
// (MemberResolution.scala:272-280). There, of two depths the smaller one wins
// (AdvancedMemberSet.scala:28-37), whatever has the method.
func absMembersOf(t *testing.T, src string, cases []absMemberCase) {
	t.Helper()
	f, err := parseGobra(token.NewFileSet(), "members.gobra", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	c, err := feCheckFile(f)
	if err != nil {
		t.Fatal(err)
	}
	if len(c.issues) != 0 {
		t.Fatal(c.issues)
	}
	owner := func(typ *feType) (out string) {
		defer func() {
			if r := recover(); r != nil {
				if _, ok := r.(feStop); !ok {
					panic(r)
				}
				out = "?"
			}
		}()
		n := absMemberOf(c, typ, "M")
		for d, ms := range c.methods {
			if n != nil && ms["M"] == n {
				return (&feType{Kind: "named", Decl: d}).String()
			}
		}
		if n != nil {
			return "a method of no type"
		}
		return ""
	}
	for _, r := range cases {
		typ, name := c.pkg[r.typ].typ, r.typ
		if r.pointer {
			typ, name = &feType{Kind: "pointer", Elem: typ}, "*"+name
		}
		want := r.want
		if want != "" && want != "?" {
			want = c.pkg[want].typ.String()
		}
		if got := owner(typ); got != want {
			t.Errorf("%s has M of %q, want %q", name, got, want)
		}
	}
}

// Request 18 of the types lane: an implementation proof must not be about a deeper
// method than the one that Go and Gobra take.
func TestAbsMemberNextToInterface(t *testing.T) {
	absMembersOf(t, absMemberSource, []absMemberCase{
		{"Deep", false, "Deep"},
		{"B", false, "Deep"},
		{"B", true, "Deep"},
		{"Both", false, "?"},
		{"Both", true, "?"},
		{"NotAsked", false, "Deep"},
		{"Own", false, "Own"},
		{"Own", true, "Own"},
		{"Pointer", false, ""},
		{"Pointer", true, "Pointer"},
		{"PointerOver", false, "?"},
		{"PointerOver", true, "PointerOver"},
	})
}

// Request 16 of the types lane (MemberResolution.scala:264-281).
func TestAbsMemberOfGhostPointer(t *testing.T) {
	absMembersOf(t, absMemberSource+absGhostMemberSource, []absMemberCase{
		{"Ghost", false, ""},
		{"Ghost", true, ""},
		{"InGhost", false, ""},
		{"InGhost", true, ""},
		{"GhostOver", false, "?"},
		{"GhostOver", true, "?"},
	})
}

// Request 23 of the types lane: Shallow has M of Deep at depth 1 and that of I at depth 2,
// so the method counts (AdvancedMemberSet.scala:28-37).
func TestAbsMemberBeforeInterface(t *testing.T) {
	src := absMemberSource + `
type OverI struct{ I }

type Shallow struct {
	Deep
	OverI
}
`
	absMembersOf(t, src, []absMemberCase{
		{"Shallow", false, "Deep"},
		{"Shallow", true, "Deep"},
		{"OverI", false, "?"},
		{"Both", false, "?"},
	})
}
