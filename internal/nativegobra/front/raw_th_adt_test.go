package front

import (
	"slices"
	"strings"
	"testing"
)

const thTree = "package p\n\nghost type tree adt {\n\tleaf { value int }\n\tnode { left, right tree }\n}\n\n"

// Line 8 is the first line after thTree. A row without lines must have no type
// error; the shared path may still refuse what it does not model.
func TestAdtTyping(t *testing.T) {
	for _, row := range []struct {
		name, src string
		lines     []int
	}{
		{"literal", "func f() { ghost x := node{leaf{1}, leaf{}} }\n", nil},
		{"too few fields", "func f() { ghost x := node{leaf{1}} }\n", []int{8}},
		{"wrong field type", "func f() { ghost x := leaf{true} }\n", []int{8}},
		{"unknown field name", "func f() { ghost x := leaf{val: 1} }\n", []int{8}},
		{"some fields by name", "func f() { ghost x := node{left: leaf{1}} }\n", nil},
		{"unknown member", "func f(ghost x tree) { assert x.isbranch }\n", []int{8}},
		{"members", "func f(ghost x tree) { assert x.isnode ==> x.left == x.left }\n", nil},
		{"too few patterns", "func f(ghost x tree) { assert match x {\n case node{_}: true\n case _: true } }\n", []int{9}},
		{"a pattern of another type", "func f(n int) { assert match n {\n case leaf{_}: true\n case _: true } }\n", []int{9}},
		{"cases of two types", "func f(ghost x tree) { ghost y := match x { case leaf{?v}: v\n case _: true } }\n", []int{8}},
		{"two defaults", "func f(ghost x tree) { assert match x { case _: true\n default: false } }\n", []int{8}},
		{"a name bound twice", "func f(ghost x tree) { assert match x { case node{?a, ?a}: true\n case _: true } }\n", []int{8}},
		{"a name of another case", "func f(ghost x tree) { assert match x { case leaf{?v}: v == 1\n case _: v == 1 } }\n", []int{9}},
	} {
		lines, _, err := sharedLines("p.gobra", []byte(thTree+row.src))
		if !slices.Equal(lines, row.lines) {
			t.Errorf("%s: type errors in lines %v (%v), want %v", row.name, lines, err, row.lines)
		}
	}
	twice := "package p\n\ntype X adt {\n\tA { x int }\n\tB { x int }\n}\n" // issues/000686-6
	if lines, _, err := sharedLines("p.gobra", []byte(twice)); !slices.Equal(lines, []int{3}) {
		t.Errorf("a field in two constructors: lines %v (%v), want 3", lines, err)
	}
}

// A match that may fit no case has an obligation of its own; one with a default,
// or in which a case always fits, has none.
func TestMatchObligations(t *testing.T) {
	_, p, err := sharedLines("matches.gobra", theoryDoc(t, "own", "matches.gobra"))
	if err != nil || p == nil {
		t.Fatalf("matches.gobra was not lowered: %v", err)
	}
	found := map[string]int{}
	for _, f := range p.Functions {
		if f.Loops == nil {
			continue
		}
		for _, o := range f.Loops.Obligations {
			if id, _ := GobraID(o.Reason); id == "match_error" {
				found[strings.TrimPrefix(f.Name, "matches.")]++
			}
		}
	}
	for name, want := range map[string]bool{"first": false, "bad_first": false, "numbers": false, "bound": true, "bad_none_fits": true, "bad_none_fits_in_an_expression": true} {
		if (found[name] > 0) != want {
			t.Errorf("%s: %d obligations of the match, want some: %t", name, found[name], want)
		}
	}
}

// Only a match without a default asks whether a case fits, and a call demands the
// permission of the case that does.
func TestMatchesWithPermissions(t *testing.T) {
	_, p, err := sharedLines("matches_acc.gobra", theoryDoc(t, "own", "matches_acc.gobra"))
	if err != nil || p == nil {
		t.Fatalf("matches_acc.gobra was not lowered: %v", err)
	}
	if len(p.Outside) != 0 {
		t.Fatalf("outside: %+v", p.Outside)
	}
	fits := map[string]bool{}
	calls := 0
	for _, f := range p.Functions {
		if f.Loops == nil {
			continue
		}
		for _, o := range f.Loops.Obligations {
			id, _ := GobraID(o.Reason)
			fits[f.Name] = fits[f.Name] || id == "match_error"
			if f.Name == "matches.bad_caller" && id == "precondition_error:permission_error" {
				calls++
			}
		}
	}
	if !fits["matches.bad_none_fits"] || fits["matches.either"] || fits["matches.gives"] {
		t.Errorf("obligations that some case fits: %v", fits)
	}
	if calls == 0 {
		t.Error("the call does not demand the permission of the case that fits")
	}
}
