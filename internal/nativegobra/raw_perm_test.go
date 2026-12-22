package nativegobra_test

import (
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestPermValues(t *testing.T) {
	const wrong, unwritable, unreadable = "assertion", "heap write needs full permission", "heap read needs positive permission"
	for _, tc := range []struct{ name, src, status, reason string }{
		{"two amounts add up", "requires p + q == 1 && p >= 0 && q >= 0\nrequires acc(x, p) && acc(x, q)\nfunc g(x *int, ghost p perm, ghost q perm) { *x = 1 }", "proved", ""},
		{"a sum does not bound its parts", "requires p + q == 1\nrequires acc(x, p) && acc(x, q)\nfunc g(x *int, ghost p perm, ghost q perm) { *x = 1 }", refuted, "contract is not well-formed: negative permission"},
		{"the same amounts through two pointers do not", "requires p + q == 1\nrequires p > 0 && q > 0\nrequires acc(x, p) && acc(y, q)\nfunc g(x *int, y *int, ghost p perm, ghost q perm) { *x = 1 }", refuted, unwritable},
		{"an amount above one is impossible", "requires p > 1\nrequires acc(x, p)\nfunc g(x *int, ghost p perm) { *x = 1 }", undecided, ""},
		{"contradictory requires is not a proof", "requires p > 0 && p < 0\nrequires acc(x, p)\nensures acc(x, 1)\nfunc g(x *int, ghost p perm) { }", undecided, ""},
		{"a later requires does not justify an earlier amount", "requires acc(x, p)\nrequires p > 0\nensures acc(x, p)\nfunc g(x *int, ghost p perm) { }", refuted, "contract is not well-formed: negative permission"},
		{"nil allows no positive amount", "requires acc(x, p)\nfunc g(x *int, ghost p perm) { }", refuted, "contract is not well-formed: negative permission"},
		{"no permission, no read", "func g(x *int) { v := *x\nassert noPerm == 0 }", refuted, unreadable},
		{"a third is exact", "func g() { assert perm(1/3) + 1/3 + 1/3 == writePerm }", "proved", ""},
		{"a third is not rounded", "func g() { assert perm(1/3) + 1/3 + 333333333/999999999 != writePerm }", refuted, wrong},
		{"integers truncate without a permission", "func g() { assert 1/2 == 0\nassert noPerm == 0 }", "proved", ""},
		{"a fraction needs a permission beside it", "func g() { m := 1/2\nassert m == noPerm }", "proved", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got := proveArraySource(t, "package p\n"+tc.src+"\n")["g"]
			if got.Status != tc.status || tc.reason != "" && got.Reason != tc.reason {
				t.Fatalf("want %s %q, got %+v", tc.status, tc.reason, got)
			}
		})
	}
}

func TestPermCallerOfPureFunction(t *testing.T) {
	out := proveArraySource(t, "package p\nghost pure func f() perm { return 1/3 }\nfunc g() { assert f() == 1/3 }\nfunc h() { assert f() == 1/2 }\n")
	if out["g"].Status != "proved" || out["h"].Status != refuted {
		t.Fatalf("got %+v", out)
	}
}

func TestPermRefusals(t *testing.T) {
	for _, src := range []string{
		"requires acc(x, _)\nensures acc(x, p)\nfunc g(x *int, ghost p perm) { }",
		"requires acc(x, p * p)\nfunc g(x *int, ghost p perm) { }",
		"requires acc(x, 1/p)\nfunc g(x *int, ghost p perm) { }",
		"requires acc(x, p / 0)\nfunc g(x *int, ghost p perm) { }",
		"requires acc(x, n/2) && noPerm == 0\nfunc g(x *int, n int) { }",
		"requires acc(x, p) && *x == 1\nfunc g(x *int, ghost p perm) { }",
		"requires p > 0 || acc(x, p)\nfunc g(x *int, ghost p perm) { }",
		"requires !acc(x, noPerm)\nfunc g(x *int) { }",
		"ensures m == noPerm\nfunc g() { m := noPerm }", // a local in a contract
		"requires p > 0\nfunc g(p perm) { }",            // not ghost
		"ghost func g() { assert noPerm == 0 }",
		"func g(ghost p perm) { p = 1/2\nassert p == 1/2 }",
		"func g(ghost p perm) { p := noPerm\nassert p == 0 }",
		"func g(ghost p perm) { if true { assert p == p } }",
		"func g(ghost p perm) { x := &p\nassert p == p }",
		"func g(ghost p perm) { ghost var m perm\nassert m == 0 }",
		"func g(ghost p perm) { ghost var m perm = 1\nassert m == p }",
		"func g(ghost p perm) { var m perm = 1/2\nassert m == p }",
		"func g() { m := 1\nghost m = 2\nassert m == noPerm }",
		"func g() { assert int8(200)/2 == noPerm }",
		"func g() { assert int8(1)/int16(2) == noPerm }",
		"func g() { assert perm(true) == noPerm }",
		"func g() { assert f() == noPerm }\nfunc f() perm { return noPerm }",
		"ghost pure func f() perm { return f() }",
		"ghost pure func f() perm { return h() }\nghost pure func h() perm { return f() }",
		"ghost pure func f(ghost p perm) perm { return p }",
		"ensures false\nghost pure func f() perm { return 1/2 }",
		"requires acc(x, noPerm)\nfunc f(x *int) { }\nrequires acc(x, 1/2)\nfunc g(x *int) { f(x) }",
		"requires acc(x, p)\nfunc g(x *int, ghost p perm) { }\nensures p == 0",
		"func g(x *int) int { m := noPerm }",
	} {
		if p, err := front.LoadGobraFile("p.gobra", []byte("package p\n"+src+"\n")); err == nil {
			t.Errorf("admitted: %s: %+v", src, p)
		}
	}
	src := []byte("package p\nfunc g() { assert noPerm == 0 }\n")
	if p, err := front.LoadGobraSnapshot("p.gobra", src, front.RawOptions{Overflow: true}); err == nil {
		t.Errorf("checked arithmetic with perm values must be refused, got %+v", p)
	}
}

// A verdict cannot tell nil from a cell here, because pointers are never
// compared. The counterexample can: held permission rules nil out.
func TestPermCounterexampleRespectsNil(t *testing.T) {
	got := proveArraySource(t, "package p\nrequires acc(x, perm(1/2))\nfunc g(x *int) { *x = 1 }\n")["g"]
	if got.Status != refuted || len(got.AbstractModel) == 0 || got.AbstractModel[0].Name != "x (cell, 0 is nil)" || got.AbstractModel[0].Value != "1" {
		t.Fatalf("want a refutation with x not nil, got %+v", got)
	}
}
