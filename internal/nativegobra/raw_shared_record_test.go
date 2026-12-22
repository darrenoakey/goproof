package nativegobra_test

import (
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

const pairType = "package p\ntype pair struct { left, right int }\n"

func TestSharedRecordsAndMethods(t *testing.T) {
	const (
		incr = "requires acc(&x.left) && acc(&x.right)\nensures acc(&x.left) && acc(&x.right)\nensures x.left == old(x.left) + n && x.right == old(x.right)\nfunc (x *pair) incr(n int) { x.left += n }\n"
		half = "requires acc(&x.left, 1/2)\nensures acc(&x.left, 1/2)\nfunc (x *pair) look() { }\n"
		take = "requires acc(&x.left)\nfunc (x *pair) take() { }\n"
		both = "requires acc(&x.left) && acc(&y.left)\nensures acc(&x.left) && acc(&y.left)\nfunc (x *pair) both(y *pair) { }\n"

		falsePost = "record postcondition"
		noHold    = "assertion: acc exceeds held permission"
		noGive    = "record call requires sufficient permission"
	)
	for _, tc := range []struct{ name, src, status, reason string }{
		// The first three were proved before contracts were tied to the
		// parameters' original values.
		{"ensures reads the int argument, not its copy", "requires acc(&x.left)\nensures acc(&x.left) && x.left == n\nfunc g(x *pair, n int) { n = 0\nx.left = 0 }", refuted, falsePost},
		{"ensures reads the pointer argument, not its copy", "requires acc(&x.left) && acc(&y.left) && y.left == 5\nensures acc(&x.left) && x.left == 5\nfunc g(x *pair, y *pair) { x = y }", refuted, falsePost},
		{"a moved pointer still returns the original's permission", "requires acc(&x.left) && acc(&y.left)\nensures acc(&x.left) && x.left == old(x.left)\nfunc g(x *pair, y *pair) { x = y\nx.left = 9 }", "proved", ""},
		{"a write through a moved pointer reaches the other cell", "requires acc(&x.left) && acc(&y.left)\nensures acc(&y.left) && y.left == old(y.left)\nfunc g(x *pair, y *pair) { x = y\nx.left = 9 }", refuted, falsePost},

		{"a write through the address is seen by the variable", "func g() { x@ := pair{1, 2}\np := &x\np.left = 7\nassert x.left == 7 && x.right == 2 && acc(&x.left) }", "proved", ""},
		{"and is not framed away", "func g() { x@ := pair{1, 2}\np := &x\np.left = 7\nassert x.left == 1 }", refuted, "assertion"},
		{"variables do not share cells", "func g() { x@ := pair{1, 2}\ny@ := pair{1, 2}\nassert &x != &y\nx.left = 7\nassert y.left == 1 }", "proved", ""},
		{"address and variable are one permission", "func g() { x@ := pair{1, 2}\np := &x\nassert acc(&x.left) && acc(&p.left) }", refuted, noHold},
		{"halves through both names add up", "func g() { x@ := pair{1, 2}\np := &x\nassert acc(&x.left, 1/2) && acc(&p.left, 1/2) && acc(&x.right) }", "proved", ""},
		{"an assertion takes nothing", "func g() { x@ := pair{1, 2}\nassert acc(&x.left)\nassert acc(&x.left)\nx.left = 3 }", "proved", ""},

		{"method effect", incr + "func g() { p := &pair{1, 2}\np.incr(4)\np.incr(4)\nassert p.left == 9 && p.right == 2 }", "proved", ""},
		{"method effect on a shared variable", incr + "func g() { x@ := pair{1, 2}\n(&x).incr(4)\nassert x.left == 5 }", "proved", ""},
		{"old value does not survive the method", incr + "func g() { x@ := pair{1, 2}\n(&x).incr(4)\nassert x.left == 1 }", refuted, "assertion"},
		{"another variable is framed", incr + "func g() { x@ := pair{1, 2}\ny@ := pair{8, 9}\n(&x).incr(4)\nassert y.left == 8 }", "proved", ""},
		{"a kept half frames the value", half + "func g() { p := &pair{1, 2}\np.look()\np.look()\nassert p.left == 1\np.left = 2 }", "proved", ""},
		{"a given permission is gone", take + "func g() { p := &pair{1, 2}\np.take()\nassert acc(&p.right) && p.right == 2\nassert acc(&p.left) }", refuted, noHold},
		{"and cannot be given twice", take + "func g() { p := &pair{1, 2}\np.take()\np.take() }", refuted, noGive},
		{"aliased receiver and argument", both + "func g() { p := &pair{1, 2}\np.both(p) }", refuted, noGive},
		{"distinct receiver and argument", both + "func g() { p := &pair{1, 2}\nq@ := pair{1, 2}\np.both(&q) }", "proved", ""},
		{"a nil receiver has no permission", take + "requires acc(&y.left)\nfunc g(y *pair) { p := &pair{1, 2}\np = nil\np.take() }", refuted, "record call requires nonnull cells and feasible aliased permissions"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got := proveArraySource(t, pairType+tc.src+"\n")["g"]
			if got.Status != tc.status || tc.reason != "" && got.Reason != tc.reason {
				t.Fatalf("want %s %q, got %+v", tc.status, tc.reason, got)
			}
		})
	}
}

func TestMethodFaultsStayWithTheMethod(t *testing.T) {
	out := proveArraySource(t, pairType+"requires acc(&x.left)\nensures acc(&x.left) && x.left == 5\nfunc (x *pair) assign() { x.left = 4 }\nfunc g() { p := &pair{1, 2}\np.assign()\nassert p.left == 5 }\n")
	if out["pair.assign"].Status != refuted || out["g"].Status != undecided || out["g"].BlockedBy != "pair.assign" {
		t.Fatalf("got %+v", out)
	}
}

func TestSharedRecordRefusals(t *testing.T) {
	const m = "requires acc(&x.left)\nfunc (x *pair) take() { }\n"
	for _, src := range []string{
		"func g() { x := pair{1, 2}\nassert x.left == 1 }",           // not shared
		"func g() { x := pair{1, 2}\np := &x\nassert acc(&p.left) }", // address of an exclusive variable
		m + "func g() { x@ := pair{1, 2}\nx.take() }",                // Go would take the address silently
		"func g() { x@ := pair{1, 2}\ny@ := x\nassert y.left == 1 }", // copies of whole values
		"func g() { x@ := pair{1, 2}\nx = pair{3, 4}\nassert x.left == 3 }",
		"func g() { x@ := pair{1, 2}\np@ := &x\nassert p.left == 1 }", // shared pointer variable
		"func g() { n@ := 1\nx@ := pair{1, 2}\nassert n == x.left }",  // shared int
		"func g() { x@ := pair{1, 2}\nx@ = pair{1, 2}\nassert x.left == 1 }",
		"func g(x@ pair) { assert x.left == 1 }",
		"func g@() { x@ := pair{1, 2}\nassert x.left == 1 }",
		"func g() { x@@ := pair{1, 2}\nassert x.left == 1 }",
		"func g() { x@ := pair{1, 2}\nassert x == x }",
		"func g() { x@ := pair{1, 2}\nassert acc(&x) }",
		"func g() { x@ := pair{1, 2}\nassert acc(x.left) }",
		"func g() { x@ := pair{1, 2}\nassert !acc(&x.left) }",
		"func g() { x@ := pair{1, 2}\nassert acc(&x.left) || x.left == 1 }",
		"func g() { x@ := pair{1, 2}\nassert acc(&x.left, 1/0) }",
		"func g() { x@ := pair{1, 2}\nassert acc(&x.left, 3/2) }",
		"func g() { x@ := pair{1, 2}\nassert x.left }",
		"func g() { x@ := pair{1, 2}\nassert old(x.left) == 1 }",
		"func g() { x@ := pair{1, 2}\nx.left *= 2\nassert x.left == 2 }",
		"requires acc(&x.left)\nensures m == 1\nfunc g(x *pair) { m := 1\nx.left = m }", // a body local in a contract
		"requires acc(&x.left)\nensures acc(&x.left) && x.left + 1\nfunc g(x *pair) { }",
		"requires acc(&x.left)\nfunc (x pair) g() { }",
		"requires acc(&x.left)\nfunc (x *pair) g() { x.g() }",
		"func g() { x@ := pair{1, 2}\nif x.left == 1 { x := &pair{3, 4}\nx.left = 5 }\nassert x.left == 1 }", // ambiguous name
	} {
		if p, err := front.LoadGobraFile("p.gobra", []byte(pairType+src+"\n")); err == nil {
			t.Errorf("admitted: %s: %+v", src, p)
		}
	}
	src := []byte(pairType + "func g() { x@ := pair{1, 2}\nassert x.left == 1 }\n")
	if p, err := front.LoadGobraSnapshot("p.gobra", src, front.RawOptions{Overflow: true}); err == nil {
		t.Errorf("checked arithmetic with shared records must be refused, got %+v", p)
	}
}
