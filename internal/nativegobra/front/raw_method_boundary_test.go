package front_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// A raw checked method call is verified modularly: the caller sees only the
// callee's declared requires and ensures, never its body. The callee's body
// is proved separately and its failure blocks the caller. Every case below
// is replayed from source; no gate or solver setting is changed.

const contracted = "requires b.w >= 0\nensures r == b.w + b.h\nfunc (b box) sum() (r int) {\n\treturn b.w + b.h\n}\n"

// TestRawCheckedMethodBoundaryBadActualPrecondition: the call-site requires
// is the caller's own concrete counterexample, reported before any callee.
func TestRawCheckedMethodBoundaryBadActualPrecondition(t *testing.T) {
	out, _ := prove(t, "inventory.gobra", rawRecordPrelude+contracted+"func f(n int) int {\n\treturn box{w: n, h: 1}.sum()\n}", front.RawOptions{Overflow: true, Int32: true})
	r := out["f"]
	if r.Status != "counterexample" || r.Callee != "box.sum" || r.Reason != "callee precondition: box.sum" ||
		len(r.Parameters) != 1 || r.Parameters[0].Name != "n" || r.Parameters[0].Value == "0" || len(r.AbstractModel) != 0 || r.CallerObligations != nil {
		t.Fatalf("want own concrete precondition counterexample at the call: %+v", r)
	}
	if r.Position.Line != 13 || r.Position.Column != 9 {
		t.Fatalf("want the call site as the diagnostic origin: %+v", r)
	}
	// The callee alone is as unguarded as before: its body still overflows.
	if c := out["box.sum"]; c.Status != "counterexample" || !strings.HasPrefix(c.Reason, "integer overflow") {
		t.Fatalf("callee body must keep its own diagnostic: %+v", c)
	}
}

// TestRawCheckedMethodBoundaryStandaloneFailedCallee: the caller's own goals
// all prove under the callee's contract, the callee body fails on its own,
// and the caller is blocked on it with structured conditional evidence only.
func TestRawCheckedMethodBoundaryStandaloneFailedCallee(t *testing.T) {
	out, _ := prove(t, "inventory.gobra", rawRecordPrelude+contracted+
		"func f(n int) int {\n\tif n >= 0 && n < 40 {\n\t\treturn box{w: n, h: n}.sum() + 1\n\t}\n\treturn 0\n}", front.RawOptions{Overflow: true, Int32: true})
	callee, r := out["box.sum"], out["f"]
	if callee.Status != "counterexample" || !strings.HasPrefix(callee.Reason, "integer overflow: add") || callee.Position.Line != 10 {
		t.Fatalf("callee must fail on its own body: %+v", callee)
	}
	if r.Status != "unknown" || r.BlockedBy != "box.sum" || len(r.Parameters) != 0 || len(r.AbstractModel) != 0 {
		t.Fatalf("caller must be blocked, never proved and never its own counterexample: %+v", r)
	}
	o := r.CallerObligations
	// Goals: requires at the call, n+n+1 fits under the ensures, default
	// postcondition on the guarded path, default postcondition on the else path.
	if o == nil || o.Kind != "proved-under-callee-contracts" || !o.Modular || o.Discharged != 4 || len(o.Callees) != 1 || o.Callees[0] != "box.sum" {
		t.Fatalf("want four own goals discharged under the box.sum contract: %+v", r)
	}
}

// The evidence is conditional, exactly as its kind says: with a callee that
// proves, the same caller is proved outright.
func TestRawCheckedMethodBoundaryProvedCalleeProvesCaller(t *testing.T) {
	out, _ := prove(t, "inventory.gobra", rawRecordPrelude+"requires b.w >= 0 && b.w < 100 && b.h >= 0 && b.h < 100\nensures r == b.w + b.h\nfunc (b box) sum() (r int) {\n\treturn b.w + b.h\n}\n"+
		"func f(n int) int {\n\tif n >= 0 && n < 40 {\n\t\treturn box{w: n, h: n}.sum() + 1\n\t}\n\treturn 0\n}", front.RawOptions{Overflow: true, Int32: true})
	if out["box.sum"].Status != "proved" || out["f"].Status != "proved" {
		t.Fatalf("want both proved: %+v / %+v", out["box.sum"], out["f"])
	}
}

// An own goal that rests on an abstract call result is not the caller's own
// counterexample and cannot be discharged: no evidence, blocked on the callee.
func TestRawCheckedMethodBoundaryOwnGoalOnCallResult(t *testing.T) {
	out, _ := prove(t, "inventory.gobra", rawRecordPrelude+"ensures r == b.w + b.h\nfunc (b box) sum() (r int) {\n\treturn b.w + b.h\n}\n"+
		"func f(n int) int {\n\treturn box{w: n, h: n}.sum() * 2\n}", front.RawOptions{Overflow: true, Int32: true})
	r := out["f"]
	if r.Status != "unknown" || r.BlockedBy != "box.sum" || r.CallerObligations != nil || len(r.Parameters) != 0 {
		t.Fatalf("a goal on the abstract result must leave the caller blocked without evidence: %+v", r)
	}
}

// The callee's declared ensures is the only thing the caller may assume. An
// ensures that does not hold of the result leaves the caller's own goal
// unproved, and the callee's postcondition failure is retained separately.
func TestRawCheckedMethodBoundaryWeakEnsuresIsNotTrusted(t *testing.T) {
	out, _ := prove(t, "inventory.gobra", rawRecordPrelude+"ensures r == b.w + b.h\nfunc (b box) sum() (r int) {\n\treturn b.w + b.h\n}\n"+
		"func f(n int) int {\n\tif n >= 0 && n < 40 {\n\t\treturn box{w: n, h: n}.sum() + 1\n\t}\n\treturn 0\n}", front.RawOptions{Overflow: true, Int32: true})
	r := out["f"]
	// No requires: the callee is called with fields that overflow its body.
	// The caller's own goals still hold under the ensures, so the evidence is
	// present, but the status is unknown and blocked on the failing body.
	if r.Status != "unknown" || r.BlockedBy != "box.sum" || r.CallerObligations == nil || r.CallerObligations.Discharged == 0 {
		t.Fatalf("want blocked caller with conditional evidence: %+v", r)
	}
	if out["box.sum"].Status != "counterexample" {
		t.Fatalf("callee body must fail: %+v", out["box.sum"])
	}
}

// The evidence is conditional and may be vacuous, and it says so. A callee
// whose declared ensures is false makes every caller path through the call
// inconsistent: the caller's own goals are then discharged vacuously, which
// is still only "unknown" blocked on the callee, and the callee's own
// postcondition failure is the reported diagnostic. Nothing here is an
// unconditional safety claim.
func TestRawCheckedMethodBoundaryInconsistentEnsuresIsCalleeFailure(t *testing.T) {
	out, _ := prove(t, "inventory.gobra", rawRecordPrelude+"ensures r != r\nfunc (b box) sum() (r int) {\n\treturn b.w\n}\nfunc f(b box) int {\n\treturn b.sum()\n}", front.RawOptions{Overflow: true, Int32: true})
	r := out["f"]
	if r.Status != "unknown" || r.BlockedBy != "box.sum" || len(r.Parameters) != 0 {
		t.Fatalf("an inconsistent callee contract must never prove the caller: %+v", r)
	}
	if c := out["box.sum"]; c.Status != "counterexample" || c.Reason != "postcondition" {
		t.Fatalf("the false ensures must fail the callee's postcondition: %+v", c)
	}
}

// A receiver or argument expression is still checked at the call site in
// source order, and its overflow is the caller's own concrete counterexample
// even when the callee body fails too.
func TestRawCheckedMethodBoundaryArgumentOverflowIsOwn(t *testing.T) {
	out, _ := prove(t, "inventory.gobra", rawRecordPrelude+contracted+"func f(n int) int {\n\treturn box{w: 2 * n, h: 1}.sum()\n}", front.RawOptions{Overflow: true, Int32: true})
	r := out["f"]
	if r.Status != "counterexample" || r.Reason != "integer overflow: mul" || len(r.Parameters) != 1 || r.CallerObligations != nil {
		t.Fatalf("argument overflow must be the caller's own counterexample: %+v", r)
	}
}

// Fail closed at the boundary: these must be refused by the front, never
// lowered into a modular call that would trust anything.
func TestRawCheckedMethodBoundaryRefused(t *testing.T) {
	for _, tc := range []struct{ name, code string }{
		{"loop in caller", "func (b box) sum() int {\n\treturn b.w + b.h\n}\nfunc f(b box) int {\n\tx := 0\n\tfor x < 1 {\n\t\tx = x + 1\n\t}\n\treturn b.sum()\n}"},
		{"loop in callee", "func (b box) sum() int {\n\tx := 0\n\tfor x < 1 {\n\t\tx = x + 1\n\t}\n\treturn x\n}\nfunc f(b box) int {\n\treturn b.sum()\n}"},
		{"recursive method", "func (b box) recur() int {\n\treturn b.recur()\n}"},
		{"pointer receiver", "func (b *box) sum() int {\n\treturn b.w\n}\nfunc f(b box) int {\n\treturn b.sum()\n}"},
		{"variadic method", "func (b box) sum(r ...int) int {\n\treturn b.w\n}\nfunc f(b box) int {\n\treturn b.sum()\n}"},
		{"method in requires of own contract", "requires b.w == b.twice()\nfunc (b box) twice() int {\n\treturn 2 * b.w\n}"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := front.LoadGobraSnapshot("inventory.gobra", []byte(rawRecordPrelude+tc.code), front.RawOptions{Overflow: true, Int32: true})
			if err == nil {
				t.Fatalf("want refusal, lowered")
			}
			if strings.Contains(err.Error(), "unexpected") || strings.Contains(err.Error(), "panic") {
				t.Fatalf("not a clean refusal: %v", err)
			}
			t.Log(err)
		})
	}
}

// Ordinary Go modular calls (no records) are unchanged by this boundary.
func TestRawCheckedMethodBoundaryOrdinaryGoUnchanged(t *testing.T) {
	files := map[string][]byte{"a.go": []byte("package p\n// @ ensures r == n\nfunc Root(n uint8) (r uint8) { return Leaf(n) }\n// @ ensures r == n\nfunc Leaf(n uint8) (r uint8) { return n }\n")}
	p, err := front.LoadFilesForArch(files, "amd64")
	if err != nil {
		t.Fatal(err)
	}
	for _, fn := range p.Functions {
		if fn.HasModularMethods {
			t.Fatalf("ordinary Go function must not be marked modular-method: %s", fn.Name)
		}
	}
	if out := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Root"); out.Status != "proved" || out.CallerObligations != nil {
		t.Fatalf("ordinary Go chain: %+v", out)
	}
}
