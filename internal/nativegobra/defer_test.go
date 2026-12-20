package nativegobra_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

const scalarDeferredCallees = `requires x
ensures true
func First(x bool) {}
requires x
ensures true
func Second(x bool) {}
`

func TestRawDeferCaptureLIFOAndPostcondition(t *testing.T) {
	for _, tc := range []struct{ name, body, status, reason, callee string }{
		{"capture before reassignment", "ensures r\nfunc Check() (r bool) { x := true; defer First(x); x = false; return !x }", "proved", "verification condition", ""},
		{"registration false cannot be fixed before return", "func Check() { x := false; defer First(x); x = true; assert x; }", "counterexample", "callee precondition: First", "First"},
		{"fallthrough executes last registration first", "func Check() { defer First(false); defer Second(false) }", "counterexample", "callee precondition: Second", "Second"},
		{"successful last registration does not hide earlier failure", "func Check() { defer First(false); defer Second(true); return }", "counterexample", "callee precondition: First", "First"},
		{"conditional branch does not leak registration", "ensures r\nfunc Check(x bool) (r bool) { defer Second(true); if x {\n defer First(x)\n } else {\n defer First(!x)\n }; return true }", "proved", "verification condition", ""},
		{"conditional early normal exit", "ensures r\nfunc Check(x bool) (r bool) { if x { defer First(x); return true }; defer Second(!x); return true }", "proved", "verification condition", ""},
		{"conditional negative uses captured branch", "func Check(x bool) { if x {\n defer First(!x)\n }; assert true; }", "counterexample", "callee precondition: First", "First"},
		{"callee cannot mutate named result", "ensures r\nfunc Check() (r bool) { defer First(true); return false }", "counterexample", "postcondition", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := front.LoadGobraFile("ordinary.gobra", []byte("package ordinary\n"+scalarDeferredCallees+strings.ReplaceAll(tc.body, "; defer ", ";\n defer ")+"\n"))
			if err != nil {
				t.Fatal(err)
			}
			r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Check")
			if r.Status != tc.status || r.Callee != tc.callee || !strings.Contains(r.Reason, tc.reason) {
				t.Fatalf("expected %s (%s): %+v", tc.status, tc.reason, r)
			}
		})
	}
}

func TestDeferArgumentAndReturnExpressionOrdering(t *testing.T) {
	const callee = "requires v > 0\nensures true\nfunc Positive(v int8) {}\n"
	for _, tc := range []struct{ name, decl string }{
		{"arguments at registration before body assertion", "requires z == 0\nfunc Check(z int8) { defer Positive(int8(1)/z); assert false; }"},
		{"return expression before deferred requires", "requires z == 0\nfunc Check(z int8) int8 { defer Positive(z); return int8(1)/z }"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := front.LoadGobraSnapshot("order.gobra", []byte("package order\n"+callee+tc.decl+"\n"), front.RawOptions{Overflow: true})
			if err != nil {
				t.Fatal(err)
			}
			r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Check")
			if r.Status != "counterexample" || r.Reason != "division by zero" || r.Callee != "" || len(r.Parameters) != 1 || r.Parameters[0].Value != "0" {
				t.Fatalf("incorrect order or witness: %+v", r)
			}
		})
	}
}

func TestDeferUnsupportedInteractionsAndUnprovedCallee(t *testing.T) {
	for _, tc := range []struct{ src, errText string }{
		{"// @ ensures true\nfunc Check() { defer func(){}() }", "direct calls"},
		{"// @ ensures true\nfunc Check() { defer recover() }", "ordinary local scalar definition"},
		{"// @ ensures true\nfunc Check() { defer Check() }", "recursive scalar call dependency"},
		{"// @ ensures true\nfunc Check() { for false { defer Check() } }", "loop-free"},
	} {
		p, err := front.LoadFiles(map[string][]byte{"reject.go": []byte("package p\n" + tc.src + "\n")})
		if p != nil || err == nil || !strings.Contains(err.Error(), tc.errText) {
			t.Errorf("want %q: %+v %v", tc.errText, p, err)
		}
	}
	p, err := front.LoadGobraFile("broken.gobra", []byte("package p\nensures false\nfunc Bad() {}\nensures true\nfunc Check() { defer Bad() }\n"))
	if err != nil {
		t.Fatal(err)
	}
	if r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Check"); r.Status != "unknown" || r.BlockedBy != "Bad" {
		t.Fatalf("deferred callee was not independently checked: %+v", r)
	}
	for _, tc := range []struct {
		options front.RawOptions
		code    string
	}{
		{front.RawOptions{}, "pure func Flag() bool { return true }\nensures true\nfunc Check() { defer Flag() }"},
		{front.RawOptions{Overflow: true}, "ensures true\npure func Flag(x int8) int8 { return x }\nensures true\nfunc Check() { defer Flag(1) }"},
	} {
		if p, err := front.LoadGobraSnapshot("reject.gobra", []byte("package p\n"+tc.code+"\n"), tc.options); p != nil || err == nil || !strings.Contains(err.Error(), "not a raw pure expression") {
			t.Fatalf("raw pure defer must remain unsupported: %+v %v", p, err)
		}
	}
}

func TestNativeGoDeferRetainsPostconditionAndRawRefusesSameLine(t *testing.T) {
	const src = `package inventory
// @ requires x
// @ ensures true
func Note(x bool) {}
// @ ensures r
func Set(x bool) (r bool) {
  defer Note(true); defer Note(!x)
  return !x
}
`
	p, err := front.LoadFiles(map[string][]byte{"inventory.go": []byte(src)})
	if err != nil {
		t.Fatal(err)
	}
	r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Set")
	if r.Status != "counterexample" || r.Callee != "Note" || len(r.Parameters) != 1 || r.Parameters[0].Value != "true" {
		t.Fatalf("want actual Go call precondition witness: %+v", r)
	}
	raw := "package inventory\n" + scalarDeferredCallees + "func Check() { defer First(true); defer Second(true) }\n"
	if p, err := front.LoadGobraFile("same-line.gobra", []byte(raw)); p != nil || err == nil || !strings.Contains(err.Error(), "distinct source lines") {
		t.Fatalf("raw same-line registrations must fail closed: %+v %v", p, err)
	}
}
