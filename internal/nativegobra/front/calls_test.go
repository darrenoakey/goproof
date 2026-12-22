package front

import (
	"strings"
	"testing"
)

func TestUnsupportedModularCalls(t *testing.T) {
	const helper = `// @ ensures r == x
func F(x bool) (r bool) { return x }
`
	for _, tc := range []struct{ name, source, want string }{
		{"self recursion", "// @ ensures r\nfunc G() (r bool) { return G() }", "recursive scalar call dependency G -> G"},
		{"mutual recursion", "// @ ensures r\nfunc F() (r bool) { return G() }\n// @ ensures r\nfunc G() (r bool) { if false { return F() }; return true }", "recursive scalar call dependency G -> F"},
		{"indirect call", "// @ ensures r\nfunc G() (r bool) { return func() bool { return true }() }", "ordinary calls must be direct"},
		{"nested expression", helper + "// @ ensures r\nfunc G() (r bool) { return !F(false) }", "ordinary calls require a single assignment or return"},
		{"nested argument", helper + "// @ ensures r\nfunc G() (r bool) { return F(F(true)) }", "ordinary calls require a single assignment or return"},
		{"parallel assignment", helper + "// @ ensures r\nfunc G() (r bool) { var x bool; x, r = F(true), false; return x }", "ordinary calls require a single assignment or return"},
		{"variable initializer", helper + "// @ ensures r\nfunc G() (r bool) { var x = F(true); return x }", "ordinary calls require a single assignment or return"},
		{"discarded result", helper + "// @ ensures r\nfunc G() (r bool) { F(true); return true }", "unsupported statement"},
		{"cross-package", "import \"time\"\n// @ ensures r == 0\nfunc G() (r time.Duration) { return time.Since(time.Time{}) }", "ordinary calls must be direct"},
		{"mutable package state", "// @ ensures r\nfunc G() (r bool) { return F() }\nvar state bool\n// @ ensures r\nfunc F() (r bool) { state = true; return state }", "unsupported package declaration var"},
		{"missing contract", "// @ ensures r\nfunc G() (r bool) { return F() }\nfunc F() (r bool) { return true }", "lacks a postcondition"},
		{"multiple results", "// @ ensures r\nfunc G() (r bool) { a, b := F(); return a && b }\n// @ ensures a && b\nfunc F() (a, b bool) { return true, true }", "tuple-producing assignment"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := LoadFiles(map[string][]byte{"calls.go": []byte("package p\n" + tc.source + "\n")})
			if p != nil || err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want unsupported %q, got %v (%+v)", tc.want, err, p)
			}
		})
	}
}

func TestUnsupportedRawCallableSyntax(t *testing.T) {
	cases := map[string]string{
		"bool conversion":          "ensures r\nfunc F(x bool) (r bool) { return bool(x) }",
		"callee without ensures":   "ensures r\nfunc F() (r bool) { return G() }\nfunc G() (r bool) { assert true; return true }",
		"effectful pure modifier":  "ensures r\npure func F() (r bool) { r = true; return r }",
		"discarded result":         "ensures r\nfunc F() (r bool) { G(); return r }\nensures r\nfunc G() (r bool) { return true }",
		"non-scalar type":          "ensures r\nfunc F(x string) (r bool) { return true }",
		"ordinary call in ensures": "ensures G()\nfunc F() (r bool) { return true }\nensures r\nfunc G() (r bool) { return true }",
	}
	for name, src := range cases {
		t.Run(name, func(t *testing.T) {
			if p, err := LoadGobraFile("raw.gobra", []byte("package p\n"+src+"\n")); p != nil || err == nil {
				t.Fatalf("unsupported %s accepted: %v (%+v)", name, err, p)
			}
		})
	}
}

func TestModularCallsDoNotComposeWithLoopInduction(t *testing.T) {
	const leaf = "// @ ensures r\nfunc Leaf() (r bool) { return true }\n"
	const loop = "\n// @ invariant true\nfor false {}\n"
	const caller = "// @ ensures r\nfunc Root() (r bool) { return Leaf() }\n"
	for name, program := range map[string]string{
		"caller has loop": leaf + "// @ ensures r\nfunc Root() (r bool) {" + loop + "return Leaf() }\n",
		"callee has loop": caller + "// @ ensures r\nfunc Leaf() (r bool) {" + loop + "return true }\n",
	} {
		t.Run(name, func(t *testing.T) {
			p, err := LoadFiles(map[string][]byte{"calls.go": []byte("package p\n" + program)})
			if p != nil || err == nil || !strings.Contains(err.Error(), "modular calls require loop-free caller and callee") {
				t.Fatalf("expected fail-closed hybrid call/loop, got %v (%+v)", err, p)
			}
		})
	}
}
