package nativegobra_test

import (
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

const (
	sliceIn    = "requires forall k int :: 0 <= k && k < len(s) ==> acc(&s[k])\n"
	sliceOut   = "ensures forall k int :: 0 <= k && k < len(s) ==> acc(&s[k])\n"
	sliceOwned = "invariant forall k int :: 0 <= k && k < len(s) ==> acc(&s[k])\n"
)

func TestSliceFunctions(t *testing.T) {
	const (
		loops   = "abstract-counterexample"
		access  = "slice access needs permission"
		post    = "slice postcondition"
		pre     = "slice call precondition"
		preAcc  = pre + ": permission"
		noAcc   = "slice assertion: permission"
		zero    = sliceIn + sliceOut + "ensures forall k int :: 0 <= k && k < len(s) ==> s[k] == 0\nfunc zero(s []int) {\n" + "invariant 0 <= i && i <= len(s)\n" + sliceOwned + "invariant forall k int :: 0 <= k && k < i ==> s[k] == 0\nfor i := 0; i < len(s); i++ { s[i] = 0 } }\n"
		touch   = sliceIn + sliceOut + "func touch(s []int) { }\n"
		perCell = "forall k int :: 0 <= k && k < len(s) ==> "
	)
	for _, tc := range []struct{ name, src, status, reason string }{
		{"a write is seen", sliceIn + "requires len(s) > 2\nfunc g(s []int, i int) { s[1] = 5\nassert s[1] == 5 }", "proved", ""},
		{"a write at a variable index", sliceIn + "requires 0 <= i && i < len(s)\nfunc g(s []int, i int) { s[i] = 5\nassert s[i] == 5 }", "proved", ""},
		{"a write leaves other indices alone", sliceIn + sliceOut + "requires 0 <= i && i < len(s)\nensures forall k int :: 0 <= k && k < i ==> s[k] == old(s[k])\nensures forall k int :: i < k && k < len(s) ==> s[k] == old(s[k])\nfunc g(s []int, i int) { s[i] = 5 }", "proved", ""},
		{"but not the written one", sliceIn + sliceOut + "requires 0 <= i && i < len(s)\nensures forall k int :: 0 <= k && k <= i ==> s[k] == old(s[k])\nfunc g(s []int, i int) { s[i] = 5 }", refuted, post},
		{"an unrelated index may be the written one", sliceIn + "requires 0 <= i && i < len(s) && 0 <= j && j < len(s)\nrequires s[j] == 1\nfunc g(s []int, i int, j int) { s[i] = 5\nassert s[j] == 1 }", refuted, "assertion"},
		{"unless it is known to differ", sliceIn + "requires 0 <= i && i < len(s) && 0 <= j && j < len(s) && i != j\nrequires s[j] == 1\nfunc g(s []int, i int, j int) { s[i] = 5\nassert s[j] == 1 }", "proved", ""},
		{"below the slice", sliceIn + "requires i < len(s)\nfunc g(s []int, i int) { s[i] = 5 }", refuted, access},
		{"above the slice", sliceIn + "requires 0 <= i && i <= len(s)\nfunc g(s []int, i int) { s[i] = 5 }", refuted, access},
		{"without permission", "requires len(s) > 0\nfunc g(s []int) { s[0] = 5 }", refuted, access},
		{"an empty slice has no element", sliceIn + "func g(s []int) { m := s[0] }", refuted, access},
		{"contradictory requires", sliceIn + "requires len(s) < 0\nensures false\nfunc g(s []int) { }", undecided, ""},
		{"only true for longer slices", sliceIn + "requires len(s) > 5\nfunc g(s []int) { assert s[4] == 1 }", undecided, ""},
		{"ensures reads the argument, not its copy", sliceIn + sliceOut + "requires len(s) > 0\nensures s[0] == n\nfunc g(s []int, n int) { n = 0\ns[0] = 0 }", refuted, post},
		{"an ensures needs permission to read", sliceIn + "requires len(s) > 0\nensures s[0] == 1\nfunc g(s []int) { s[0] = 1 }", refuted, "slice contract is not well-formed: permission"},

		{"a loop establishes a fact for every index", zero, "", ""},
		{"a caller uses it", zero + "func g() { a@ := [3]int{1, 2, 3}\nzero(a[1:])\nassert a == [3]int{1, 0, 0} }", "proved", ""},
		{"a shorter loop does not", sliceIn + sliceOut + "requires len(s) == 3\nensures " + perCell + "s[k] == 0\nfunc g(s []int) {\ninvariant 0 <= i && i <= 2\n" + sliceOwned + "invariant forall k int :: 0 <= k && k < i ==> s[k] == 0\nfor i := 0; i < 2; i++ { s[i] = 0 } }", loops, post},
		{"an invariant lost by the body", sliceIn + "func g(s []int) { n := 0\ninvariant n == 0\nfor i := 0; i < 3; i++ { n += 1 } }", loops, "slice invariant is not preserved"},
		{"an invariant false at the start", sliceIn + "func g(s []int) {\ninvariant i > 0\nfor i := 0; i < 3; i++ { } }", refuted, "slice invariant is not established"},
		{"invariant false hides nothing", sliceIn + "func g(s []int) {\ninvariant false\nfor i := 0; i < 3; i++ { s[9] = 1 }\nassert false }", refuted, "slice invariant is not established"},
		{"a loop forgets what it changes", "func g(n int) { m := 0\nfor i := 0; i < n; i++ { m = i }\nassert m == 0 }\nfunc h(s []int) { }", loops, "assertion"},
		{"and keeps what it does not", "func g(n int) { m := 4\nfor i := 0; i < n; i++ { }\nassert m == 4 }\nfunc h(s []int) { }", "proved", ""},
		{"permission the invariants omit is not available inside", sliceIn + "requires len(s) == 3\nfunc g(s []int) {\ninvariant 0 <= i\nfor i := 0; i < len(s); i++ { s[i] = 0 } }", loops, access},
		{"but comes back with its values", sliceIn + "requires len(s) == 3 && s[0] == 7\nfunc g(s []int) {\ninvariant 0 <= i\nfor i := 0; i < 2; i++ { }\nassert s[0] == 7 }", "proved", ""},

		{"a call forgets", touch + "func g() { a@ := [2]int{1, 2}\ntouch(a[:1])\nassert a[1] == 2\nassert a[0] == 1 }", refuted, "assertion"},
		{"two calls in turn", touch + "func g() { a@ := [2]int{1, 2}\ntouch(a[:])\ntouch(a[:])\nassert acc(&a[0]) && acc(&a[1]) }", "proved", ""},
		{"an element twice", "func g() { a@ := [2]int{1, 2}\nassert acc(&a[0]) && acc(&a[1:][0]) && acc(&a[0:][1]) }", refuted, noAcc},
		{"permission kept by the callee", sliceIn + "func take(s []int) { }\nfunc g() { a@ := [2]int{1, 2}\ntake(a[1:])\nassert a[0] == 1\ntake(a[:]) }", refuted, preAcc},
		{"an empty slice needs none", sliceIn + "func take(s []int) { }\nfunc g() { a@ := [2]int{1, 2}\ntake(a[:])\ntake(a[1:1]) }", "proved", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := "package p\n" + tc.src + "\n"
			p, err := front.LoadGobraFile("array.gobra", []byte(src))
			if tc.status == "unsupported" {
				if err == nil {
					t.Fatalf("admitted: %+v", p)
				}
				return
			}
			name := "g"
			if tc.status == "" {
				name, tc.status = "zero", "proved"
			}
			got := proveArraySource(t, src)[name]
			if got.Status != tc.status || tc.reason != "" && got.Reason != tc.reason {
				t.Fatalf("want %s %q, got %+v", tc.status, tc.reason, got)
			}
		})
	}
}

// What a refuted callee promises may be used only if it could be kept. Each
// caller is blocked; the evidence says whether its own part can be trusted.
func TestSliceCallerPromisesMustBePossible(t *testing.T) {
	const (
		each  = "ensures forall k int :: 0 <= k && k < len(s) ==> "
		owned = sliceIn + sliceOut
	)
	for _, tc := range []struct {
		name, contract, use string
		possible            bool
	}{
		{"false but possible", owned + each + "s[k] == old(s[k]) + n + 1", "assert a[0] == 1 && a[1] == 5", true},
		{"one cell fixed twice alike", owned + each + "s[k] == n\nensures len(s) > 0\nensures s[0] == n", "assert a[1] == 2", true},
		{"ensures false", owned + "ensures false", "assert a[0] == 9", false},
		{"false about the arguments", owned + "ensures n == 3", "assert a[0] == 9", false},
		{"two values for one cell", owned + each + "s[k] == 1\n" + each + "s[k] == 2", "assert a[0] == 9", false},
		{"a value unlike itself", owned + each + "s[k] == s[k] + 1", "assert a[0] == 9", false},
		{"cells fixed by each other", owned + "requires len(s) == 2\nensures s[0] == s[1] + 1\nensures s[1] == s[0]", "assert a[0] == 9", false},
		{"twice a cell is odd", owned + each + "s[k] + s[k] == 1", "assert a[0] == 9", false},
		{"a contradiction through an index", owned + "requires len(s) == 2\nensures s[1] == 0\nensures s[0] == s[s[1]] + 1", "assert a[0] == 9", false},
		{"the same, stated in the other order", owned + "requires len(s) == 2\nensures s[0] == s[s[1]] + 1\nensures s[1] == 0", "assert a[0] == 9", false},
		{"a bound is possible but not shown", owned + each + "s[k] > 0", "assert a[1] > 0", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			cut := "a[1:]"
			if strings.Contains(tc.contract, "len(s) == 2") {
				cut = "a[1:3]"
			}
			src := "package p\n" + tc.contract + "\nfunc f(s []int, n int) { m := 0\nassert m == 1 }\nfunc g() { a@ := [3]int{1, 2, 3}\nf(" + cut + ", 2)\n" + tc.use + " }\n"
			out := proveArraySource(t, src)
			if out["f"].Status != refuted {
				t.Fatalf("callee: %+v", out["f"])
			}
			g := out["g"]
			if g.Status != undecided || g.BlockedBy != "f" || g.CallerObligations == nil {
				t.Fatalf("caller: %+v", g)
			}
			if g.CallerObligations.Possible != tc.possible || g.CallerObligations.Unaided {
				t.Fatalf("want possible=%v: %+v", tc.possible, g.CallerObligations)
			}
		})
	}
}

func TestSliceRefusals(t *testing.T) {
	for _, src := range []string{
		sliceIn + sliceIn + "func g(s []int) { }",
		sliceOut + "func g(s []int) { }",
		"requires acc(s)\nfunc g(s []int) { }",
		"requires forall k int :: 0 <= k && k <= len(s) ==> acc(&s[k])\nfunc g(s []int) { }",
		"requires forall k int :: 1 <= k && k < len(s) ==> acc(&s[k])\nfunc g(s []int) { }",
		"requires forall k int :: 0 <= k && k < len(s) ==> acc(&s[0])\nfunc g(s []int) { }",
		"requires forall k int :: 0 <= k && k < len(s) ==> acc(&s[k], 1/2)\nfunc g(s []int) { }",
		sliceIn + "requires forall k int :: 0 <= k && k < len(s) ==> 0 == 1\nfunc g(s []int) { }",
		sliceIn + "requires forall k int :: k == 9 ==> k == 8\nfunc g(s []int) { }",
		sliceIn + "requires forall k int :: s[k] == 0 ==> s[k] == 1\nfunc g(s []int) { }",
		sliceIn + "requires s[0] * s[1] == 0\nfunc g(s []int) { }",
		sliceIn + "requires old(s[0]) == 0\nfunc g(s []int) { }",
		"func g(s []int, t []int) { }",
		"func g(s []int) { t := s }",
		"func g(s []int) { s = s[1:] }",
		"func g(s []int) { g(s) }",
		"func g(s []int) { if len(s) > 0 { s[0] = 1 } }",
		"func g(s []int) { return\ns[0] = 1 }",
		"func g(s []int) int { return 0 }",
		"func g(s []int) { for { } }",
		"func g(s []int) { for i := 0; i < 2; i++ { for j := 0; j < 2; j++ { } } }",
		"func g(s []int) { for i := 0; i < 2; i++ { break } }",
		"func g(s []int) { for i := range s { } }",
		"func g(s []int) { for i := 0; s[i] < 2; i++ { } }",
		"func g(s []int) { invariant true\ns[0] = 1 }",
		"func g(s []int) { a := [2]int{1, 2}\nassert a[0] == 1 }",
		"func g(s []int) { a@ := [2]int{1, 2}\nb@ := a\nassert b[0] == 1 }",
		"func g(s []int) { a@ := [2]int{1, 2}\ng(a[1:3]) }",
		"func g(s []int) { n@ := 1 }",
		"func g(s@ []int) { }",
		"func g(s []int) { assert acc(&s[0], 1/2) }",
		"func g(s []int) { assert !acc(&s[0]) }",
		"func g(s []int) { inhale acc(&s[0]) }",
		"func g(s []int) { assume false }",
		"func g(s []int) { m := 1\n{ m := 2 } }",
		"func g(s []int) { h := func() { s[0] = 1 }\nh() }",
		"func g(s []int) { go h(s) }\nfunc h(s []int) { }",
		"func g(s []int) { defer h(s) }\nfunc h(s []int) { }",
		"type t []int\nfunc g(s []int) { }",
		"func g(s []string) { }",
	} {
		if p, err := front.LoadGobraFile("p.gobra", []byte("package p\n"+src+"\n")); err == nil {
			t.Errorf("admitted: %s: %+v", src, p)
		}
	}
	src := []byte("package p\nfunc g(s []int) { }\n")
	if p, err := front.LoadGobraSnapshot("p.gobra", src, front.RawOptions{Overflow: true}); err == nil {
		t.Errorf("checked arithmetic with slices must be refused, got %+v", p)
	}
}

// Each claim holds for every slice the search for counterexamples looks at and
// fails for a longer one. Finding none is not a proof.
func TestSliceBoundedSearchIsNotProof(t *testing.T) {
	for _, tc := range []struct{ name, src string }{
		{"a length", sliceIn + "func g(s []int) { assert len(s) < 5 }"},
		{"a postcondition", sliceIn + "ensures len(s) != 4\nfunc g(s []int) { }"},
		{"an access", sliceIn + "requires len(s) != 4\nfunc g(s []int) { a@ := [5]int{1, 2, 3, 4, 5}\nassert len(s) < 4 || a[0] == 2 }"},
		{"after a loop", sliceIn + "func g(s []int) {\ninvariant 0 <= i && i <= len(s)\nfor i := 0; i < len(s); i++ { }\nassert len(s) <= 3 }"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got := proveArraySource(t, "package p\n"+tc.src+"\n")["g"]
			if got.Status != undecided || !strings.Contains(got.Reason, "not proved, and no counterexample with fewer than 4 elements") {
				t.Fatalf("want unknown after a bounded search, got %+v", got)
			}
		})
	}
}
