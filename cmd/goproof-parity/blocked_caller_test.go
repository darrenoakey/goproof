package main

import (
	"context"
	"testing"
)

// A row may match although a caller is blocked by a refuted callee, but only
// if the caller has no fault of its own. The pinned diagnostic below is always
// the callee's, so any caller fault must stop the match.
func TestBlockedCallerCannotHideItsOwnFault(t *testing.T) {
	const (
		cell = "package pkg\n\ntype cell struct{\n\tval int;\n}\n\n" // 6 lines
		body = "func test(x *cell) {\n    x.val = 0\n}\n"
		same = "requires acc(&x.val, _)\nensures acc(&x.val, _)\n" + body // refuted at line 10
		lies = "requires acc(&x.val, _)\nensures false\n" + body
		nine = "requires acc(&x.val, _)\nensures acc(&x.val, _) && x.val == 9\n" + body

		box  = "package pkg\n\ntype box struct {\n\tw int\n\th int\n}\n\n" // 7 lines
		sum  = "func (b box) sum() (r int) {\n\treturn b.w + b.h\n}\n"
		plus = "requires b.w >= 0\nensures r == b.w + b.h\n" + sum // refuted at line 11
		zero = "requires b.w >= 0\nensures false\n" + sum
	)
	write := diagnostic{Kind: "assignment_error:permission_error", Line: 10}
	overflow := diagnostic{Kind: "integer_overflow_error", Line: 11}
	for _, tc := range []struct {
		name, src string
		flags     []string
		callee    diagnostic
		matches   bool
	}{
		{"no fault", cell + same + "func main() {\n    x := &cell{4};\n    test(x)\n    assert x.val == 4\n}\n", nil, write, true},
		{"fault before the call", cell + same + "func main() {\n    x := &cell{4};\n    assert x.val == 5\n    test(x)\n}\n", nil, write, false},
		{"fault after the call", cell + same + "func main() {\n    x := &cell{4};\n    test(x)\n    assert x.val == 5\n}\n", nil, write, false},
		{"own write after giving permission away", cell + same + "func main() {\n    x := &cell{4};\n    test(x)\n    x.val = 5\n}\n", nil, write, false},
		{"fault behind ensures false", cell + lies + "func main() {\n    x := &cell{4};\n    test(x)\n    assert x.val == 5\n}\n", nil, write, false},
		{"fault behind a contradictory ensures", cell + nine + "func main() {\n    x := &cell{4};\n    test(x)\n    assert x.val == 5\n}\n", nil, write, false},
		{"fault on one branch behind ensures false", cell + lies + "func main(n int) {\n    x := &cell{4};\n    if n > 0 {\n        test(x)\n        assert x.val == 5\n    }\n}\n", nil, write, false},
		{"fault behind a blocked callee", cell + same + "requires acc(&x.val, _)\nensures false\nfunc mid(x *cell) {\n    test(x)\n}\nfunc main() {\n    x := &cell{4};\n    mid(x)\n    assert x.val == 5\n}\n", nil, write, false},

		{"method: no fault", box + plus + "func f(n int) int {\n\tif n >= 0 {\n\t\treturn box{w: n, h: n}.sum()\n\t}\n\treturn 0\n}\n", []string{"--overflow"}, overflow, true},
		{"method: own overflow", box + plus + "func f(n int) int {\n\tif n >= 0 {\n\t\treturn box{w: n, h: 1}.sum() + n\n\t}\n\treturn 0\n}\n", []string{"--overflow"}, overflow, false},
		{"method: overflow behind ensures false", box + zero + "func f(n int) int {\n\tif n >= 0 {\n\t\treturn box{w: n, h: 1}.sum() + n\n\t}\n\treturn 0\n}\n", []string{"--overflow"}, overflow, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got := replayCase(context.Background(), fixture{ID: "x", Path: "reference/x.gobra", source: []byte(tc.src),
				Reference: &reference{Verdict: "verification-failure", Flags: tc.flags, Diagnostics: []diagnostic{tc.callee}}})
			if (got.Status == matched) != tc.matches || got.Status == unsupported {
				t.Fatalf("want match=%v, got %s: %s\n%+v", tc.matches, got.Status, got.Detail, got.Observed)
			}
		})
	}
}
