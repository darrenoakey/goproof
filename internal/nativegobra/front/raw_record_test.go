package front_test

import (
	"context"
	"os"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

const rawRecordPrelude = "package inventory\n\ntype box struct {\n\tw, h int\n}\n\n"

// prove lowers one snapshot and returns every function verdict in order.
func prove(t *testing.T, name, code string, opts front.RawOptions) (map[string]nativegobra.Outcome, []string) {
	t.Helper()
	p, err := front.LoadGobraSnapshot(name, []byte(code), opts)
	if err != nil {
		t.Fatalf("lower: %v", err)
	}
	pr := nativegobra.NewProver(p.Functions)
	out := make(map[string]nativegobra.Outcome, len(p.Functions))
	var order []string
	for _, fn := range p.Functions {
		order = append(order, fn.Name)
		out[fn.Name] = pr.Prove(context.Background(), fn.Name)
	}
	return out, order
}

// The pinned reference file is replayed unchanged. Receipts below are the
// exact native verdicts; the two remaining mismatches against the pinned
// Gobra diagnostics are recorded, not adjusted for.
func TestRawCheckedRecordPinnedOverflowInt32(t *testing.T) {
	src, err := os.ReadFile("../../../docs/parity-fixtures/reference/overflow_int32.gobra")
	if err != nil {
		t.Fatal(err)
	}
	p, err := front.LoadGobraSnapshot("reference/overflow_int32.gobra", src, front.RawOptions{Overflow: true, Int32: true})
	if err != nil {
		t.Fatalf("lower pinned file: %v", err)
	}
	pr := nativegobra.NewProver(p.Functions)
	for _, fn := range p.Functions {
		r := pr.Prove(context.Background(), fn.Name)
		t.Logf("%-22s %-14s %s %d:%d %s", fn.Name, r.Status, r.Position.Filename, r.Position.Line, r.Position.Column, r.Reason)
		switch fn.Name {
		case "increment8", "overflowPureFunc1", "inc":
			if r.Status != "proved" {
				t.Errorf("%s: want proved, got %+v", fn.Name, r)
			}
		case "incrementU8", "overflowInt32", "overflowPureFunc2", "multipleReturns", "rect.area", "rect.perim",
			"strangeAbs", "funcCallMayOverflow":
			if r.Status != "counterexample" || !strings.HasPrefix(r.Reason, "integer overflow") {
				t.Errorf("%s: want concrete overflow counterexample, got %+v", fn.Name, r)
			}
		case "rect.smallerArea", "whileCheck":
			// Honest nonmatch receipts. smallerArea has no obligation of its
			// own that fails; every failing goal is inside the inlined
			// rect.area body, so it is blocked, never proved and never a
			// counterexample of its own. whileCheck's failing obligation is
			// its loop guard under an unconstrained head: a non-proof.
			if r.Status != "unknown" {
				t.Errorf("%s: want unknown (blocked/abstract), got %+v", fn.Name, r)
			}
			if fn.Name == "rect.smallerArea" && (r.BlockedBy != "rect.area" || r.AbstractModelKind != "inlined-operation" || len(r.AbstractModel) != 4 || len(r.Parameters) != 0) {
				t.Errorf("want independent field witness with blocked status: %+v", r)
			}
		case "methodCallMayOverflow":
			// A concrete counterexample of the caller's own argument
			// obligation. The source diagnostic is anchored to the
			// literal, not its overflowing field subexpression.
			if r.Status != "counterexample" || r.Position.Line != 103 || r.Position.Column != 20 {
				t.Errorf("methodCallMayOverflow: want own counterexample at 103:20, got %+v", r)
			}
		}
	}
	// Exact pinned sites reached by a concrete counterexample.
	sites := map[string]string{}
	for _, fn := range p.Functions {
		r := pr.Prove(context.Background(), fn.Name)
		if r.Status == "counterexample" {
			sites[fn.Name] = r.Position.Filename[:len("reference")] + ":" + itoa(r.Position.Line) + ":" + itoa(r.Position.Column)
		}
	}
	for _, site := range []string{"22:8", "31:9", "43:9", "49:9", "62:9", "67:9", "77:5", "96:13", "103:20"} {
		found := false
		for _, s := range sites {
			found = found || strings.HasSuffix(s, ":"+site)
		}
		if !found {
			t.Errorf("pinned diagnostic site %s not observed as a concrete counterexample", site)
		}
	}
}

func itoa(n int) string {
	if n == 0 {
		return "0"
	}
	var b []byte
	for n > 0 {
		b = append([]byte{byte('0' + n%10)}, b...)
		n /= 10
	}
	return string(b)
}

// Ordinary mutations of the checked record shapes in overflow_int32.gobra:
// guarded arithmetic on fields proves, unguarded arithmetic fails with the
// actual receiver-field witness, and a method is never trusted.
func TestRawCheckedRecordGuarded(t *testing.T) {
	for _, tc := range []struct{ name, code, fn, verdict, detail string }{
		{"guarded method", rawRecordPrelude + "func (b box) sum() int {\n\tif b.w >= 0 && b.w < 100 && b.h >= 0 && b.h < 100 {\n\t\treturn b.w + b.h\n\t}\n\treturn 0\n}", "box.sum", "proved", ""},
		// Only the inlined callee body fails here. The caller is blocked on
		// that dependency: never proved, and never a counterexample of its
		// own. The callee holds the concrete diagnostic.
		{"inlined-only failure blocks caller", rawRecordPrelude + "func (b box) sum() int {\n\treturn b.w + b.h\n}\nfunc f(n int) int {\n\treturn box{w: n, h: n}.sum()\n}", "f", "unknown", "dependency box.sum not proved"},
		// A one-sided guard does not bound the operands: the negative
		// receiver-field model is a genuine counterexample, not a proof.
		{"one-sided guard is not a bound", rawRecordPrelude + "func (b box) sum() int {\n\tif b.w < 100 && b.h < 100 {\n\t\treturn b.w + b.h\n\t}\n\treturn 0\n}", "box.sum", "counterexample", "integer overflow: add"},
		{"unguarded method", rawRecordPrelude + "func (b box) sum() int {\n\treturn b.w + b.h\n}", "box.sum", "counterexample", "integer overflow: add"},
		{"guarded field product", rawRecordPrelude + "func area(b box) int {\n\tif b.w >= 0 && b.w <= 100 && b.h >= 0 && b.h <= 100 {\n\t\treturn b.w * b.h\n\t}\n\treturn 0\n}", "area", "proved", ""},
		{"unguarded field product", rawRecordPrelude + "func area(b box) int {\n\treturn b.w * b.h\n}", "area", "counterexample", "integer overflow: mul"},
		// The receiver literal's element obligations are recorded before the
		// inlined body's, in source order.
		{"literal receiver element overflows first", rawRecordPrelude + "func (b box) sum() int {\n\treturn b.w + b.h\n}\nfunc build(n int) int {\n\treturn box{w: 2 * n, h: n}.sum()\n}", "build", "counterexample", "integer overflow: mul"},
		// The caller's own argument obligation is its concrete counterexample
		// even though the inlined callee body also fails.
		{"caller own obligation before inlined callee", rawRecordPrelude + "func (b box) sum() int {\n\treturn b.w + b.h\n}\nfunc build(n int) int {\n\treturn box{w: 2 * n, h: 0}.sum()\n}", "build", "counterexample", "integer overflow: mul"},
		{"loop body obligation is abstract", "package inventory\nfunc f(x int) {\n\tx = 0\n\tfor x + 1 > 0 {\n\t\tx += 1\n\t}\n}", "f", "unknown", "not proved from the loop invariants"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if tc.verdict == "" {
				if _, err := front.LoadGobraSnapshot("inventory.gobra", []byte(tc.code), front.RawOptions{Overflow: true, Int32: true}); err == nil {
					t.Fatalf("want go/types refusal, lowered")
				}
				return
			}
			out, _ := prove(t, "inventory.gobra", tc.code, front.RawOptions{Overflow: true, Int32: true})
			r, ok := out[tc.fn]
			if !ok {
				t.Fatalf("missing %s: %v", tc.fn, keys(out))
			}
			if r.Status != tc.verdict || (tc.detail != "" && !strings.Contains(r.Reason, tc.detail)) {
				t.Fatalf("want %s (%s): %+v", tc.verdict, tc.detail, r)
			}
			if tc.name == "inlined-only failure blocks caller" && (r.BlockedBy != "box.sum" || out["box.sum"].Status != "counterexample") {
				t.Fatalf("caller must be blocked by the failing callee: %+v / %+v", r, out["box.sum"])
			}
		})
	}
}

func keys(m map[string]nativegobra.Outcome) []string {
	var k []string
	for name := range m {
		k = append(k, name)
	}
	return k
}

// Fail-closed: constructs that would need a record model this frontend does
// not have are refused, never lowered into an unsound proof.
func TestRawCheckedRecordRefused(t *testing.T) {
	for _, tc := range []struct{ name, code string }{
		{"recursive record method", "func (b box) recur() int { return b.recur() }"},
		{"mutually recursive record methods", "func (b box) first() int { return b.second() }\nfunc (b box) second() int { return b.first() }"},
		{"field assignment", "func (b box) set() int {\n\tb.w = 1\n\treturn b.w\n}"},
		{"record reassignment", "func f(b box) int {\n\tb = box{w: 1, h: 2}\n\treturn b.w\n}"},
		{"pointer receiver", "func (b *box) sum() int {\n\treturn b.w + b.h\n}"},
		{"record equality", "func f(a, b box) bool {\n\treturn a == b\n}"},
		{"record result", "func f(w int) box {\n\treturn box{w: w, h: 0}\n}"},
		{"nested record", "type inner struct{ v int }\ntype outer struct {\n\tin inner\n}"},
		{"partial literal", "func f(w int) int {\n\tb := box{w: w}\n\treturn b.w\n}"},
		{"unknown field", "func f(w int) int {\n\tb := box{w: w, h: 0}\n\treturn b.z\n}"},
		{"bodyless ordinary function", "func g(x int) int"},
		{"call to abstract", "pure func ab(x int) (int)\nfunc f(x int) int {\n\treturn ab(x)\n}"},
		{"abstract method", "pure func (b box) sum() (int)"},
		{"record in contract", "requires b.w < 5\nfunc f(b box) int {\n\treturn b.w\n}"},
		// A method with control flow is not inlined: fail closed at the call.
		{"call to non-single-return method", "func (b box) sum() int {\n\tif b.w > 0 {\n\t\treturn b.w + b.h\n\t}\n\treturn 0\n}\nfunc f(b box) int {\n\treturn b.sum()\n}"},
		// A contracted method may be proved alone, but its body is never
		// inlined at a call site and no summary is trusted there.
		{"call to contracted method", "ensures true\nfunc (b box) sum() int {\n\treturn b.w + b.h\n}\nfunc f(b box) int {\n\treturn b.sum()\n}"},
		{"address of record", "func f() int {\n\tb := box{w: 1, h: 2}\n\treturn use(&b)\n}\nfunc use(p *box) int {\n\treturn 0\n}"},
		{"compound on record", "func f(b box) int {\n\treturn b.w\n}\nfunc g(b box) {\n\tb += 1\n}"},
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

// The diagnostic origin is chosen by statement semantics, not the text
// of overflow_int32.gobra or a comparison-time column adjustment.
func TestRawCheckedRecordCallArgumentOrigin(t *testing.T) {
	const program = `package stock
 type quantities struct { cases int8 }
 func (q quantities) keep(other quantities) int8 {
   return other.cases - other.cases
 }
 func ship(n int8) int8 {
   q := quantities{cases: 0}
   return q.keep(quantities{cases: 2*n})
 }
 func local(n int8) int8 {
   q := quantities{cases: 2*n}
   return q.cases - q.cases
 }
`
	p, err := front.LoadGobraSnapshot("record-positions.gobra", []byte(program), front.RawOptions{Overflow: true})
	if err != nil {
		t.Fatal(err)
	}
	pr := nativegobra.NewProver(p.Functions)
	for _, tc := range []struct{ name, line, start string }{
		{"ship", "   return q.keep(quantities{cases: 2*n})", "{"},
		{"local", "   q := quantities{cases: 2*n}", "2*n"},
	} {
		r := pr.Prove(context.Background(), tc.name)
		var sourceLine int
		for i, text := range strings.Split(program, "\n") {
			if text == tc.line {
				sourceLine = i + 1
			}
		}
		if r.Status != "counterexample" || r.Reason != "integer overflow: mul" || r.Position.Line != sourceLine || r.Position.Column != strings.Index(tc.line, tc.start)+1 || len(r.Parameters) != 1 {
			t.Fatalf("wrong origin or replayed value: %+v", r)
		}
	}
}
