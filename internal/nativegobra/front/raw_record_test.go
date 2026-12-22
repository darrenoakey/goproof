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
		case "rect.smallerArea":
			// Honest non-proof receipts. smallerArea is checked modularly
			// against rect.area's declared (empty) contract: none of its own
			// goals contains a callee body term, and every one is proved.
			// It is still not proved, because the rect.area body fails; it
			// is blocked on that dependency and is never a counterexample of
			// its own. No diagnostic is pinned for 70-72, as upstream reports none.
			if r.Status != "unknown" {
				t.Errorf("%s: want unknown (blocked), got %+v", fn.Name, r)
			}
			if fn.Name == "rect.smallerArea" {
				area := pr.Prove(context.Background(), "rect.area")
				o := r.CallerObligations
				if r.BlockedBy != "rect.area" || area.Status != "counterexample" || area.Position.Line != 62 || area.Position.Column != 9 {
					t.Errorf("want smallerArea blocked on the failing rect.area body at 62:9: %+v", r)
				}
				if o == nil || o.Kind != "proved-under-callee-contracts" || !o.Modular || o.Discharged == 0 || len(o.Callees) != 1 || o.Callees[0] != "rect.area" {
					t.Errorf("want nonzero own goals proved under the rect.area contract: %+v", r)
				}
				if len(r.Parameters) != 0 || len(r.AbstractModel) != 0 {
					t.Errorf("a blocked caller must carry no witness of its own: %+v", r)
				}
			}
		case "whileCheck":
			// The pinned OverflowChecksTransform hoists the condition's
			// overflow check before the loop and checks the body for an
			// arbitrary head under the condition in unbounded arithmetic. The
			// pinned diagnostic is therefore the body site 89:3, refuted at the
			// replayed head MaxInt32. Go wraps the condition and leaves the loop
			// before the body runs, so it is a Gobra loop-head obligation, never
			// a Go execution or a source parameter.
			if r.Status != "abstract-counterexample" || r.Position.Line != 89 || r.Position.Column != 3 || r.Reason != "integer overflow: add" {
				t.Errorf("whileCheck: want pinned loop-head refutation at 89:3, got %+v", r)
			}
			if r.AbstractModelKind != nativegobra.CheckedLoopHeadKind || len(r.Parameters) != 0 || len(r.AbstractModel) != 1 || r.AbstractModel[0].Name != "x#1" || r.AbstractModel[0].Value != "2147483647" {
				t.Errorf("whileCheck: want the replayed head MaxInt32 as the only witness: %+v", r)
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
		// Only the callee body fails here. The caller is checked against the
		// callee's declared (empty) contract and is blocked on that
		// dependency: never proved, and never a counterexample of its own.
		// The callee holds the concrete diagnostic.
		{"callee-only failure blocks caller", rawRecordPrelude + "func (b box) sum() int {\n\treturn b.w + b.h\n}\nfunc f(n int) int {\n\treturn box{w: n, h: n}.sum()\n}", "f", "unknown", "dependency box.sum not proved"},
		// A one-sided guard does not bound the operands: the negative
		// receiver-field model is a genuine counterexample, not a proof.
		{"one-sided guard is not a bound", rawRecordPrelude + "func (b box) sum() int {\n\tif b.w < 100 && b.h < 100 {\n\t\treturn b.w + b.h\n\t}\n\treturn 0\n}", "box.sum", "counterexample", "integer overflow: add"},
		{"unguarded method", rawRecordPrelude + "func (b box) sum() int {\n\treturn b.w + b.h\n}", "box.sum", "counterexample", "integer overflow: add"},
		{"guarded field product", rawRecordPrelude + "func area(b box) int {\n\tif b.w >= 0 && b.w <= 100 && b.h >= 0 && b.h <= 100 {\n\t\treturn b.w * b.h\n\t}\n\treturn 0\n}", "area", "proved", ""},
		{"unguarded field product", rawRecordPrelude + "func area(b box) int {\n\treturn b.w * b.h\n}", "area", "counterexample", "integer overflow: mul"},
		// The receiver literal's element obligations are the caller's own
		// and are recorded before the call, in source order.
		{"literal receiver element overflows first", rawRecordPrelude + "func (b box) sum() int {\n\treturn b.w + b.h\n}\nfunc build(n int) int {\n\treturn box{w: 2 * n, h: n}.sum()\n}", "build", "counterexample", "integer overflow: mul"},
		// The caller's own argument obligation is its concrete counterexample
		// even though the callee body also fails.
		{"caller own obligation before failing callee", rawRecordPrelude + "func (b box) sum() int {\n\treturn b.w + b.h\n}\nfunc build(n int) int {\n\treturn box{w: 2 * n, h: 0}.sum()\n}", "build", "counterexample", "integer overflow: mul"},
		{"raw loop body is an abstract head refutation", "package inventory\nfunc f(x int) {\n\tx = 0\n\tfor x + 1 > 0 {\n\t\tx += 1\n\t}\n}", "f", "abstract-counterexample", "integer overflow: add"},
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
			if tc.name == "callee-only failure blocks caller" && (r.BlockedBy != "box.sum" || out["box.sum"].Status != "counterexample" || r.CallerObligations == nil || r.CallerObligations.Discharged == 0) {
				t.Fatalf("caller must be blocked by the failing callee with its own goals proved: %+v / %+v", r, out["box.sum"])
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
		// A modular call yields exactly one constrained result; a method
		// without a result has nothing to constrain at the call site.
		{"call to method without result", "func (b box) show() int {\n\treturn b.w\n}\nfunc f(b box) {\n\tb.show()\n}"},
		// A record argument is passed by value at the call site; only a
		// literal has source terms for every field.
		{"record argument must be a literal", "func (b box) same(o box) bool {\n\treturn b.w == o.w\n}\nfunc f(b, o box) bool {\n\treturn b.same(o)\n}"},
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
