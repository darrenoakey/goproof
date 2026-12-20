package front_test

import (
	"errors"
	"fmt"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

const (
	ghostBitwise = "bitwise operations are not defined for the `integer` type"
	ghostShift   = "shift operations are not defined for the `integer` type"
)

// ghostFile wraps each expression in its own pinned-style ghost function.
func ghostFile(exprs ...string) string {
	var b strings.Builder
	b.WriteString("package ghosts\n")
	for i, e := range exprs {
		fmt.Fprintf(&b, "\nghost\ndecreases\npure func f%d(a, b, c, d integer) integer {\n    return %s\n}\n", i, e)
	}
	return b.String()
}

// ghostExtra appends one more ghost function, g, beside a ghostFile.
func ghostExtra(expr string) string {
	return "\nghost\ndecreases\npure func g(a integer) integer {\n    return " + expr + "\n}\n"
}

func loadGhost(src string) ([]front.RawTypeDiagnostic, error) {
	p, err := front.LoadGobraFile("ghosts.gobra", []byte(src))
	if p != nil {
		panic("ghost snapshot was lowered to a proof program")
	}
	var typed *front.RawTypeErrors
	if errors.As(err, &typed) {
		return typed.Diagnostics(), nil
	}
	return nil, err
}

type ghostSite struct {
	line, column int
	message      string
}

func TestRawGhostIntegerBitwiseAndShiftRejections(t *testing.T) {
	// Each function body sits on line 6 + 6*i; "    return " is 11 columns.
	for _, row := range []struct {
		name  string
		exprs []string
		want  []ghostSite
	}{
		{"binary bitwise and duplicate operands", []string{"a & b", "a | a", "a ^ 1", "1 &^ a"}, []ghostSite{{6, 12, ghostBitwise}, {12, 12, ghostBitwise}, {18, 12, ghostBitwise}, {24, 12, ghostBitwise}}},
		{"complement and shifts", []string{"^a", "a << b", "a >> 3", "(a + 1) << 2"}, []ghostSite{{6, 12, ghostBitwise}, {12, 12, ghostShift}, {18, 12, ghostShift}, {24, 12, ghostShift}}},
		{"ill-typed child suppresses its ancestors", []string{"(a & b) | c", "((a << 1) + 2) * 3"}, []ghostSite{{6, 13, ghostBitwise}, {12, 14, ghostShift}}},
		{"independent siblings are both checked", []string{"(a & b) | (c >> d)"}, []ghostSite{{6, 13, ghostBitwise}, {6, 23, ghostShift}}},
		{"constant operands keep untyped bitwise rules", []string{"(1 & 3) | (8 >> 1)", "a + ^(7 &^ 2)", "-a & 1"}, []ghostSite{{18, 12, ghostBitwise}}},
	} {
		t.Run(row.name, func(t *testing.T) {
			got, err := loadGhost(ghostFile(row.exprs...))
			if err != nil {
				t.Fatal(err)
			}
			if len(got) != len(row.want) {
				t.Fatalf("want %d diagnostics, got %+v", len(row.want), got)
			}
			for i, w := range row.want {
				d := got[i]
				if d.Position.Filename != "ghosts.gobra" || d.Position.Line != w.line || d.Position.Column != w.column || d.Message != w.message {
					t.Fatalf("diagnostic %d: want %+v, got %+v", i, w, d)
				}
			}
		})
	}
}

func TestRawGhostIntegerFailsClosed(t *testing.T) {
	rejected := ghostFile("a & b")
	for _, row := range []struct{ name, src string }{
		{"well typed has no proof lowering", ghostFile("(1 & 3) | (8 >> 1)", "a + b * 2 - c / 3 % d")},
		{"unmodeled comparison beside a rejection", rejected + ghostExtra("a < a")},
		{"call beside a rejection", rejected + ghostExtra("f0(a, a, a, a)")},
		{"missing decreases", strings.Replace(rejected, "decreases\n", "", 1)},
		{"decreases measure", strings.Replace(rejected, "decreases\n", "decreases a\n", 1)},
		{"not pure", strings.Replace(rejected, "pure func", "func", 1)},
		{"ordinary function beside ghost", rejected + "\nfunc h() {\n}\n"},
		{"ghost statement", "package ghosts\n\nfunc h() {\n    ghost var n int\n}\n"},
		{"bounded parameter", strings.Replace(rejected, "d integer", "d int", 1)},
		{"named result", strings.Replace(rejected, ") integer {", ") (r integer) {", 1)},
		{"two statements", strings.Replace(rejected, "    return", "    return a\n    return", 1)},
		{"unknown name", ghostFile("a & e")},
		{"constant zero divisor", rejected + ghostExtra("a / (1 - 1)")},
		{"negative constant shift", ghostFile("a << -1")},
		{"oversized constant shift", ghostFile("a >> 513")},
		{"constant shifted by variable", ghostFile("1 << a")},
		{"hex literal", ghostFile("a & 0x1")},
		{"specification comment", "//@ requires true\n" + rejected},
		{"import", strings.Replace(rejected, "package ghosts\n", "package ghosts\nimport \"time\"\n", 1)},
		{"type declaration", rejected + "\ntype T int\n"},
		{"constant growth", ghostFile(strings.Repeat("(", 10) + "1 << 512" + strings.Repeat(") * (1 << 512)", 10) + " & a")},
		{"duplicate function", rejected + strings.Replace(ghostExtra("a & a"), "func g(", "func f0(", 1)},
	} {
		t.Run(row.name, func(t *testing.T) {
			got, err := loadGhost(row.src)
			if err == nil || got != nil {
				t.Fatalf("unsupported ghost input was mapped: %+v %v\n%s", got, err, row.src)
			}
		})
	}
}
