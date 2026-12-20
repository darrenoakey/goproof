package front_test

import (
	"context"
	"errors"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

const fixedConstants = `package inventory
const (
  signed = ^int8(127)
  unsigned = ^uint8(0b11110000)
  huge = 1 << 120
  negative = int8(-127) >> 10
  masked = uint32(65535) &^ 0b11
)
func Check() {
  assert signed == -128
  assert unsigned == 15
  assert huge == 1329227995784915872903807060280344576
  assert negative == -1
  assert masked == 65532
}
`

func TestRawBitwiseIntegerAssertionsAreProvedAndRefuted(t *testing.T) {
	for _, test := range []struct{ name, src, want string }{
		{"correct", fixedConstants, "proved"},
		{"incorrect", strings.Replace(fixedConstants, "assert unsigned == 15", "assert unsigned == 14", 1), "counterexample"},
	} {
		t.Run(test.name, func(t *testing.T) {
			p, err := front.LoadGobraFile("inventory.gobra", []byte(test.src))
			if err != nil || len(p.Functions) != 1 || len(p.Functions[0].Goals) != 5 {
				t.Fatalf("did not lower exactly five assertions: %v, %+v", err, p)
			}
			r := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Check")
			if r.Status != test.want {
				t.Fatalf("want %s: %+v", test.want, r)
			}
			if test.want == "counterexample" && (r.Position.Filename != "inventory.gobra" || r.Position.Line != 11 || r.Reason != "assertion") {
				t.Fatalf("wrong assertion location: %+v", r)
			}
		})
	}
}

func TestRawConstantDiagnosticsAreSortedAndSpecific(t *testing.T) {
	const invalid = `package inventory
const (
  narrow = int8(1 << 10)
  mixed = int8(1) & uint8(1)
  shift = 12 >> -1
)
`
	p, err := front.LoadGobraFile("inventory.gobra", []byte(invalid))
	var typed *front.RawConstantTypeErrors
	if p != nil || !errors.As(err, &typed) {
		t.Fatalf("expected typed rejection, got %+v %v", p, err)
	}
	got := typed.Diagnostics()
	if len(got) != 3 {
		t.Fatalf("want 3 diagnostics, got %+v", got)
	}
	for i, want := range []string{"overflows int8", "mismatched types", "negative shift count"} {
		d := got[i]
		if d.Position.Filename != "inventory.gobra" || d.Position.Line != i+3 || !strings.Contains(d.Message, want) {
			t.Fatalf("want %q at line %d, got %+v", want, i+3, d)
		}
	}
}

func TestRawConstantSupportDoesNotAdmitOtherLanguageForms(t *testing.T) {
	for _, body := range []string{
		"const A = iota\nconst B = int8(300)",
		"const A = len(1)\nconst B = int8(300)",
		"const A = " + strings.Repeat("(", 300) + "1" + strings.Repeat(")", 300),
		"const (A = 1; B)\nconst C = int8(300)",
		"const A = 1\nfunc F(x bool) { assert x }",
		"const A = 1\nfunc F(x int) (y int) { return x & A }",
		"const A = 1\nfunc F() { }",
		"const A = 1",
	} {
		p, err := front.LoadGobraFile("inventory.gobra", []byte("package inventory\n"+body+"\n"))
		var typed *front.RawConstantTypeErrors
		if p != nil || err == nil || errors.As(err, &typed) {
			t.Fatalf("unsupported input produced proof or mapped rejection: %s\n%+v %v", body, p, err)
		}
	}
}
