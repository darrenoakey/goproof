package front_test

import (
	"context"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestNativeGoArchitectureControlsIntWidth(t *testing.T) {
	file := map[string][]byte{"timer.go": []byte(`package timer
// @ requires seconds <= 2147483647
// @ ensures result > seconds
func Grow(seconds int) (result int) { return seconds+1 }
`)}
	for _, test := range []struct {
		arch, status string
		width        int
	}{{"386", "counterexample", 32}, {"amd64", "proved", 64}} {
		p, err := front.LoadFilesForArch(file, test.arch)
		if err != nil {
			t.Fatal(err)
		}
		f := p.Functions[0]
		if f.Inputs[0].Width != test.width {
			t.Fatalf("%s: got width %d", test.arch, f.Inputs[0].Width)
		}
		r := nativegobra.Prove(context.Background(), f)
		if r.Status != test.status {
			t.Fatalf("%s: %v", test.arch, r)
		}
		if test.width == 32 && (!strings.Contains(r.Reason, "overflow") || r.Parameters[0].Value != "2147483647") {
			t.Fatalf("expected independent witness of 32-bit max: %+v", r)
		}
	}
}
