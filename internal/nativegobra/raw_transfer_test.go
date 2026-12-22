package nativegobra_test

import (
	"context"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func TestRawStatelessLoopTransferChecksRealContinuation(t *testing.T) {
	for _, tc := range []struct{ body, want, binding string }{
		{"for ready { continue }\nassert !ready", "proved", ""},
		{"for ready { continue }\nassert ready", "counterexample", "false"},
		{"for ready { break }\nassert !ready", "counterexample", "true"},
		{"for !ready { continue }\nassert ready", "proved", ""},
	} {
		source := "package warehouse\nfunc Dispatch(ready bool) {\n" + tc.body + "\n}\n"
		p, err := front.LoadGobraFile("dispatch.gobra", []byte(source))
		if err != nil || len(p.Functions) != 1 || len(p.Functions[0].Goals) != 1 {
			t.Fatalf("want lowered assertion: %+v %v", p, err)
		}
		got := nativegobra.NewProver(p.Functions).Prove(context.Background(), "Dispatch")
		if got.Status != tc.want {
			t.Fatalf("%s: want %s, got %+v", tc.body, tc.want, got)
		}
		if tc.binding != "" && (got.Position.Line != 4 || got.Position.Column != 1 || len(got.Parameters) != 1 || got.Parameters[0].Value != tc.binding) {
			t.Fatalf("expected replayed Boolean input and assertion site: %+v", got)
		}
	}
}

func TestRawStatelessLoopRefusesMutableOrUnmodeledFlow(t *testing.T) {
	for _, body := range []string{
		"for ready { ready = false; continue }\nassert false",
		"for ready { if ready { break } }\nassert true",
		"for ; ready; ready = false { continue }\nassert false",
		"for ready { break Outer }\nassert true",
		"for ready { continue }\nassert absent",
		"for ready { continue }", // no admitted verification conditions
	} {
		p, err := front.LoadGobraFile("refused.gobra", []byte("package warehouse\nfunc Dispatch(ready bool) {\n"+body+"\n}\n"))
		if p != nil || err == nil {
			t.Fatalf("unsupported source was accepted: %s: %+v %v", body, p, err)
		}
	}
}
