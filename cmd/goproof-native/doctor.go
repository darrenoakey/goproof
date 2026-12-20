package main

import (
	"context"
	"fmt"
	"io"
	"runtime"
	"runtime/debug"
	"strings"
	"time"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func printNativeVersion(w io.Writer) error {
	version := "(development)"
	solverVersion := "unknown"
	if info, ok := debug.ReadBuildInfo(); ok {
		if info.Main.Version != "" {
			version = info.Main.Version
		}
		for _, d := range info.Deps {
			if d.Path != "github.com/darrenoakey/goproof/solver" {
				continue
			}
			solverVersion = d.Version
			if d.Replace != nil {
				solverVersion += " (development replacement)"
			}
		}
	}
	_, err := fmt.Fprintf(w, "goproof-native %s\nGo %s %s/%s\nsolver %s\nJVM: no; external solver: no; fallback: none; full Gobra parity: no\n", version, runtime.Version(), runtime.GOOS, runtime.GOARCH, solverVersion)
	return err
}

// doctor runs actual native proofs on built-in ordinary Go contracts. No
// downloads, source package writes, external command, setup or fallback.
func doctor(w io.Writer) error {
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	for _, test := range []struct{ name, source, status, reason string }{
		{"safe", "// @ requires x < 127\n// @ ensures result > x\nfunc F(x int8) (result int8) { return x+1 }", "proved", ""},
		{"wrong", "// @ ensures result > x\nfunc F(x int8) (result int8) { return x }", "counterexample", "postcondition"},
		{"exact", "// @ ensures result+1 > result\nfunc F(x int8) (result int8) { return x }", "proved", "exact linear verification"},
		{"unknown", "// @ requires x == 5 && x == 6\n// @ ensures false\nfunc F(x int8) (result int8) { return x }", "unknown", "no satisfying input"},
	} {
		p, err := front.LoadFiles(map[string][]byte{"doctor.go": []byte("package inventory\n\n" + test.source)})
		if err != nil {
			return fmt.Errorf("native doctor %s cannot lower its control: %w", test.name, err)
		}
		if len(p.Functions) != 1 {
			return fmt.Errorf("native doctor %s expected exactly one function", test.name)
		}
		verdict := nativegobra.Prove(ctx, p.Functions[0])
		if verdict.Status != test.status || !strings.Contains(verdict.Reason, test.reason) {
			return fmt.Errorf("native doctor %s expected %s, got %s (%s)", test.name, test.status, verdict.Status, verdict.Reason)
		}
		if _, err := fmt.Fprintf(w, "  %-8s %s\n", test.name, verdict.Status); err != nil {
			return err
		}
	}
	_, err := fmt.Fprintln(w, "native doctor: all four controls behaved as expected (not a Gobra parity test)")
	return err
}
