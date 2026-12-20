package main

import (
	"context"
	"errors"
	"fmt"
	"path"
	"strings"
	"time"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

const (
	proved         = "proved"
	counterexample = "counterexample"
	unknown        = "unknown"
	unsupported    = "unsupported"
	matched        = "matched"
	mismatch       = "mismatch"
	unported       = "unported"
	timedOut       = "timeout"
)

type position struct {
	File   string `json:"file"`
	Line   int    `json:"line"`
	Column int    `json:"column"`
}

func (p position) validFor(file string) bool {
	return p.File == file && p.Line > 0 && p.Column > 0
}

type functionResult struct {
	Function string   `json:"function"`
	Verdict  string   `json:"verdict"`
	Position position `json:"position"`
	Reason   string   `json:"reason,omitempty"`
}

type caseResult struct {
	fixture
	Status   string           `json:"status"`
	Detail   string           `json:"detail,omitempty"`
	Observed []functionResult `json:"observed_native,omitempty"`
}

type report struct {
	GobraTag    string         `json:"gobra_tag"`
	GobraCommit string         `json:"gobra_commit"`
	Scope       string         `json:"scope"`
	Complete    bool           `json:"complete"`
	Counts      map[string]int `json:"counts"`
	Cases       []caseResult   `json:"cases"`
}

func replay(ctx context.Context, c corpus, budget time.Duration) report {
	r := report{GobraTag: c.GobraTag, GobraCommit: c.GobraCommit, Scope: "native frontend and solver; not wrapper parity", Counts: map[string]int{}}
	for _, f := range c.Cases {
		caseCtx, cancel := context.WithTimeout(ctx, budget)
		got := replayCase(caseCtx, f)
		cancel()
		r.Counts[got.Status]++
		r.Cases = append(r.Cases, got)
	}
	r.Complete = len(c.Cases) > 0 && r.Counts[matched] == len(c.Cases)
	return r
}

func replayCase(ctx context.Context, f fixture) caseResult {
	r := caseResult{fixture: f}
	finish := func(status, detail string) caseResult {
		if err := ctx.Err(); err != nil {
			status, detail = unknown, err.Error()
			if errors.Is(err, context.DeadlineExceeded) {
				status = timedOut
			}
		}
		r.Status, r.Detail = status, detail
		return r
	}
	if err := ctx.Err(); err != nil {
		return finish(unknown, err.Error())
	}
	// Use fixed 64-bit Go int semantics, not the architecture running the CLI.
	// Raw Gobra sources are probes only: neither their frontend dialect nor
	// their backend flags are emulated (including the Gobra 32-bit model).
	name := strings.TrimSuffix(path.Base(f.Path), ".txt")
	if f.Reference != nil {
		name = strings.TrimSuffix(name, ".gobra") + ".go"
	}
	p, err := front.LoadFilesForArch(map[string][]byte{name: f.source}, "amd64")
	if err != nil {
		return finish(unsupported, err.Error())
	}
	for _, fn := range p.Functions {
		if err := ctx.Err(); err != nil {
			return finish(unknown, err.Error())
		}
		out := nativegobra.Prove(ctx, fn)
		pos := position{File: out.Position.Filename, Line: out.Position.Line, Column: out.Position.Column}
		if pos.File == name {
			pos.File = f.Path
		}
		r.Observed = append(r.Observed, functionResult{Function: fn.Name, Verdict: out.Status, Position: pos, Reason: out.Reason})
	}
	for _, out := range r.Observed {
		if out.Verdict != proved && out.Verdict != counterexample {
			return finish(unknown, fmt.Sprintf("%s: %s (%s)", out.Function, out.Verdict, out.Reason))
		}
	}
	if f.Reference != nil {
		return finish(unported, "raw source has no equivalent native replay or diagnostic mapping")
	}
	if err := compare(f.Expected, r.Observed); err != nil {
		return finish(mismatch, err.Error())
	}
	return finish(matched, "explicit native verdicts and positions matched")
}

func compare(expected, observed []functionResult) error {
	if len(expected) == 0 || len(observed) != len(expected) {
		return fmt.Errorf("expected %d checked function(s), observed %d", len(expected), len(observed))
	}
	remaining := make(map[string]functionResult, len(expected))
	for _, e := range expected {
		remaining[e.Function] = e
	}
	for _, got := range observed {
		want, ok := remaining[got.Function]
		if !ok {
			return fmt.Errorf("unexpected or duplicate function %s", got.Function)
		}
		delete(remaining, got.Function)
		if (got.Verdict != proved && got.Verdict != counterexample) || got.Verdict != want.Verdict {
			return fmt.Errorf("%s: expected %s, got %s", got.Function, want.Verdict, got.Verdict)
		}
		if got.Position != want.Position {
			return fmt.Errorf("%s: expected %s:%d:%d, got %s:%d:%d", got.Function, want.Position.File, want.Position.Line, want.Position.Column, got.Position.File, got.Position.Line, got.Position.Column)
		}
		if want.Reason != "" && got.Reason != want.Reason {
			return fmt.Errorf("%s: expected reason %q, got %q", got.Function, want.Reason, got.Reason)
		}
	}
	return nil
}
