package nativegobra

import (
	"context"
	"fmt"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// Prover proves selected roots with their transitive local definitions. It
// caches successful body proofs per snapshot and is used serially.
type Prover struct {
	functions map[string]front.Function
	proved    map[string]Outcome
}

func NewProver(functions []front.Function) *Prover {
	p := &Prover{functions: make(map[string]front.Function, len(functions)), proved: make(map[string]Outcome)}
	for _, fn := range functions {
		p.functions[fn.Name] = fn
	}
	return p
}

// Prove proves a selected function and each required definition, leaves first.
// A failed dependency prevents proof of its caller, even on an unreachable
// call path. Its diagnostic is not presented as a counterexample to the caller.
func (p *Prover) Prove(ctx context.Context, name string) Outcome {
	return p.prove(ctx, name, make(map[string]bool))
}

func (p *Prover) prove(ctx context.Context, name string, active map[string]bool) Outcome {
	f, ok := p.functions[name]
	if !ok {
		return Outcome{Status: "unknown", Reason: "missing proof definition: " + name}
	}
	if err := ctx.Err(); err != nil {
		return Outcome{Status: "unknown", Position: f.Position, Reason: err.Error()}
	}
	if out, ok := p.proved[name]; ok {
		return out
	}
	if active[name] {
		return Outcome{Status: "unknown", Position: f.Position, Reason: "recursive proof dependency: " + name}
	}
	active[name] = true
	defer delete(active, name)
	var early *Outcome
	if f.HasInlinePureCalls && len(f.CallResults) == 0 && !f.HasDeferredCalls {
		// All calls in this body use checked source expressions, not
		// modular summaries. The first failed ordered obligation is safe
		// to examine before dependencies; only a concrete call-requires
		// counterexample is returned early. Success is still dependency-gated.
		out := proveBody(ctx, f)
		if out.Status == "counterexample" && out.Callee != "" {
			return out
		}
		// A caller whose own obligations fail has a concrete counterexample
		// that depends on no summary; report it even if an inlined callee
		// also fails. A failure located inside the inlined callee keeps the
		// caller blocked on that dependency.
		if out.Status == "counterexample" && f.HasInlinedMethods {
			return out
		}
		early = &out
	}
	for _, dep := range f.Dependencies {
		out := p.prove(ctx, dep, active)
		if out.Status != "proved" {
			pos := out.Position
			if !pos.IsValid() {
				pos = f.Position
			}
			blocked := Outcome{Status: "unknown", Position: pos, BlockedBy: dep, Callee: out.Callee,
				Reason: fmt.Sprintf("dependency %s not proved (%s): %s", dep, out.Status, out.Reason)}
			if early != nil && early.BlockedBy == dep && early.AbstractModelKind == "inlined-operation" {
				blocked.AbstractModelKind = early.AbstractModelKind
				blocked.AbstractModel = early.AbstractModel
			}
			return blocked
		}
	}
	var out Outcome
	if early != nil {
		out = *early
	} else {
		out = proveBody(ctx, f)
	}
	if out.Status == "proved" {
		p.proved[name] = out
	}
	return out
}
