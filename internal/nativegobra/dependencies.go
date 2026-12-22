package nativegobra

import (
	"context"
	"fmt"
	"maps"
	"slices"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// Prover proves selected roots with their transitive local definitions. It
// caches successful body proofs per snapshot and is used serially.
type Prover struct {
	functions map[string]front.Function
	proved    map[string]Outcome
	twice     map[string]bool // names of more than one function
}

func NewProver(functions []front.Function) *Prover {
	p := &Prover{functions: make(map[string]front.Function, len(functions)), proved: make(map[string]Outcome), twice: make(map[string]bool)}
	for _, fn := range functions {
		if _, ok := p.functions[fn.Name]; ok {
			p.twice[fn.Name] = true
		}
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
	if p.twice[name] { // a proof of one would pass for a proof of the other
		return Outcome{Status: "unknown", Position: f.Position, Reason: "more than one function is named " + name}
	}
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
	// A modular method caller's failing own goal is a concrete
	// counterexample when it mentions no abstract call result: its
	// call-site requires, or an obligation recorded before the call (an
	// argument or receiver expression). Such a goal depends on no callee
	// body and is returned before dependencies. A goal that rests on a
	// $call result stays an abstract model and blocks on the dependency.
	if f.HasModularMethods && len(f.Goals) != 0 && !f.HasDeferredCalls {
		out := proveBody(ctx, f)
		if out.Status == "counterexample" && len(out.AbstractModel) == 0 {
			return out
		}
	}
	if f.PackageCalls || f.HasModularRecordCalls || f.Slices != nil && len(f.Dependencies) != 0 {
		// A refutation never needs the callees; a proof still waits for them.
		if out := proveBody(ctx, f); out.Status == "counterexample" || out.Status == "abstract-counterexample" {
			return out
		}
	}
	if f.HasInlinePureCalls && len(f.CallResults) == 0 && !f.HasDeferredCalls {
		// All calls in this body use checked source expressions, not
		// modular summaries. The first failed ordered obligation is safe
		// to examine before dependencies; only a concrete call-requires
		// counterexample is returned early. Success is still dependency-gated.
		out := proveBody(ctx, f)
		if out.Status == "counterexample" && out.Callee != "" {
			return out
		}
		early = &out
	}
	if cycle := p.cycle(name); len(cycle) != 0 {
		return p.proveCycle(ctx, name, cycle)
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
			// Conditional evidence only: the caller's own obligations are
			// checked once, independently of every callee body. It never
			// changes the verdict above.
			blocked.CallerObligations = ownObligations(ctx, f)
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

// cycle lists the functions that name reaches and that reach name, in order of
// their names. It is empty if there is none, not even name itself, or if one of
// them may not be in a cycle: such a cycle is never proved.
func (p *Prover) cycle(name string) []string {
	reach := func(from string) map[string]bool {
		seen, next := map[string]bool{}, []string{from}
		for len(next) != 0 {
			f := p.functions[next[0]]
			next = next[1:]
			for _, dep := range f.Dependencies {
				if !seen[dep] {
					seen[dep] = true
					next = append(next, dep)
				}
			}
		}
		return seen
	}
	var out []string
	for _, other := range slices.Sorted(maps.Keys(reach(name))) {
		if other != name && !reach(other)[name] {
			continue
		}
		if !mayCycle(p.functions[other]) || p.twice[other] {
			return nil
		}
		out = append(out, other)
	}
	return out
}

// mayCycle admits a function with the CycleRule if the jump executor lowered it
// and it is in no other form. That executor uses a callee by its contract only.
// The other forms may hold a callee's body, or be a pure function, which would
// justify itself.
func mayCycle(f front.Function) bool {
	return f.CycleRule && f.Loops != nil && f.Slices == nil && f.Heap == nil && f.Opaque == nil &&
		len(f.Goals) == 0 && len(f.Cases) == 0 && len(f.EntryUniversals) == 0 &&
		!f.RawPureBoolean && !f.HasInlinePureCalls
}

// proveCycle decides name, a function of the cycle. If every body meets its
// contract, assuming the contracts at its calls, then every call that returns
// meets its contract. That holds for the cycle as a whole only, so no function
// of it is proved, or remembered as proved, before all are.
func (p *Prover) proveCycle(ctx context.Context, name string, cycle []string) Outcome {
	own := proveBody(ctx, p.functions[name])
	if own.Status != "proved" {
		return own
	}
	blocked := func(by string, out Outcome) Outcome {
		pos := out.Position
		if !pos.IsValid() {
			pos = p.functions[name].Position
		}
		return Outcome{Status: "unknown", Position: pos, BlockedBy: by, Callee: out.Callee,
			Reason: fmt.Sprintf("dependency %s not proved (%s): %s", by, out.Status, out.Reason)}
	}
	bodies := map[string]Outcome{name: own}
	for _, member := range cycle {
		f := p.functions[member]
		if member != name {
			out := proveBody(ctx, f)
			if out.Status != "proved" {
				return blocked(member, out)
			}
			bodies[member] = out
		}
		for _, dep := range f.Dependencies {
			if slices.Contains(cycle, dep) {
				continue
			}
			if out := p.prove(ctx, dep, map[string]bool{}); out.Status != "proved" {
				return blocked(dep, out)
			}
		}
	}
	for member, out := range bodies {
		out.Reason += "; the function is in a cycle of calls, so this is about calls that return"
		p.proved[member] = out
	}
	return p.proved[name]
}

// ownObligations discharges exactly the goals that belong to the caller,
// independently of every callee body. A modular caller has no goal inside a
// callee body, so every goal is its own and this is a proof of the caller
// under its callees' declared contracts. The result is nil unless the
// caller has at least one own goal and every one is proved; a failing own
// goal, or no goal at all, leaves no evidence.
func ownObligations(ctx context.Context, f front.Function) *CallerObligations {
	if f.Slices != nil {
		if len(f.Slices.Obligations) == 0 || proveBody(ctx, f).Status != "proved" {
			return nil
		}
		return &CallerObligations{Kind: "proved-under-callee-contracts", Possible: f.Slices.Possible, Discharged: len(f.Slices.Obligations), Modular: true, Callees: slices.Clone(f.Dependencies)}
	}
	if len(f.Goals) == 0 || (len(f.CallResults) != 0 && !f.HasModularMethods) {
		return nil // abstract call results of a non-method summary
	}
	if proveBody(ctx, f).Status != "proved" {
		return nil
	}
	unaided := f.WithoutEnsures != nil && proveBody(ctx, *f.WithoutEnsures).Status == "proved"
	return &CallerObligations{Kind: "proved-under-callee-contracts", Unaided: unaided, Discharged: len(f.Goals), Modular: f.HasModularMethods || f.HasModularRecordCalls, Callees: slices.Clone(f.Dependencies)}
}
