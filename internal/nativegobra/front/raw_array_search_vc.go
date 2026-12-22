package front

import "go/token"

func searchOr(a, b *Expr) *Expr { return not(and(not(a), not(b))) }

// Gobra's invariant cut for the first loop forgets the written contents:
// that loop only supplies index bounds, not a value invariant. For this
// read-only search the contents can be projected exactly to whether the
// needle occurs before i, at i, or strictly after i. For any abstract
// partition admitted at a head, an array realizing it exists: each
// nonempty region may contain the needle or only different integers, and
// the current cell is independent. Empty regions are explicitly excluded.
func (p *searchProgram) conditions(fillStore token.Position) {
	f := &p.function
	zero, one, n := initializerNumber(0), initializerNumber(1), initializerNumber(p.length)
	ge := func(a, b *Expr) *Expr { return boolean("ge", a, b) }
	le := func(a, b *Expr) *Expr { return boolean("le", a, b) }
	lt := func(a, b *Expr) *Expr { return boolean("lt", a, b) }
	eq := func(a, b *Expr) *Expr { return boolean("eq", a, b) }
	sum := func(a, b *Expr) *Expr {
		return &Expr{Op: "add", Width: 64, Signed: true, Exact: true, Args: []*Expr{a, b}}
	}
	sub := func(a, b *Expr) *Expr {
		return &Expr{Op: "sub", Width: 64, Signed: true, Exact: true, Args: []*Expr{a, b}}
	}
	add := func(e *Expr, site token.Position, reason string, abstract, searchExit bool) {
		f.Goals = append(f.Goals, Goal{Condition: e, Position: site, Reason: reason, Abstract: abstract, SearchExitCut: searchExit})
	}
	bounds := func(i *Expr) *Expr { return and(ge(i, zero), le(i, n)) }
	fill := initializerVariable("$fill-index#cut")
	i := initializerVariable("$search-index#cut")
	current := initializerVariable("$current-cell#cut")
	prefix := &Expr{Op: "var", Name: "$prefix-has-match#cut"}
	suffix := &Expr{Op: "var", Name: "$suffix-has-match#cut"}
	flag := &Expr{Op: "var", Name: p.flag + "#cut"}
	f.Inputs = append(f.Inputs, fill, i, current, prefix, suffix, flag)
	// The first loop initializes only a local by-value array. Type/shape
	// checking excludes references and side effects. Check the actual
	// annotated bounds invariant, without importing extra value invariants.
	add(bounds(zero), p.fill.bound, "array fill bounds establishment", false, false)
	fillBody := and(bounds(fill), lt(fill, n))
	add(implies(fillBody, and(ge(fill, zero), lt(fill, n))), fillStore, "array fill index bounds", true, false)
	add(implies(fillBody, bounds(sum(fill, one))), p.fill.bound, "array fill bounds preservation", true, false)

	add(bounds(zero), p.search.bound, "search bounds establishment", false, false)
	add(eq(p.initial, truth(false)), p.invariant, "search existential prefix establishment", false, false)
	next := sum(i, one)
	// Prefix/suffix emptiness at the endpoints is a type/array partition
	// fact, not a property inferred from the initializer's RHS.
	partition := and(implies(eq(i, zero), not(prefix)), implies(ge(next, n), not(suffix)))
	cut := and(and(bounds(i), partition), eq(flag, prefix))
	body := and(cut, lt(i, n))
	add(implies(body, and(ge(i, zero), lt(i, n))), p.search.bound, "search index bounds", true, false)
	hit := eq(current, initializerNumber(p.needle))
	whole := searchOr(prefix, searchOr(hit, suffix))
	remaining := body
	var exits []*Expr
	for _, br := range p.branches {
		cond := eq(current, initializerNumber(br.match))
		out := flag
		if br.assign != nil {
			out = br.assign
		}
		// Break does not need to restore the loop invariant. The after-loop
		// assertion uses this exit's actual flag, not the invariant alone.
		exits = append(exits, implies(and(remaining, cond), eq(out, whole)))
		remaining = and(remaining, not(cond))
	}
	add(implies(remaining, bounds(next)), p.search.bound, "search bounds preservation", true, false)
	add(implies(remaining, eq(flag, searchOr(prefix, hit))), p.invariant, "search existential prefix preservation", true, false)
	if p.measure.IsValid() {
		before, after := sub(n, i), sub(n, next)
		add(implies(remaining, and(ge(before, zero), lt(after, before))), p.measure, "search measure decreases", true, false)
	}
	// Verify establishment and all back-edge VCs before any exit
	// refutation can be reported against the upstream assertion oracle.
	for _, e := range exits {
		add(e, p.assertion, "assertion", true, true)
	}
	add(implies(and(cut, not(lt(i, n))), eq(flag, prefix)), p.assertion, "assertion", true, true)
}
