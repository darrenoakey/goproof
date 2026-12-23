package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"maps"
	"slices"
)

// Calls through an interface, and the proofs that they rest on.
//
// A call uses the contract of the interface's method. So it depends on the check of
// that contract, and on a proof for each type that is used as such an interface
// anywhere in the file. absInterface.implemented records those uses while the file
// is checked; absPairs is the proofs that they need.

// absPair is a method that must keep the contract of an interface's method.
type absPair struct{ impl, want *feEntity }

func absPlace(c *feCheck, n *feEntity) string {
	p := c.f.at(n.id.Pos())
	return fmt.Sprintf("%s at %d:%d", n.id.Name, p.Line, p.Column)
}

// name is the Function of the proof, and absContractName that of the check of a
// contract in an interface. No source can use them.
func (p absPair) name(c *feCheck) string {
	return "(proof of " + c.functionName(p.impl.fn) + " for " + absPlace(c, p.want) + ")"
}

func absContractName(c *feCheck, want *feEntity) string {
	return "(contract of " + absPlace(c, want) + ")"
}

// absPairsOf is the proofs for one use of a type as an interface.
func absPairsOf(c *feCheck, n absNeed) (out []absPair, err error) {
	at := c.f.at(n.itf.node.Pos())
	members, _ := n.itf.all()
	for _, name := range slices.Sorted(maps.Keys(members)) {
		want := members[name].n
		if want.kind != "method" {
			continue
		}
		impl := absMemberOf(c, n.typ, name)
		if impl == nil || impl.kind != "method" {
			return nil, unsupported(at, "%s has no method %s for a proof", n.typ, name)
		}
		if feUnder(n.typ).Kind == "interface" {
			if impl != want { // one is embedded in the other, or the contracts differ
				return nil, unsupported(at, "an interface used as another one with a contract of its own for %s", name)
			}
			continue
		}
		out = append(out, absPair{impl, want})
	}
	return out, nil
}

// absPairs is all proofs that the file needs, each once.
func absPairs(c *feCheck) (out []absPair, err error) {
	for _, n := range absTypes(c).needs {
		own, err := absPairsOf(c, n)
		if err != nil {
			return nil, err
		}
		for _, p := range own {
			if !slices.Contains(out, p) {
				out = append(out, p)
			}
		}
	}
	return out, nil
}

// demanded stops the run at a conversion for which the checker recorded no need of
// proofs. Without this, a conversion that it overlooked would go unproved.
func (a *absRun) demanded(from, to *feType, at token.Pos) {
	c, t := a.checker(), feSingle(from)
	itf, ok := feUnder(feSingle(to)).Itf.(*absInterface)
	if c == nil || !ok || feBad(t) {
		a.stop(a.fail(at, "a conversion to %s", to))
		return
	}
	if members, _ := itf.all(); t.Kind == "nil" || len(members) == 0 {
		return
	}
	if own, is := feUnder(t).Itf.(*absInterface); is && own == itf {
		return
	}
	if !slices.ContainsFunc(absTypes(c).needs, func(n absNeed) bool { return n.itf == itf && feSame(n.typ, t) }) {
		a.stop(a.fail(at, "a conversion of %s to %s without a proof", t, to))
	}
}

// absThrough prepares a call x of the interface method n: in is the state of the
// callee, s the one that the receiver is evaluated in. The nil check comes before
// all that the method requires (InterfaceEncoding.scala:94-103).
func absThrough(r *jumpRun, x *ast.CallExpr, n *feEntity, s, in jumpState) (jumpState, bool) {
	a := absOf(r)
	c := a.checker()
	sel, ok := feUnparen(x.Fun).(*ast.SelectorExpr)
	// A built-in method of a channel has no declaration with a receiver either.
	if c == nil || !ok || n.fn.Recv != nil || c.kindOf(c.typeOf(sel.X)) != "interface" {
		a.stop(a.fail(x.Pos(), "this call through an interface"))
		return in, false
	}
	if n.spec.pure || len(n.spec.measures) != 0 {
		a.stop(a.fail(x.Pos(), "a call of a pure method, or one with a measure, through an interface"))
		return in, false
	}
	i := a.itf(sel.X, s)
	pairs, err := absPairs(c)
	if err != nil {
		a.stop(err)
	}
	if a.err != nil {
		return in, false
	}
	a.deps[absContractName(c, n)] = true
	for _, p := range pairs {
		if p.want == n {
			a.deps[p.name(c)] = true
		}
	}
	b := a.logic()
	goal := termBool(b.Not(b.Eq(i.t, a.nilItf().t)))
	if in, ok = a.check(in, goal, failure("precondition_error", "receiver_is_nil_error"), a.at(x.Pos())); !ok {
		return in, false
	}
	return in.with(absThis, i), a.err == nil
}

// absContracts checks each contract in an interface on its own: that it has a
// meaning for any receiver and any arguments.
func absContracts(c *feCheck, run func() *jumpRun) (out []Function, err error) {
	for _, i := range absTypes(c).interfaces {
		for _, m := range i.own {
			if m.n.kind != "method" {
				continue
			}
			spec, at := m.n.spec, c.f.at(absAt(c, m.field))
			for _, q := range spec.measures {
				if len(q.tuple) != 0 || q.cond != nil {
					return nil, unsupported(at, "an interface method with a termination measure of its own")
				}
			}
			c.f.specs[m.n.fn] = spec
			r := run()
			entry, err := feLowered{c: c}.contract(r, m.n.fn)
			if err != nil {
				return nil, err
			}
			f, err := r.finish(Function{Name: absContractName(c, m.n), Position: at, Mathematical: true, PackageCalls: true}, entry)
			if err != nil {
				return nil, err
			}
			f.Dependencies = slices.Sorted(maps.Keys(r.deps))
			c.covers(m.field, f.Name)
			out = append(out, f)
		}
	}
	return out, nil
}

// absProofs generates every proof that the file needs, and refuses the file if one
// is missing (review finding F33).
func absProofs(c *feCheck, run func() *jumpRun) (out []Function, err error) {
	if absTypes(c).alike {
		return nil, unsupported(c.f.at(c.f.file.Pos()), "two interfaces with the same signatures and contracts of their own")
	}
	pairs, err := absPairs(c)
	if err != nil {
		return nil, err
	}
	made := map[absPair]bool{}
	for _, p := range pairs {
		a := absOf(run())
		f, err := a.generated(absProof{
			name: p.name(c), at: c.f.at(p.impl.spec.pos), recv: p.impl.fn.Recv,
			impl: absMethod{p.impl.fn.Type, p.impl.spec}, itf: absMethod{p.want.fn.Type, p.want.spec},
			depends: c.functionName(p.impl.fn),
		})
		if err != nil {
			return nil, err
		}
		f.Dependencies = append(f.Dependencies, absContractName(c, p.want))
		// It uses the contracts only, and does not promise to end.
		f.CycleRule = true
		out, made[p] = append(out, f), true
	}
	for _, p := range absTypes(c).proofs {
		at := c.f.at(p.member.Pos())
		if len(p.methods) != 0 || len(p.member.Aliases) != 0 {
			return nil, unsupported(at, "an implementation proof with a body")
		}
		own, err := absPairsOf(c, p.absNeed)
		if err != nil {
			return nil, err
		}
		for _, q := range own {
			c.covers(p.member, q.name(c))
		}
	}
	// Lowering may not have found a need that the calls before it did not see.
	again, err := absPairs(c)
	if err != nil {
		return nil, err
	}
	for _, p := range again {
		if !made[p] {
			return nil, unsupported(c.f.at(p.impl.spec.pos), "%s was not made", p.name(c))
		}
	}
	return out, nil
}
