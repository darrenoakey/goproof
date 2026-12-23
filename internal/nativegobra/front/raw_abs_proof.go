package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"maps"
	"math/big"
	"slices"
)

// The proof that Gobra generates when a type must implement an interface and no
// proof is written: under the interface's requires, a call of the method, and
// then the interface's ensures. So the method's requires must follow from the
// interface's, and the interface's ensures from the method's.

const absProofSite = "generated_implementation_proof:"

// absThis names the receiver of an interface in the interface's own contracts,
// where the checker writes it as the first argument of the interface's
// predicates. No source can mention it.
const absThis = "(this)"

// absBoxed is an interface value whose dynamic type is known. A predicate of
// the interface, applied to it, is the predicate of that type.
type absBoxed struct {
	typ   string // names the type, and determines preds
	preds map[string]*absPredicate
	value any
}

func (v absBoxed) key() string { return fmt.Sprintf("box %s %v", v.typ, v.value) }

// fresh forgets the dynamic type too: the variable has an interface type, and
// another value of it may have another one.
func (v absBoxed) fresh(r *jumpRun, name string, s jumpState) jumpState {
	return s.with(name, absAnyItf(r))
}

// unbox replaces a boxed receiver by what is in it, and the interface's
// predicate by the one of its type.
func (a *absRun) unbox(p *absPredicate, v any) (*absPredicate, any, bool) {
	box, ok := v.(absBoxed)
	if !ok {
		return p, v, true
	}
	own := box.preds[p.name]
	return own, box.value, own != nil
}

// absMethod is the signature and the contract of a method.
type absMethod struct {
	typ  *ast.FuncType
	spec *feSpec
}

// absProof is one method of one pair of a type and an interface. The checker
// has made sure that the signatures are the same.
type absProof struct {
	name      string
	at        token.Position // where the method's declaration starts, contract included
	recv      *ast.FieldList
	typ       string                   // names the type
	preds     map[string]*absPredicate // by the name of the interface's predicate
	impl, itf absMethod
	depends   string // the Function of the method, "" if it has no body
}

// generated lowers a proof. a must be a new run.
func (a *absRun) generated(p absProof) (Function, error) {
	f := Function{Name: p.name, Position: p.at, Mathematical: true}
	for _, m := range []absMethod{p.impl, p.itf} {
		if m.spec == nil {
			continue
		}
		if m.spec.pure || m.spec.atomic || m.spec.opensInv || m.spec.backend {
			return f, unsupported(p.at, "an implementation proof for a pure or an atomic method, or one with special clauses")
		}
	}
	// With a measure in the interface, the call must be shown to terminate.
	if p.itf.spec != nil && len(p.itf.spec.measures) != 0 {
		return f, unsupported(p.at, "an implementation proof for an interface method that must terminate")
	}
	// The proof is about contracts, so its failure needs no other body.
	f.PackageCalls, a.deps = true, map[string]bool{}
	if p.depends != "" {
		a.deps[p.depends] = true
	}

	s := jumpState{ints: map[string]sliceInt{}, bools: map[string]sliceBool{}}
	if a.lowering != nil {
		s = a.lowering.entry(a.jumpRun, s)
	}
	s, recv, self, err := a.arbitrary(s, p.recv, "receiver")
	if err != nil {
		return f, err
	}
	if len(self) != 1 {
		return f, unsupported(p.at, "a method without one receiver")
	}
	s, params, args, err := a.arbitrary(s, p.impl.typ.Params, "parameter")
	if err != nil {
		return f, err
	}
	s, outs, results, err := a.arbitrary(s, p.impl.typ.Results, "result")
	if err != nil {
		return f, err
	}
	itfParams, err := a.fieldNames(p.itf.typ.Params, "parameter")
	if err != nil {
		return f, err
	}
	itfOuts, err := a.fieldNames(p.itf.typ.Results, "result")
	if err != nil {
		return f, err
	}
	if len(itfParams) != len(params) || len(itfOuts) != len(outs) {
		return f, unsupported(p.at, "an implementation with another signature")
	}

	// The two views of one state: names of the interface, names of the method.
	outside := func(s jumpState, withResults bool) jumpState {
		s = absBind(s, itfParams, args)
		s = s.with(absThis, absBoxed{typ: p.typ, preds: p.preds, value: self[0]})
		if withResults {
			s = absAdd(s, itfOuts, results)
		}
		return s
	}
	inside := func(s jumpState, withResults bool) jumpState {
		s = absAdd(absBind(s, recv, self), params, args)
		if withResults {
			s = absAdd(s, outs, results)
		}
		return s
	}

	s = outside(s, false)
	a.entry = s
	s, ok := a.contract("interface requires", p.itf.spec, "requires", s, false, "contract_not_well_formed")
	start := s
	if ok {
		s, ok = a.contract("method requires", p.impl.spec, "requires", inside(start, false), true, "precondition_error")
	}
	if ok {
		// old in the method's ensures is the state before the call, which is
		// also where the proof starts. Only the names differ.
		a.entry = inside(start, false)
		s, ok = a.contract("method ensures", p.impl.spec, "ensures", inside(s, true), false, "contract_not_well_formed")
	}
	if ok {
		a.entry = outside(start, false)
		a.contract("interface ensures", p.itf.spec, "ensures", outside(s, true), true, "postcondition_error")
	}
	for i := range a.points {
		a.points[i].Position = p.at
	}
	f.Dependencies = slices.Sorted(maps.Keys(a.deps))
	return a.finish(f, start)
}

// arbitrary gives each field an arbitrary value. The names are those of the
// fields; one without a name gets one that no source can mention.
func (a *absRun) arbitrary(s jumpState, list *ast.FieldList, unnamed string) (jumpState, []string, []any, error) {
	fields, err := a.fields(list, jumpScope{}, unnamed)
	if err != nil {
		return s, nil, nil, err
	}
	var names []string
	var values []any
	for _, f := range fields {
		one := absBind(s, nil, nil)
		own := false
		if a.lowering != nil {
			one, own = a.lowering.fresh(a.jumpRun, f.name, f.typ, one)
		}
		switch {
		case own:
		case identNamed(f.typ, "int"), identNamed(f.typ, "bool"):
			one = a.unknown(absBind(s, nil, nil), f.name, f.typ.(*ast.Ident).Name)
		default:
			return s, nil, nil, a.fail(f.typ.Pos(), "a %s of an unsupported type", unnamed)
		}
		var v any
		if n, ok := one.ints[f.name]; ok {
			v = n
		} else if b, ok := one.bools[f.name]; ok {
			v = b
		} else if x, ok := one.values[f.name]; ok {
			v = x
		}
		if v == nil {
			return s, nil, nil, a.fail(f.typ.Pos(), "a %s without a value", unnamed)
		}
		s = s.after(one)
		names, values = append(names, f.name), append(values, v)
	}
	return s, names, values, nil
}

func (a *absRun) fieldNames(list *ast.FieldList, unnamed string) ([]string, error) {
	fields, err := a.fields(list, jumpScope{}, unnamed)
	names := make([]string, len(fields))
	for i, f := range fields {
		names[i] = f.name
	}
	return names, err
}

// absBind is s with these variables only. A parameter "" or "_" has no name.
func absBind(s jumpState, names []string, values []any) jumpState {
	s.ints, s.bools, s.values = map[string]sliceInt{}, map[string]sliceBool{}, nil
	return absAdd(s, names, values)
}

func absAdd(s jumpState, names []string, values []any) jumpState {
	for i, name := range names {
		if name != "" && name != "_" {
			s = s.with(name, values[i])
		}
	}
	return s
}

// contract inhales the clauses of one kind, or exhales them if out. They are one
// conjunction: with out, all values are read in s, also those of a clause that
// comes after the one that gives the permission away.
func (a *absRun) contract(name string, spec *feSpec, kind string, s jumpState, out bool, site string) (jumpState, bool) {
	if spec == nil {
		return s, a.err == nil
	}
	a.site = absProofSite + site
	b := a.logic()
	w := &absWalk{absRun: a, pred: name, snap: b.Fresh("snapshot", absSnapshot), scale: b.Rat(big.NewRat(1, 1)),
		out: out, before: s, goes: a.site}
	for _, q := range spec.clauses {
		if q.kind != kind && q.kind != "preserves" {
			continue
		}
		var ok bool
		if s, ok = w.walk(q.expr, s, sliceTrue); !ok {
			return s, false
		}
	}
	return s, a.err == nil
}
