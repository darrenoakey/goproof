// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/tuples/TuplesImpl.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Dependencies:
//   - gobra-direct/viper/silver (flat): NewTypeVar, NewDomainType, DomainTypeObj.Apply (Scala DomainType(domain, map)),
//     NewDomainFunc, DomainFuncAppObj.Apply (Scala DomainFuncApp(func, args, map)), NewDomain, NewNamedDomainAxiom,
//     NewForall, NewTrigger, NewEqCmp, NewLocalVarDecl, LocalVarDecl.LocalVar, Exp.Typ, Domain.TypVars,
//     DomainType.TypVarsMap.
//   - gobra-direct/viper/silicon: Ast.BigAnd, the Scala viper.silicon.utils.ast.BigAnd.
//   - gobra-direct/viper/rt: Map, MapOf, Zip, Up, None, As, NewNoSuchElementException.
//   - gobra-direct/translator/names: TupleDomain.
package tuples

import (
	"fmt"
	"slices"

	"gobra-direct/translator/names"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silicon"
	vpr "gobra-direct/viper/silver"
)

// Scala default arguments (NoPosition, NoInfo, NoTrafos).
var (
	np = vpr.NoPosition
	ni = vpr.NoInfo
	nt = vpr.NoTrafos
)

// getterKey is the Scala key (index, arity).
type getterKey struct{ index, arity int }

// One immutable cell of TuplesImpl._generatedDomains.
type tupleDomainCons struct {
    head *vpr.Domain
    tail *tupleDomainCons
}

// TuplesImpl mirrors class TuplesImpl.
type TuplesImpl struct {
    sourceDomain bool
	// generatedDomains is the actual newest-first source List.
	generatedDomains *tupleDomainCons
	domains          map[int]*vpr.Domain
	constructors     map[int]*vpr.DomainFunc
	getters          map[getterKey]*vpr.DomainFunc
}

func NewScopedSourceTuplesImpl()*TuplesImpl{p:=NewTuplesImpl();p.sourceDomain=true;return p}
func NewTuplesImpl() *TuplesImpl {
	return &TuplesImpl{
		domains:      map[int]*vpr.Domain{},
		constructors: map[int]*vpr.DomainFunc{},
		getters:      map[getterKey]*vpr.DomainFunc{},
	}
}

// Finalize finalizes translation. `addMemberFn` is called with any member that is part of the encoding.
func (t *TuplesImpl) Finalize(addMemberFn func(vpr.Member)) {
	for cell:=t.generatedDomains;cell!=nil;cell=cell.tail {
		addMemberFn(cell.head)
	}
}

func (t *TuplesImpl) Typ(args []vpr.Type) *vpr.DomainType {
	return vpr.DomainTypeObj.Apply(t.Domain(len(args)), t.TypeVarMap(args))
}

func (t *TuplesImpl) Create(args []vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	// Scala receives an immutable Vector and evaluates tuple(arity) before mapping its types.
	args = slices.Clone(args)
	constructor := t.Tuple(len(args))
	types := make([]vpr.Type, len(args))
	for i, arg := range args {
		types[i] = arg.Typ()
	}
	return vpr.DomainFuncAppObj.Apply(constructor, args, t.TypeVarMap(types), pos, info, errT)
}

func (t *TuplesImpl) Get(arg vpr.Exp, index int, arity int, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	return vpr.DomainFuncAppObj.Apply(t.Getter(index, arity), []vpr.Exp{arg}, rt.As[*vpr.DomainType](arg.Typ()).TypVarsMap(), pos, info, errT)
}

func (t *TuplesImpl) Tuple(arity int) *vpr.DomainFunc {
	if _, ok := t.constructors[arity]; !ok {
		t.addNTuplesDomain(arity)
	}
	return t.constructors[arity]
}

func (t *TuplesImpl) Getter(index int, arity int) *vpr.DomainFunc {
	key := getterKey{index, arity}
	if _, ok := t.getters[key]; !ok {
		t.addNTuplesDomain(arity)
	}
	getter, ok := t.getters[key]
	if !ok {
		panic(rt.NewNoSuchElementException(fmt.Sprintf("key not found: (%d,%d)", index, arity)))
	}
	return getter
}

func (t *TuplesImpl) Domain(arity int) *vpr.Domain {
	if _, ok := t.domains[arity]; !ok {
		t.addNTuplesDomain(arity)
	}
	return t.domains[arity]
}

func (t *TuplesImpl) TypeVarMap(ts []vpr.Type) rt.Map[*vpr.TypeVar, vpr.Type] {
	return rt.MapOf(rt.Zip(t.Domain(len(ts)).TypVars(), ts)...)
}

// GeneratedDomains returns the generated domains, newest first.
func (t *TuplesImpl) GeneratedDomains() []*vpr.Domain {
	res := []*vpr.Domain{}
	for cell:=t.generatedDomains;cell!=nil;cell=cell.tail {
		res = append(res, cell.head)
	}
	return res
}

func (t *TuplesImpl) addNTuplesDomain(arity int) {
    if t.sourceDomain{t.addSourceNTuplesDomain(arity);return}
	domainName := fmt.Sprintf("%s%d", names.TupleDomain, arity)

	typeVars := make([]*vpr.TypeVar, arity)
	decls := make([]*vpr.LocalVarDecl, arity)
	vars := make([]vpr.Exp, arity)
	for ix := 0; ix < arity; ix++ {
		typeVars[ix] = vpr.NewTypeVar(fmt.Sprintf("T%d", ix))
		decls[ix] = vpr.NewLocalVarDecl(fmt.Sprintf("t%d", ix), typeVars[ix], np, ni, nt)
		vars[ix] = decls[ix].LocalVar()
	}
	typVarMap := rt.MapOf(rt.Zip(typeVars, rt.Up[vpr.Type](typeVars))...)

	domainTyp := vpr.NewDomainType(domainName, typVarMap, typeVars)
	domainDecl := vpr.NewLocalVarDecl("p", domainTyp, np, ni, nt)
	domainVar := domainDecl.LocalVar()

	tupleFunc := vpr.NewDomainFunc(fmt.Sprintf("tuple%d", arity), rt.Up[vpr.AnyLocalVarDecl](decls), domainTyp, false, rt.None[string](), np, ni, domainName, nt)
	getFuncs := make([]*vpr.DomainFunc, arity)
	for ix := range getFuncs {
		getFuncs[ix] = vpr.NewDomainFunc(fmt.Sprintf("get%dof%d", ix, arity), []vpr.AnyLocalVarDecl{domainDecl}, typeVars[ix], false, rt.None[string](), np, ni, domainName, nt)
	}

	getOverTupleAxiom := func() vpr.DomainAxiom {
		nTupleApp := vpr.DomainFuncAppObj.Apply(tupleFunc, vars, typVarMap, np, ni, nt)
		eqs := make([]vpr.Exp, arity)
		for ix := range eqs {
			eqs[ix] = vpr.NewEqCmp(
				vpr.DomainFuncAppObj.Apply(getFuncs[ix], []vpr.Exp{nTupleApp}, typVarMap, np, ni, nt),
				vars[ix],
				np, ni, nt,
			)
		}

		return vpr.NewNamedDomainAxiom(
			fmt.Sprintf("getter_over_tuple%d", arity),
			vpr.NewForall(
				decls,
				[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{nTupleApp}, np, ni, nt)},
				silicon.Ast.BigAnd(eqs),
				np, ni, nt,
			),
			np, ni, domainName, nt,
		)
	}

	tupleOverGetAxiom := func() vpr.DomainAxiom {
		nGetApp := make([]vpr.Exp, arity)
		triggers := make([]*vpr.Trigger, arity)
		for ix, f := range getFuncs {
			nGetApp[ix] = vpr.DomainFuncAppObj.Apply(f, []vpr.Exp{domainVar}, typVarMap, np, ni, nt)
			triggers[ix] = vpr.NewTrigger([]vpr.Exp{nGetApp[ix]}, np, ni, nt)
		}

		return vpr.NewNamedDomainAxiom(
			fmt.Sprintf("tuple%d_over_getter", arity),
			vpr.NewForall(
				[]*vpr.LocalVarDecl{domainDecl},
				triggers,
				vpr.NewEqCmp(
					vpr.DomainFuncAppObj.Apply(tupleFunc, nGetApp, typVarMap, np, ni, nt),
					domainVar,
					np, ni, nt,
				),
				np, ni, nt,
			),
			np, ni, domainName, nt,
		)
	}

	// there are not quantified variables for tuples of 0 arity. Thus, do not generate any axioms in this case:
	axioms := []vpr.DomainAxiom{}
	if arity != 0 {
		axioms = append(axioms, getOverTupleAxiom(), tupleOverGetAxiom())
	}
	domain := vpr.NewDomain(
		domainName,
		append([]*vpr.DomainFunc{tupleFunc}, getFuncs...),
		axioms,
		typeVars,
		rt.None[rt.Map[string, string]](),
		np, ni, nt,
	)

	t.domains[arity] = domain
	t.constructors[arity] = tupleFunc
	for ix, f := range getFuncs {
		t.getters[getterKey{ix, arity}] = f
	}

	t.generatedDomains = &tupleDomainCons{head:domain,tail:t.generatedDomains}
}
