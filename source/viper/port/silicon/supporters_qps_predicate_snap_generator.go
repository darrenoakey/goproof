// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/qps/PredicateSnapGenerator.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// PredicateSnapGenerator is class PredicateSnapGenerator(symbolConverter, snapshotSupporter)
// extends StatefulComponent.
type PredicateSnapGenerator struct {
 sourceSnap *sourcePredicateSnapOwner
	rt.SelfHolder
	symbolConverter   SymbolConverter
	snapshotSupporter SnapshotSupporter
	snapMap           rt.Map[string, Sort]
	formalVarMap      rt.Map[string, []*Var]
}

func NewPredicateSnapGenerator(symbolConverter SymbolConverter, snapshotSupporter SnapshotSupporter) *PredicateSnapGenerator {
	x := &PredicateSnapGenerator{symbolConverter: symbolConverter, snapshotSupporter: snapshotSupporter}
	x.InitSelf(x)
	x.snapMap = rt.EmptyMap[string, Sort]()
	x.formalVarMap = rt.EmptyMap[string, []*Var]()
	return x
}

func (x *PredicateSnapGenerator) SnapMap() rt.Map[string, Sort]        { x.requireOrdinarySnapOwner();return x.snapMap }
func (x *PredicateSnapGenerator) FormalVarMap() rt.Map[string, []*Var] { x.requireOrdinarySnapOwner();return x.formalVarMap }

func (x *PredicateSnapGenerator) SetSnapMap(v rt.Map[string, Sort]) { x.requireOrdinarySnapOwner();x.snapMap = v }
func (x *PredicateSnapGenerator) SetFormalVarMap(v rt.Map[string, []*Var]) {
 x.requireOrdinarySnapOwner()
	x.formalVarMap = v
}

func (x *PredicateSnapGenerator) Setup(program *silver.Program) {
 x.requireOrdinarySnapOwner()
	program.VisitOpt(func(n silver.Node) bool {
		if pa, ok := n.(*silver.PredicateAccess); ok {
			predname := pa.PredicateName()
			predicate := program.FindPredicate(predname)
			var sort Sort
			if body, ok := predicate.Body().Unpack(); ok {
				t := x.snapshotSupporter.OptimalSnapshotSort(body, program)
				sort = t.F1
			} else {
				sort = Snap
			}
			var formalArgs []*Var
			for _, formalArg := range predicate.FormalArgs() {
				formalArgs = append(formalArgs, VarObj.Apply(rt.T3[Identifier, Sort, bool](IdentifierObj.Apply(rt.As[*silver.LocalVarDecl](formalArg).Name()), x.symbolConverter.ToSort(formalArg.Typ()), false)))
			}
			x.formalVarMap = x.formalVarMap.Updated(predname, formalArgs)
			x.snapMap = x.snapMap.Updated(predname, sort)
		}
		return true
	})
}

func (x *PredicateSnapGenerator) GetSnap(predicate *silver.Predicate) rt.Tuple2[Sort, bool] {
 x.requireOrdinarySnapOwner()
	if x.snapMap.Contains(predicate.Name()) {
		return rt.T2[Sort, bool](x.snapMap.Apply(predicate.Name()), true)
	}
	return rt.T2[Sort, bool](Snap, false)
}

/* Lifecycle */

func (x *PredicateSnapGenerator) Start() {}

func (x *PredicateSnapGenerator) Reset() {
 x.requireOrdinarySnapOwner()
	x.snapMap = rt.EmptyMap[string, Sort]()
	x.formalVarMap = rt.EmptyMap[string, []*Var]()
}

func (x *PredicateSnapGenerator) Stop() {}
