// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/ConsumptionResult.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type ConsumptionResult interface {
	Is_ConsumptionResult()
	IsComplete() bool
	OrOr(other func() ConsumptionResult) ConsumptionResult
}

// Complete is the private case class Complete().
type Complete struct {
	_ byte
}

func NewComplete() *Complete { return &Complete{} }

func (*Complete) Is_ConsumptionResult()                                   {}
func (*Complete) IsComplete() bool                                        { return true }
func (x *Complete) OrOr(other func() ConsumptionResult) ConsumptionResult { return x }
func (*Complete) ProductPrefix() string                                   { return "Complete" }
func (*Complete) ProductElements() []any                                  { return nil }

// Incomplete is the private case class Incomplete(permsNeeded, permsNeededExp).
type Incomplete struct {
	permsNeeded    Term
	permsNeededExp rt.Option[silver.Exp]
}

func NewIncomplete(permsNeeded Term, permsNeededExp rt.Option[silver.Exp]) *Incomplete {
	return &Incomplete{permsNeeded: permsNeeded, permsNeededExp: permsNeededExp}
}

func (*Incomplete) Is_ConsumptionResult() {}
func (x *Incomplete) PermsNeeded() Term   { return x.permsNeeded }
func (x *Incomplete) PermsNeededExp() rt.Option[silver.Exp] {
	return x.permsNeededExp
}
func (*Incomplete) IsComplete() bool { return false }
func (x *Incomplete) OrOr(other func() ConsumptionResult) ConsumptionResult {
	return other()
}
func (*Incomplete) ProductPrefix() string { return "Incomplete" }
func (x *Incomplete) ProductElements() []any {
	return []any{x.permsNeeded, x.permsNeededExp}
}

// ConsumptionResultObjT is the companion object ConsumptionResult.
type ConsumptionResultObjT struct{ _ byte }

var ConsumptionResultObj = &ConsumptionResultObjT{}

func (*ConsumptionResultObjT) Apply(term Term, exp rt.Option[silver.Exp], qvars []*Var, v Verifier, timeout int, analysisInfos AnalysisInfos) ConsumptionResult {
	var toCheck Term
	if len(qvars) == 0 {
		toCheck = Perms.IsNonPositive(term)
	} else {
		toCheck = Forall.Apply10(qvars, Perms.IsNonPositive(term), []*Trigger{})
	}
	if v.Decider().Check(toCheck, timeout, analysisInfos) {
		return NewComplete()
	}
	return NewIncomplete(term, exp)
}
