// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Silicon src/main/scala/rules/PermissionSupporter.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// PermissionSupporterT is the object permissionSupporter.
type PermissionSupporterT struct {
	SymbolicExecutionRulesBase
}

var PermissionSupporter = newPermissionSupporterT()

func newPermissionSupporterT() *PermissionSupporterT {
	x := &PermissionSupporterT{}
	x.InitSelf(x)
	return x
}

func (p *PermissionSupporterT) AssertNotNegative(s *State, tPerm Term, ePerm silver.Exp, ePermNew rt.Option[silver.Exp], pve silver.PartialVerificationError,
	v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	if k, ok := tPerm.(*Var); ok && s.ConstrainableARPs().Contains(k) {
		return Q(s, v)
	}
	termToAssert := Perms.IsNonNegative(tPerm)
	debugExp := ePermNew.Map(func(ep silver.Exp) silver.Exp {
		return Perms.IsNonNegative2(ep, ep.Pos(), ep.Info(), ep.ErrT())
	})
	return v.Decider().Assert(termToAssert, analysisInfos, func(ok bool) VerificationResult {
		if ok {
			return Q(s, v)
		}
		failure := p.Self().(SymbolicExecutionRules).CreateFailure5(pve.DueTo(silver.NewNegativePermission(ePerm)), v, s, termToAssert, debugExp)
		p.Self().(SymbolicExecutionRules).RecordFailedAssertion(s, v, termToAssert, debugExp, debugExp, analysisInfos)
		if s.RetryLevel() == 0 && v.ReportFurtherErrors() {
			return failure.Combine(func() VerificationResult { return Q(s, v) }, false)
		}
		return failure
	})
}

func (p *PermissionSupporterT) AssertPositive(s *State, tPerm Term, ePerm silver.Exp, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	if k, ok := tPerm.(*Var); ok && s.ConstrainableARPs().Contains(k) {
		return Q(s, v)
	}
	termToAssert := Perms.IsPositive(tPerm)
	debugExp := rt.None[silver.Exp]()
	if p.DebugOn() {
		debugExp = rt.Some(Perms.IsPositive2(ePerm, silver.NoPosition, silver.NoInfo, silver.NoTrafos))
	}
	return v.Decider().Assert(termToAssert, analysisInfos, func(ok bool) VerificationResult {
		if ok {
			return Q(s, v)
		}
		failure := p.Self().(SymbolicExecutionRules).CreateFailure5(pve.DueTo(silver.NewNonPositivePermission(ePerm)), v, s, termToAssert, debugExp)
		p.Self().(SymbolicExecutionRules).RecordFailedAssertion(s, v, termToAssert, debugExp, debugExp, analysisInfos)
		if s.RetryLevel() == 0 && v.ReportFurtherErrors() {
			return failure.Combine(func() VerificationResult { return Q(s, v) }, false)
		}
		return failure
	})
}
