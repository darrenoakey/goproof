// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/LetSupporter.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type LetSupportRules interface {
	SymbolicExecutionRules
	Is_LetSupportRules()
	Handle(s *State, e silver.Exp, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos, Q func(*State, Store, silver.Exp, Verifier) VerificationResult) VerificationResult
	Handle2(s *State, let *silver.Let, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos, Q func(*State, Store, silver.Exp, Verifier) VerificationResult) VerificationResult
}

type LetSupporterT struct {
	SymbolicExecutionRulesBase
}

var LetSupporter = newLetSupporterT()

func newLetSupporterT() *LetSupporterT {
	x := &LetSupporterT{}
	x.InitSelf(x)
	return x
}

func (*LetSupporterT) Is_LetSupportRules() {}

func (l *LetSupporterT) Handle(s *State, e silver.Exp, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos, Q func(*State, Store, silver.Exp, Verifier) VerificationResult) VerificationResult {
	switch x := e.(type) {
	case *silver.Let:
		return l.handle(s, nil, x, pve, v, analysisInfos, Q)
	default:
		return Q(s, StoreObj.Apply(), e, v)
	}
}

func (l *LetSupporterT) Handle2(s *State, let *silver.Let, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos, Q func(*State, Store, silver.Exp, Verifier) VerificationResult) VerificationResult {
	return l.handle(s, nil, let, pve, v, analysisInfos, Q)
}

// handle is the private overload of Scala's letSupporter.handle. Its type
// parameter E is always instantiated with ast.Exp (silver.Exp) by Handle and
// Handle2, so it is written without type parameters here.
func (l *LetSupporterT) handle(s *State,
	bindings []rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]],
	let *silver.Let,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Store, silver.Exp, Verifier) VerificationResult) VerificationResult {

	x := let.Variable()
	exp := let.Exp()
	body := let.Body()

	return Evaluator.Eval(s, exp, pve, v, analysisInfos, func(s1 *State, t Term, expNew rt.Option[silver.Exp], v1 Verifier) VerificationResult {
		bindings1 := rt.Append(bindings, rt.T2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]](x.LocalVar(), rt.T2(t, expNew)))
		s2 := s1.Copy(func(c *StateFields) {
			c.g = s1.G().Plus(rt.T2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]](x.LocalVar(), rt.T2(t, expNew)))
		})
		switch nestedLet := body.(type) {
		case *silver.Let:
			return l.handle(s2, bindings1, nestedLet, pve, v1, analysisInfos, Q)
		default:
			return Q(s2, StoreObj.Apply7(bindings1), body, v1)
		}
	})
}
