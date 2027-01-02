// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/typeless/CriticalEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
package typeless

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// CriticalEncoding encodes critical regions `critical inv (body)`, which temporarily open the invariant `inv`
// around `body`:
//
//	assert Invariant(inv)             // inv must be a (duplicable) invariant
//	assert !(inv in openInvs)         // inv must not be open already (no re-entrancy)
//	openInvs := openInvs union {inv}
//	inhale acc(inv())
//	body
//	openInvs := openInvs setminus {inv}
//	exhale acc(inv())                 // the invariant must be restored at the end of the region
//
// `openInvs` is the per-member set of currently open invariants. It is declared and initialized
// by the desugarer, which also preserves its value across loops (see in.Critical).
type CriticalEncoding struct {
	combinators.Encoding
}

// NewCriticalEncoding creates a CriticalEncoding.
func NewCriticalEncoding() *CriticalEncoding {
	e := &CriticalEncoding{}
	e.Encoding = &combinators.EncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

var _ combinators.Encoding = (*CriticalEncoding)(nil)

// Statement is override def statement.
func (e *CriticalEncoding) Statement(leafCtx combinators.Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	return func(s in.Stmt) (util.CodeWriter[vpr.Stmt], bool) {
		n, ok := s.(*in.Critical)
		if !ok {
			return util.CodeWriter[vpr.Stmt]{}, false
		}

		ctx := any(leafCtx).(context.Context)

		invSrc := n.Inv.GetInfo()
		isInvSrc := n.InvIsInv.GetInfo()
		isOpenSrc := annotatedInfo(invSrc, reporting.InvariantMightBeOpenAnnotation{})
		notRestoredSrc := annotatedInfo(invSrc, reporting.InvariantNotRestoredAnnotation{})
		predT := in.NewPredT([]in.Type{}, theory.Exclusive)

		invAccess := func(src reporting.ParserInfo) in.Assertion {
			return in.NewAccess(
				in.NewAccessiblePredExpr(in.NewPredExprInstance(n.Inv, []in.Expr{}, src)),
				in.NewFullPerm(src),
				src,
			)
		}

		isInv := in.NewAssert(in.NewExprAssertion(n.InvIsInv, isInvSrc), isInvSrc)
		checkNotOpen := in.NewAssert(
			in.NewExprAssertion(in.NewNegation(in.NewContains(n.Inv, n.OpenInvs, isOpenSrc), isOpenSrc), isOpenSrc),
			isOpenSrc,
		)
		markOpen := in.NewSingleAss(
			in.NewAssigneeVar(n.OpenInvs),
			in.NewUnion(n.OpenInvs, in.NewSetLit(predT, []in.Expr{n.Inv}, invSrc), predT, invSrc),
			invSrc,
		)
		inhaleInv := in.NewInhale(invAccess(invSrc), invSrc)
		markClosed := in.NewSingleAss(
			in.NewAssigneeVar(n.OpenInvs),
			in.NewSetMinus(n.OpenInvs, in.NewSetLit(predT, []in.Expr{n.Inv}, invSrc), predT, invSrc),
			invSrc,
		)
		exhaleInv := in.NewExhale(invAccess(notRestoredSrc), notRestoredSrc)

		return ctx.Statement(in.NewSeqn(
			[]in.Stmt{isInv, checkNotOpen, markOpen, inhaleInv, n.Body, markClosed, exhaleInv},
			n.Info,
		)), true
	}
}

// annotatedInfo is private def annotated.
func annotatedInfo(info reporting.ParserInfo, annotation reporting.Annotation) reporting.ParserInfo {
	if s, ok := info.(*reporting.ParserSingle); ok {
		return s.CreateAnnotatedInfo(annotation)
	}
	return info
}
