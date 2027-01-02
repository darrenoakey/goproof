// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.
//
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// StmtTyping.scala PForStmt, GhostMiscTyping.scala PLoopSpec,
// and TerminationTyping.scala measure validity and guaranteed termination.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/sourcebase"
)

// scopedOrdinaryForLocalIn plugs into the partial edge of newScopedStmtWellDef.
func (o *scopedLocalTypingOwner) scopedOrdinaryForLocalIn(s *sourcebase.AttributeScope, n ast.PActualStatement) ([]sourcebase.Message, bool) {
	x, ok := n.(*ast.PForStmt)
	if !ok {
		return nil, false
	}
	termination := sourcebase.NoMessages()
	if o.def.EnclosingGhostIn(s, x) {
		var measures []ast.PTerminationMeasure
		if x.Spec.TerminationMeasure.IsDefined() {
			measures = []ast.PTerminationMeasure{x.Spec.TerminationMeasure.Get()}
		}
        // Actual Option.toVector produces canonical empty or a fresh
        // singleton source Vector before guaranteedTerminationErrors.
        vector:=ast.NewSourceFunctionSpecMeasuresVectorFromBuilderResult(measures)
		termination = scopedGuaranteedTermination(x, vector, "Loops occurring in ghost context must terminate")
	}
	out := o.typeSafety.isExpr.OutIn(s, x.Cond)
	out = scopedAppendMessages(out, o.scopedGhostStmtComparableIn(s, x, o.ExprTypeIn(s, x.Cond), st.BooleanT))
	return scopedAppendMessages(out, termination), true
}

// scopedLoopSpecLocalIn is the PLoopSpec local arm. The outer specification
// attribute owns child validity. Returning false does not make other specs valid.
func (o *scopedLocalTypingOwner) scopedLoopSpecLocalIn(s *sourcebase.AttributeScope, n ast.PSpecification) ([]sourcebase.Message, bool) {
	x, ok := n.(*ast.PLoopSpec)
	if !ok {
		return nil, false
	}
	out := sourcebase.NoMessages()
	for _, invariant := range x.Invariants.Values() {
		out = scopedAppendMessages(out, o.AssignableToSpecIn(s, invariant))
	}
    // Actual Option.toVector and independent Option.exists demand.
    var selected []ast.PTerminationMeasure
    if x.TerminationMeasure.IsDefined(){selected=append(selected,x.TerminationMeasure.Get())}
    measures:=ast.NewSourceFunctionSpecMeasuresVectorFromBuilderResult(selected)
    for _,m:=range measures.Values(){out=scopedAppendMessages(out,o.scopedSpecTerminationMeasureIn(s,m))}
    conditional:=x.TerminationMeasure.IsDefined()&&scopedMeasureConditional(x.TerminationMeasure.Get())
    out=scopedAppendMessages(out,sourceGhostError(x,"Termination measures of loops cannot be conditional.",conditional).values())
	return out, true
}

func (o *scopedLocalTypingOwner) scopedSpecTerminationMeasureIn(s *sourcebase.AttributeScope, m ast.PTerminationMeasure) []sourcebase.Message {
	out := sourcebase.NoMessages()
	var cond ast.SourceAstOption[ast.PExpression]
	switch x := m.(type) {
	case *ast.PTupleTerminationMeasure:
        // Source case extractor captures both fields before either map.
        tuple:=x.Tuple
        cond=x.Cond
		for _, p := range tuple.Values() {
			t := o.ExprTypeIn(s, p)
            // One actual outer unary comparableType Property, not a
            // redundant Single then a second Property and label.
            comparable:=property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: got %v that is not comparable",t)},!o.complexTypes.sourceComparableCheckIn(s,t))
            out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(p,comparable).values())
			out = scopedAppendMessages(out, o.IsWeaklyPureExprIn(s, p))
		}
	case *ast.PWildcardMeasure:
		cond = x.Cond
	default:
		panic(fmt.Sprintf("unmatched termination measure %T", m))
	}
    // cond.toVector before callback; each selected argument is captured
    // once and used for both strict diagnostics.
    var selected []ast.PExpression
    if cond.IsDefined(){selected=append(selected,cond.Get())}
    vector:=ast.NewSourceMeasureTupleVectorFromMapped(selected)
    for _,p:=range vector.Values(){
        out=scopedAppendMessages(out,o.AssignableToSpecIn(s,p))
        out=scopedAppendMessages(out,o.IsPureExprIn(s,p))
    }
	return out
}

