// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// StmtTyping.scala plain and short assignment; PointsTo.scala pointsToData.
package implementation

import (
	"fmt"
	"strings"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/sourcebase"
)

// scopedPlainAssignmentLocalIn is composed at the single statement child-validity
// cache. Declared-vs-reused short identifiers are resolved by the same owner.
func (o *scopedLocalTypingOwner) scopedPlainAssignmentLocalIn(s *sourcebase.AttributeScope, n ast.PActualStatement) ([]sourcebase.Message, bool) {
	switch x := n.(type) {
	case *ast.PAssignment:
		mayInit := o.mayInit.MayInitIn(s, x)
		out := sourcebase.NoMessages()
		for _, e := range x.Right.Values() {
			out = scopedAppendMessages(out, o.typeSafety.isExpr.OutIn(s, e))
		}
		for _, e := range x.Left.Values() {
			out = scopedAppendMessages(out, o.typeSafety.isExpr.OutIn(s, e))
		}
		for _, e := range x.Left.Values() {
			out = scopedAppendMessages(out,sourceAssignmentPropertyMessages(e,o.sourceAssignmentPlaceResultIn(s,e)).values())
		}
        right:=st.ScopedSourceMapInvocationTypes(x.Right,func(e ast.PExpression)st.Type{return o.ExprTypeIn(s,e)})
        left:=st.ScopedSourceMapAssigneeTypes(x.Left,func(e ast.PAssignee)st.Type{return o.ExprTypeIn(s,e)})
        result:=o.assignability.SourceMultiResultIn(s,right,left,mayInit)
        label,failed:=result.ScopedSourceErrorText()
        messages:=sourceGhostEmptyMessages()
        if failed{messages=sourceGhostError(x,label,true)}
        return scopedAppendMessages(out,messages.values()),true
	case *ast.PShortVarDecl:
		mayInit := o.mayInit.MayInitIn(s, x)
		for i:=0;i<x.Left.Len();i++ {
            id:=x.Left.At(i)
            if !o.sourcePointsToDataIn(s,id){
				names := make([]string, x.Left.Len())
				for i, name := range x.Left.Values() {
					names[i] = name.String()
				}
				return sourceGhostError(x,"at least one assignee in Vector("+strings.Join(names,", ")+") points to a type",true).values(),true
			}
		}
		// The pinned statement rule intentionally does not require a new id.
		// EntityIn/IdTypeIn already select the defining or reused binding.
		out := sourcebase.NoMessages()
		for _, e := range x.Right.Values() {
			out = scopedAppendMessages(out, o.typeSafety.isExpr.OutIn(s, e))
		}
        right:=st.ScopedSourceMapInvocationTypes(x.Right,func(e ast.PExpression)st.Type{return o.ExprTypeIn(s,e)})
        left:=st.ScopedSourceMapUnknownIdTypes(x.Left,func(id ast.PUnkLikeId)st.Type{return o.IdTypeIn(s,id)})
        result:=o.assignability.SourceMultiResultIn(s,right,left,mayInit)
        label,failed:=result.ScopedSourceErrorText()
        messages:=sourceGhostEmptyMessages()
        if failed{messages=sourceGhostError(x,label,true)}
        return scopedAppendMessages(out,messages.values()),true
	default:
		return nil, false
	}
}

func (o *scopedLocalTypingOwner) scopedAssignmentExprTypesIn(s *sourcebase.AttributeScope, exprs []ast.PExpression) []st.Type {
	out := make([]st.Type, len(exprs))
	for i, e := range exprs {
		out[i] = o.ExprTypeIn(s, e)
	}
	return out
}


// Actual PointsTo.scala15–21 binary Property via lifted DataEntity
// match; each Boolean forall demand includes the original failure label.
func(o *scopedLocalTypingOwner)sourcePointsToDataIn(s *sourcebase.AttributeScope,id ast.PUnkLikeId)bool{
    _,data:=o.EntityIn(s,id).(st.DataEntity)
    var lifted ast.SourceAstOption[bool]
    if data{lifted=ast.NewSourceAstSome(true)}else{lifted=ast.NewSourceAstNone[bool]()}
    holds:=!lifted.IsEmpty()&&lifted.Get()
    return property.ScopedSourceFailedProp(func()string{
        return fmt.Sprintf("property error: got %v that is not use of a variable or constant",id)
    },!holds).Holds()
}
