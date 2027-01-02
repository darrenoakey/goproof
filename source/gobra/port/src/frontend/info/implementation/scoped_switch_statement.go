// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// StmtTyping.scala, ordinary expression/type switch local rules.
package implementation

import (
    "gobra-direct/frontend/info/implementation/property"
	"fmt"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
)

func (o *scopedLocalTypingOwner) scopedSwitchStatementLocalIn(s *sourcebase.AttributeScope, n ast.PActualStatement) ([]sourcebase.Message, bool) {
	switch x := n.(type) {
	case *ast.PExprSwitchStmt:
		out := sourceGhostError(x,"found more than one default case",x.Dflt.Len()>1).values()
		out = scopedAppendMessages(out, o.typeSafety.isExpr.OutIn(s, x.Exp))
		t := o.ExprTypeIn(s, x.Exp)
        // Original comparableType.errors receives t exactly once;
        // no extra Single before the actual property extractor.
        holds:=o.complexTypes.sourceComparableCheckIn(s,t)
        comparable:=property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: got %v that is not comparable",t)},!holds)
        return scopedAppendMessages(out,sourceAssignmentPropertyMessages(x,comparable).values()),true
	case *ast.PTypeSwitchStmt:
		first := sourceGhostError(x,"found more than one default case",x.Dflt.Len()>1).values()
		first = scopedAppendMessages(first, o.typeSafety.isExpr.OutIn(s, x.Exp))
		et := o.ExprTypeIn(s, x.Exp)
		_, isInterface := o.underlying.UnderlyingTypeIn(s, et).(*st.InterfaceT)
		first = scopedAppendMessages(first, sourceGhostError(x,fmt.Sprintf("type error: got %v but expected underlying interface type",et),!isInterface).values())

		// Scala eagerly computes latterChecks even when firstChecks wins.
        expTyp:=o.ambiguity.ExprOrTypeTypeIn(s,x.Exp)
        // Actual first strict cases.flatMap(_.left) before any
        // subsequent implements/typeSymbType or invalid-case callback.
        var entries []ast.PExpressionOrType
        for i:=0;i<x.Cases.Len();i++{
            c:=x.Cases.At(i)
            if c==nil{panic(scopedReceiverCollectionUnavailable{stage:"actual type switch case Vector"})}
            for j:=0;j<c.Left.Len();j++{entries=append(entries,c.Left.At(j))}
        }
        flattened:=ast.NewSourceTypeSwitchCaseLeftVectorFromBuilderResult(entries)
        builder:=newSourceGhostMessagesBuilder()
        for i:=0;i<flattened.Len();i++{
            entry:=flattened.At(i)
            switch e:=entry.(type){
            case ast.PType:
                result:=o.implements.SourceResultIn(s,o.SymbTypeIn(s,e),expTyp)
                label,failed:=result.ScopedSourceReasonText(func()string{
                    return fmt.Sprintf("impossible type switch case: %v (type %v) cannot have dynamic type %v",x.Exp,expTyp,e)
                })
                builder.addAll(sourceGhostError(e,label,failed))
            case ast.PExpression:
                _,isNil:=e.(*ast.PNilLit)
                builder.addAll(sourceGhostError(e,fmt.Sprintf("%v is not valid in type switch clauses",e),!isNil))
            default:panic(fmt.Sprintf("unmatched type switch clause %T",entry))
            }
        }
        latter:=builder.result().values()
		if len(first) != 0 {
			return first, true
		}
		return latter, true
	default:
		return nil, false
	}
}
