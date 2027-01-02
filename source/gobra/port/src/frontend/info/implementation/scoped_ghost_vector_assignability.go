// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostAssignability.scala28–30,78–159. Exact retained Vector input
// general source assignment; no arbitrary native slice or unsupported
// JVM varargs ArraySeq representation is promoted.
package implementation

import (
    "fmt"
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    "gobra-direct/frontend/info/implementation/property"
    gs "gobra-direct/frontend/info/implementation/typing/ghost/separation"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

// Private selected input views: retained AST assignee/identifier/
// parameter Vector or retained source GhostType Boolean Vector.
type sourceGhostLeftVector[L any] interface{Len()int;At(int)L}

func scopedSourceGhostAssignTo[L any](s *sourcebase.AttributeScope,typing sourcebase.ScopedEval[ast.PExpression,gs.GhostType],message func(*sourcebase.AttributeScope,bool,L)sourceGhostMessagesVector,rights ast.SourceMeasureTupleVector,lefts sourceGhostLeftVector[L])sourceGhostMessagesVector{
    type pair struct{right ast.PExpression;left L}
    zip:=func()[]pair{
        n:=min(rights.Len(),lefts.Len())
        entries:=make([]pair,n)
        for i:=range entries{entries[i]=pair{rights.At(i),lefts.At(i)}}
        return entries
    }
    strictFlatMap:=func(entries []pair)sourceGhostMessagesVector{
        builder:=newSourceGhostMessagesBuilder()
        for _,p:=range entries{builder.addAll(message(s,typing(s,p.right).IsGhost(),p.left))}
        return builder.result()
    }
    switch property.NonStrictAssignMode(lefts.Len(),rights.Len()){
    case property.Single:
        return strictFlatMap(zip())
    case property.Multi:
        gt:=typing(s,rights.At(0))
        type indexed struct{left L;idx int}
        pairs:=make([]indexed,lefts.Len())
        for i:=range pairs{pairs[i]=indexed{lefts.At(i),i}}
        builder:=newSourceGhostMessagesBuilder()
        for _,p:=range pairs{builder.addAll(message(s,gt.IsIdxGhost(p.idx),p.left))}
        return builder.result()
    case property.Variadic:
        if lefts.Len()-1==rights.Len(){return strictFlatMap(zip())
        }else if rights.Len()>=lefts.Len(){
            dummyFill:=rights.At(0)
            last:=lefts.At(lefts.Len()-1)
            n:=max(rights.Len(),lefts.Len())
            pairs:=make([]pair,n)
            for i:=range pairs{
                r,l:=dummyFill,last
                if i<rights.Len(){r=rights.At(i)}
                if i<lefts.Len(){l=lefts.At(i)}
                pairs[i]=pair{r,l}
            }
            return strictFlatMap(pairs)
        }else{util.Violation("assignment mismatch")}
    default:
        util.Violation("assignment mismatch")
    }
    return sourceGhostEmptyMessages() // unreachable after Violation
}

func(a scopedGhostAssignments)sourceAssigneeIn(s *sourcebase.AttributeScope,rights ast.SourceAssignmentRightVector,lefts ast.SourceAssigneeVector)sourceGhostMessagesVector{
    return scopedSourceGhostAssignTo[ast.PAssignee](s,a.ghost.ResultTypingIn,a.sourceAssigneeMessageIn,rights,lefts)
}
func(a scopedGhostAssignments)sourceIdIn(s *sourcebase.AttributeScope,rights ast.SourceMeasureTupleVector,lefts ast.SourceUnkLikeIdVector)sourceGhostMessagesVector{
    // Original covariant Vector view; keep exact source underlying cells
    // and apply PIdnNode classifier only at the source callback.
    return scopedSourceGhostAssignTo[ast.PUnkLikeId](s,a.ghost.ResultTypingIn,func(s *sourcebase.AttributeScope,rightGhost bool,left ast.PUnkLikeId)sourceGhostMessagesVector{
        if !a.wellSeparated(s,left){return sourceGhostEmptyMessages()}
        return sourceGhostError(left,"ghost error: ghost cannot be assigned to non-ghost",rightGhost&&!a.ghost.IdIn(s,left))
    },rights,lefts)
}
func (a scopedGhostAssignments) sourceAssigneeMessageIn(s *sourcebase.AttributeScope, rightGhost bool, left ast.PAssignee) sourceGhostMessagesVector {
	o := a.ghost.o
	if o.def.EnclosingGhostIn(s, left) {
		return sourceGhostError(left, "ghost error: only ghost locations can be assigned to in ghost code", !a.ghost.LocationIn(s, left))
	}
	switch x := left.(type) {
	case *ast.PDeref:
		return sourceGhostError(left, "ghost error: ghost cannot be assigned to pointer", rightGhost)
	case *ast.PIndexedExp:
		return sourceGhostMessageConcat(
			sourceGhostError(left, "ghost error: ghost cannot be assigned to index expressions", rightGhost),
			sourceGhostError(left, "ghost error: ghost index are not permitted in index expressions", a.ghost.ResultIn(s, x.Index)))
	case *ast.PNamedOperand:
		return sourceGhostError(left, "ghost error: ghost cannot be assigned to non-ghost", rightGhost && !a.ghost.IdIn(s, x.Id))
	case *ast.PDot:
		if expr, _ := o.ambiguity.ExprOrTypeIn(s, x.Base); expr != nil {
			return sourceGhostError(left, "ghost error: ghost cannot be assigned to non-ghost location", rightGhost && !a.ghost.LocationIn(s, left))
		}
		p, _ := o.ambiguity.ResolveIn(s, x)
		if _, ok := p.(*ap.GlobalVariable); ok {
			return sourceGhostError(left, "ghost error: ghost cannot be assigned to a global variable", rightGhost)
		}
		return sourceGhostError(left, "ghost error: selections on types are not assignable", true)
	case *ast.PBlankIdentifier:
		return sourceGhostEmptyMessages()
	default:
		panic(fmt.Sprintf("scala.MatchError: %T", left))
	}
}

func(a scopedGhostAssignments)sourceParamIn(s *sourcebase.AttributeScope,rights ast.SourceMeasureTupleVector,lefts ast.SourceParameterVector)sourceGhostMessagesVector{
    return scopedSourceGhostAssignTo[ast.PParameter](s,a.ghost.ResultTypingIn,func(s *sourcebase.AttributeScope,rightGhost bool,left ast.PParameter)sourceGhostMessagesVector{
        if !a.wellSeparated(s,left){return sourceGhostEmptyMessages()}
        return sourceGhostError(left,"ghost error: ghost cannot be assigned to non-ghost",rightGhost&&!a.parameter(s,left))
    },rights,lefts)
}
