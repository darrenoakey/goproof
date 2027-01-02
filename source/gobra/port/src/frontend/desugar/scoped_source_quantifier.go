// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Desugar.scala4816–4831 retained vars.map, context copy,
// shorter zip strict foreach and trigger Writer sequence before body.
package desugar

import(
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/frontend/info"
)

func sourceQuantifierD[T any](d *desugarer,ctx *functionContext,ti info.TypeInfo,vars ast.SourceBoundVariablesVector,triggers ast.SourceTriggerListVector,body ast.PExpression,bodyD func(*functionContext,ast.PExpression)w[T])w[quantifierResult[T]]{
    mapped:=make([]*in.BoundVar,vars.Len())
    for i:=range mapped{mapped[i]=d.boundVariableD(vars.At(i))}
    newVars:=sourceLiteralDVectorFromMap(mapped)
    bodyCtx:=ctx.copy()
    // Actual vars zip newVars produces completed fresh Tuple2 Vector
    // before original addSubst foreach, not fused with the map.
    type pair struct{source *ast.PBoundVariable;target *in.BoundVar}
    zipped:=make([]*pair,min(vars.Len(),newVars.source.Len()))
    for i:=range zipped{zipped[i]=&pair{vars.At(i),newVars.source.At(i)}}
    pairs:=sourceLiteralDVectorFromMap(zipped)
    for i:=0;i<pairs.source.Len();i++{
        value:=pairs.source.At(i)
        d.loweringAddSubst(bodyCtx,value.source.Id,value.target,ti)
    }
    ws:=make([]w[*in.Trigger],triggers.Len())
    for i:=range ws{ws[i]=d.triggerD(bodyCtx,ti,triggers.At(i))}
    seq:=sourceLiteralDSequence(sourceLiteralDVectorFromMap(ws))
    return flatMap(seq,func(ts sourceLiteralDVector[*in.Trigger])w[quantifierResult[T]]{
        return mapW(bodyD(bodyCtx,body),func(newBody T)quantifierResult[T]{
            // Actual source tuple values; native projections are
            // maintained solely for existing compatibility callers.
            return quantifierResult[T]{vars:newVars.values(),triggers:ts.values(),body:newBody,source:in.SourceInternalQuantifierFields{Vars:newVars.source,Triggers:ts.source},sourceKnown:true}
        })
    })
}
