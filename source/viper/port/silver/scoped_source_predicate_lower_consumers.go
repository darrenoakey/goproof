// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Expression.scala478–489, Nodes.scala PredicateAccess and Typed arm,
// actual lower source args Vector consumers and Rewritable metadata.
package silver

import "gobra-direct/viper/deps/sourcewritervec"

func ScopedSourceLowerPredicateAccessSubnodes(x *PredicateAccess)(sourcewritervec.SourceWriterEffectVector[Node],bool){
    var no sourcewritervec.SourceWriterEffectVector[Node]
    args,known:=ScopedSourcePredicateAccessArgs(x)
    if !known||!args.lowerMarked{return no,false}
    nodes,known:=sourcewritervec.CovariantView[Exp,Node](args.lower)
    if !known{return no,false}
    typ:=x.Typ()
    if !sourcePureFunctionNodeOwned(typ){return no,false}
    singleton:=sourceTriggerListCons[Node](typ,nil)
    return sourcewritervec.AppendIterableResult(nodes,sourceTriggerListValues(singleton))
}
func scopedSourcePredicateAccessCheck(x *PredicateAccess,args ScopedSourceFuncAppVector)[]*ConsistencyError{
    native,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
        var values []*ConsistencyError
        for i:=0;i<args.lower.Len();i++{
            // Actual args.flatMap(Consistency.checkPure) source List
            // result appended in each original callback order.
            result,known:=sourceQuantifiedCheckPure(args.lower.At(i))
            if !known{return nil,false}
            values=append(values,sourceTriggerListValues(result)...)
        }
        result,known:=sourcewritervec.BuildFrom(args.lower,values)
        if !known{return nil,false}
        x.sourcePredicateCheck=result
        return result.Values(),true
    },func(actual []*ConsistencyError)bool{
        result:=x.sourcePredicateCheck
        if !result.Known()||result.Len()!=len(actual){return false}
        for i,e:=range actual{if result.At(i)!=e{return false}}
        return true
    })
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual lower PredicateAccess.check"})}
    return native
}
func scopedSourceLowerPredicateAccessWithMeta(x *PredicateAccess,constructor func([]any)any,second []any)(*PredicateAccess,bool){
    args,name,known:=ScopedSourcePredicateAccessReadChildren(x)
    if !known||!args.lowerMarked||constructor==nil||!scopedSourcePredicateMetadata(second){return nil,false}
    result,ok:=constructor(append([]any{x.args2,name},second...)).(*PredicateAccess)
    if !ok||!scopedSourceGoCallFixedOwned(result){return nil,false}
    if _,extra:=any(result).(HasExtraVars);extra{return nil,false}
    result.sourcePredicateArgs=args
    _,known=ScopedSourcePredicateAccessArgs(result)
    return result,known
}
