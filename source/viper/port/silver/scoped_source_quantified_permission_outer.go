// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// QuantifiedPermissions.scala165–179 actual outer source views and
// Gobra AssertionEncoding.scala114–123 source map then reduction.
package silver

import "gobra-direct/viper/rt"

type sourcePermissionDesugared struct{
    // Actual unchanged covariant Seq[Forall] result is the same
    // source List object; do not manufacture List[Exp] cells.
    foralls *scopedSourceTriggerList[*Forall]
    expressions *scopedSourceTriggerList[Exp]
    forallsMarked bool
}
func sourcePermissionDesugarOuter(source *Forall)(sourcePermissionDesugared,bool){
    var no sourcePermissionDesugared
    if _,known:=scopedSourceLowerQuantifierFields(source);!known{return no,false}
    inhaling,known:=sourcePermissionView(source,true)
    if !known{return no,false}
    sourceIn,ok:=inhaling.(*Forall)
    if !ok{return no,false}
    same,known:=sourcePermissionNodeProductEqual(sourceIn,source)
    if !known{return no,false}
    if same{
        result,known:=sourcePermissionDoDesugar(source,make(map[Exp]bool))
        if !known{return no,false}
        return sourcePermissionDesugared{foralls:result,forallsMarked:true},true
    }
    exhaling,known:=sourcePermissionView(source,false)
    if !known{return no,false}
    sourceEx,ok:=exhaling.(*Forall)
    if !ok{return no,false}
    resIn,known:=sourcePermissionDoDesugar(sourceIn,make(map[Exp]bool))
    if !known{return no,false}
    resEx,known:=sourcePermissionDoDesugar(sourceEx,make(map[Exp]bool))
    if !known{return no,false}
    in,known:=sourceTriggerListMap(resIn,func(q *Forall)(Exp,bool){
        // Actual independent TrueLit then outer expression metadata.
        return NewInhaleExhaleExp(q,NewTrueLit(source.Pos(),source.Info(),NoTrafos),source.Pos(),source.Info(),NoTrafos),true
    })
    if !known{return no,false}
    ex,known:=sourceTriggerListMap(resEx,func(q *Forall)(Exp,bool){
        return NewInhaleExhaleExp(NewTrueLit(source.Pos(),source.Info(),NoTrafos),q,source.Pos(),source.Info(),NoTrafos),true
    })
    if !known{return no,false}
    return sourcePermissionDesugared{expressions:sourceTriggerListConcat(in,ex)},true
}
func sourcePermissionMapDesugared(result sourcePermissionDesugared,f func(Exp)(Exp,bool))(*scopedSourceTriggerList[Exp],bool){
    if f==nil{return nil,false}
    if result.forallsMarked{
        return sourceTriggerListMap(result.foralls,func(q *Forall)(Exp,bool){return f(q)})
    }
    return sourceTriggerListMap(result.expressions,f)
}
// Actual selected dormant Gobra outer source syntax operation. The
// two distinct callbacks stand for the original autoTriggerDesugared
// map and left reduce; no native slice recreation of either result.
type sourcePermissionSyntaxBinding struct{
    source *Forall
    desugared sourcePermissionDesugared
    triggered *scopedSourceTriggerList[Exp]
    reduced Exp
}
// Retains the original source val-binding results throughout the
// enclosing Writer's final yield map; no native slices substituted.
type ScopedSourceQuantifiedPermissionSyntaxResult struct{cell *sourcePermissionSyntaxBinding}
func(b ScopedSourceQuantifiedPermissionSyntaxResult)Reduced()(Exp,bool){
    if b.cell==nil||b.cell.triggered==nil||!sourcePermissionNodeProductAdmitted(b.cell.reduced){return nil,false}
    if _,known:=scopedSourceLowerQuantifierFields(b.cell.source);!known{return nil,false}
    return b.cell.reduced,true
}
func ScopedSourceQuantifiedPermissionSyntax(source *Forall,auto func(Exp)(Exp,bool),reduce func(Exp,Exp)(Exp,bool))(ScopedSourceQuantifiedPermissionSyntaxResult,bool){
    var no ScopedSourceQuantifiedPermissionSyntaxResult
    if auto==nil||reduce==nil{return no,false}
    desugared,known:=sourcePermissionDesugarOuter(source)
    if !known{return no,false}
    mapped,known:=sourcePermissionMapDesugared(desugared,func(e Exp)(Exp,bool){
        result,known:=auto(e)
        if !known||!sourcePermissionNodeProductAdmitted(result){return nil,false}
        return result,true
    })
    if !known{return no,false}
    if mapped==nil{
        panic(rt.NewThrowableOf("java.lang.UnsupportedOperationException","empty.reduceLeft"))
    }
    result:=mapped.head
    for cell:=mapped.tail;cell!=nil;cell=cell.tail{
        result,known=reduce(result,cell.head)
        if !known||!sourcePermissionNodeProductAdmitted(result){return no,false}
    }
    return ScopedSourceQuantifiedPermissionSyntaxResult{cell:&sourcePermissionSyntaxBinding{source,desugared,mapped,result}},true
}
