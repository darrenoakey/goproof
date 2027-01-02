// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected original Triggers.scala46–59 getArgs/withArgs
// and GenericTriggerGenerator.scala191–198 map for source Vector
// PossibleTrigger applications. Source reducer dispatch remains held.
package silver

import "gobra-direct/viper/deps/sourcewritervec"

// Actual immediate application class (or immediate Old wrapper)
// has the original retained source Vector, unlike fixed Seq(...) terms.
func scopedSourceDirectTriggerVectorArgs(exp Exp)(ScopedSourceFuncAppVector,bool){
    switch x:=exp.(type){
    case *FuncApp:
        args,known:=ScopedSourceFuncAppArgs(x)
        return args,known&&args.lowerMarked
    case *DomainFuncApp:
        args,_,known:=ScopedSourceDomainAppFields(x)
        return args,known&&args.lowerMarked
    default:return ScopedSourceFuncAppVector{},false
    }
}
func scopedSourceTriggerVectorArgs(exp Exp)(ScopedSourceFuncAppVector,bool){
    if _,known:=sourceTriggerExpressionKeyClass(exp);!known{return ScopedSourceFuncAppVector{},false}
    switch x:=exp.(type){
    case *Old:return scopedSourceDirectTriggerVectorArgs(x.Exp())
    case *LabelledOld:return scopedSourceDirectTriggerVectorArgs(x.Exp())
    default:return scopedSourceDirectTriggerVectorArgs(exp)
    }
}
type scopedSourceTriggerVectorApplicationPrefix struct{
    self *scopedSourceTriggerVectorApplicationPrefix
    owner *DefaultTriggerGenerationT
    original Exp
    args ScopedSourceFuncAppVector
}
func scopedSourceBeginTriggerVectorApplication(owner *DefaultTriggerGenerationT,node Exp)(*scopedSourceTriggerVectorApplicationPrefix,bool,bool){
    if owner==nil||owner!=DefaultTriggerGeneration||owner.Self()!=owner{return nil,false,false}
    // Closed actual class/owner only. Actual original possible PF
    // remains the sole semantic eligibility demand.
    if _,known:=sourceTriggerExpressionKeyClass(node);!known{return nil,false,false}
    if !owner.IsPossibleTrigger(node){return nil,false,true}
    args,known:=scopedSourceTriggerVectorArgs(node)
    if !known{return nil,false,false}
    p:=&scopedSourceTriggerVectorApplicationPrefix{owner:owner,original:node,args:args}
    p.self=p
    return p,true,true
}
func(p *scopedSourceTriggerVectorApplicationPrefix)bound()bool{
    if p==nil||p.self!=p||p.owner!=DefaultTriggerGeneration||p.owner.Self()!=p.owner||!p.args.known()||!p.args.lowerMarked{return false}
    args,known:=scopedSourceTriggerVectorArgs(p.original)
    if !known{return false}
    same,known:=sourcewritervec.Same(args.lower,p.args.lower)
    return known&&same
}
type scopedSourceProcessedTriggerVectorArgs struct{
    owner *scopedSourceTriggerVectorApplicationPrefix
    values ScopedSourceFuncAppVector
    extra *scopedSourceTriggerList[*LocalVar]
}
func(p scopedSourceProcessedTriggerVectorArgs)bound()bool{
    if !p.owner.bound()||!p.values.known()||!p.values.lowerMarked||p.values.lower.Len()!=p.owner.args.lower.Len(){return false}
    if !sourcewritervec.SameCanonical(p.values.lower,p.owner.args.lower){return false}
    for n:=p.extra;n!=nil;n=n.tail{if n.head==nil||n.head.Self()!=n.head{return false}}
    return p.values.Each(func(e Exp)bool{_,known:=sourceTriggerExpressionKeyClass(e);return known})
}
func scopedSourceProcessTriggerVectorArguments(p *scopedSourceTriggerVectorApplicationPrefix)(scopedSourceProcessedTriggerVectorArgs,bool){
    if !p.bound(){return scopedSourceProcessedTriggerVectorArgs{},false}
    var extra *scopedSourceTriggerList[*LocalVar]
    values,known:=p.args.Map(func(e Exp)(Exp,bool){
        return scopedSourceProcessTriggerArgument(p.owner,e,&extra)
    })
    if !known{return scopedSourceProcessedTriggerVectorArgs{},false}
    result:=scopedSourceProcessedTriggerVectorArgs{owner:p,values:values,extra:extra}
    return result,result.bound()
}

// The actual selected virtual PossibleTrigger.withArgs argument is
// the already mapped Vector occurrence, not its native []Exp view.
// Original constructor source metadata and type fields are retained.
func scopedSourceDirectTriggerVectorWithArgs(exp Exp,args ScopedSourceFuncAppVector)(Exp,bool){
    if !args.known()||!args.lowerMarked{return nil,false}
    switch x:=exp.(type){
    case *FuncApp:
        if _,known:=ScopedSourceFuncAppArgs(x);!known{return nil,false}
        return ScopedSourceNewFuncAppVector(x.Funcname(),args,x.Pos(),x.Info(),x.Typ(),x.ErrT())
    case *DomainFuncApp:
        _,types,known:=ScopedSourceDomainAppFields(x)
        if !known{return nil,false}
        return ScopedSourceNewDomainApp(x.Funcname(),args,types,x.Pos(),x.Info(),x.Typ(),x.DomainName(),x.ErrT())
    default:return nil,false
    }
}
func scopedSourceTriggerVectorWithArgs(processed scopedSourceProcessedTriggerVectorArgs)(Exp,bool){
    if !processed.bound(){return nil,false}
    switch x:=processed.owner.original.(type){
    case *Old:
        term,known:=scopedSourceDirectTriggerVectorWithArgs(x.Exp(),processed.values)
        if !known{return nil,false}
        return NewOld(term,x.Pos(),x.Info(),x.ErrT()),true
    case *LabelledOld:
        inner,label:=x.Exp(),x.OldLabel()
        term,known:=scopedSourceDirectTriggerVectorWithArgs(inner,processed.values)
        if !known{return nil,false}
        return NewLabelledOld(term,label,x.Pos(),x.Info(),x.ErrT()),true
    default:
        return scopedSourceDirectTriggerVectorWithArgs(processed.owner.original,processed.values)
    }
}
