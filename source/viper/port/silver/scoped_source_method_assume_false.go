// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected Silver Method.bodyOrAssumeFalse None fallback;
// dependencyAnalysis source metadata concrete producers.
package silver

import "gobra-direct/viper/deps/sourcewritervec"

func scopedSourceAssumeFalseHeadBound(x *StringDependencyAnalysisSourceInfo)bool{
    return x!=nil&&x.Self()==x&&x.sourceAssumeFalseOwner==x&&x.description=="assume false"&&x.position==NoPosition
}
func scopedSourceAssumeFalseTailBound(x *DependencyTypeInfo)bool{
    return x!=nil&&x.sourceAssumeFalseOwner==x&&x.dependencyType!=nil&&
        x.dependencyType.AssumptionType()==InternalObj&&x.dependencyType.AssertionType()==InternalObj
}
func scopedSourceAssumeFalseInfoBound(info Info)bool{
    pair,ok:=info.(*ConsInfo)
    if !ok||pair==nil||pair.sourceAnnotationChainOwner!=pair||pair.sourceAnnotationComment!=sourceCommentNil||pair.isCached{return false}
    head,ok:=pair.head.(*StringDependencyAnalysisSourceInfo);if !ok||!scopedSourceAssumeFalseHeadBound(head){return false}
    tail,ok:=pair.tail.(*DependencyTypeInfo);return ok&&scopedSourceAssumeFalseTailBound(tail)
}
func scopedSourceNewAssumeFalseInfo()(Info,bool){
    // Exact source MakeInfoPair argument order: fresh String source
    // info, then fresh DependencyType(Internal) and its info.
    head:=NewStringDependencyAnalysisSourceInfo("assume false",NoPosition)
    head.sourceAssumeFalseOwner=head
    tail:=NewDependencyTypeInfo(DependencyTypeObj.Apply(OriginTypeObj.Internal()))
    tail.sourceAssumeFalseOwner=tail
    info:=sourceAnnotationMakePair(head,tail)
    return info,scopedSourceAssumeFalseInfoBound(info)
}
func scopedSourceMethodAssumeFalseBodyAdmitted(x *Seqn)bool{
    v,known:=sourceDefaultMethodSeqnFields(x,scopedSourceDefaultMethodAssumeFalse)
    if !known||v.Len()!=1||x.Pos()!=NoPosition||x.Info()!=NoInfo||x.ErrT()!=NoTrafos{return false}
    inhale,ok:=v.At(0).(*Inhale)
    if !ok||inhale==nil||inhale.Self()!=inhale||inhale.Pos()!=NoPosition||inhale.ErrT()!=NoTrafos||!scopedSourceAssumeFalseInfoBound(inhale.Info()){return false}
    exp,ok:=inhale.Exp().(*FalseLit)
    return ok&&exp!=nil&&exp.Self()==exp&&exp.Pos()==NoPosition&&exp.ErrT()==NoTrafos&&exp.Info()==inhale.Info()
}
func scopedSourceNewMethodAssumeFalseBody(f ScopedSourceDefaultMethodFields)(*Seqn,bool){
    // Existing actual default Method args witness provides the
    // canonical source Vector capability, not its element values.
    return scopedSourceNewAssumeFalseBodyFromVector(f.Args)
}
func scopedSourceNewAssumeFalseBodyFromVector[A any](canonical sourcewritervec.SourceWriterEffectVector[A])(*Seqn,bool){
    info,known:=scopedSourceNewAssumeFalseInfo();if !known{return nil,false}
    falseExp:=NewFalseLit(NoPosition,info,NoTrafos)
    inhale:=NewInhale(falseExp,NoPosition,info,NoTrafos)
    vector,known:=sourcewritervec.BuildFrom(canonical,[]Stmt{inhale});if !known{return nil,false}
    seqn,known:=sourceNewDefaultMethodSeqn(vector,scopedSourceDefaultMethodAssumeFalse,NoPosition,NoInfo,NoTrafos)
    if !known||!scopedSourceMethodAssumeFalseBodyAdmitted(seqn){return nil,false}
    return seqn,true
}
