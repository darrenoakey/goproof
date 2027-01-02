// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silver

type ScopedSourceSiliconJoinWitness struct{
    Companion func()bool
    DefaultAccessor func()bool
    CaseClass func()bool
    Enum *ScopedSourceSiliconJoinEnumWitness
}
type sourceSiliconDependencyJoinOwner struct{
    self *SimpleDependencyAnalysisJoin
    info DependencyAnalysisSourceInfo
    join,edge *sourceDependencyEnumValue
    witness *ScopedSourceSiliconJoinWitness
    assertOnly bool
    source bool
}
func ScopedSourceSiliconDependencyJoinKnown(x *SimpleDependencyAnalysisJoin)bool{
    if x==nil||x.sourceSiliconJoin==nil{return false}
    o:=x.sourceSiliconJoin
    return o.self==x&&x.Self()==x&&o.witness!=nil&&o.info==x.sourceInfo&&ScopedSourceSiliconDependencySourceInfoKnown(o.info)&&o.join!=nil&&o.edge!=nil&&sourceDependencyEnumKnown(o.join.outer)&&sourceDependencyEnumKnown(o.edge.outer)&&o.join.outer.kind=="JoinType"&&o.edge.outer.kind=="EdgeType"&&o.join.outer.witness==o.witness.Enum&&o.edge.outer.witness==o.witness.Enum&&((o.source&&o.join.outer.values[0]==o.join)||(!o.source&&o.join.outer.values[1]==o.join))&&o.edge.outer.values[1]==o.edge&&x.joinType==o.join.raw&&x.edgeType==o.edge.raw&&x.assertOnly==o.assertOnly&&!o.assertOnly
}
func(x *SimpleDependencyAnalysisJoin)requireSourceSiliconJoin(){if x.sourceSiliconJoin!=nil&&!ScopedSourceSiliconDependencyJoinKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"invalid source SimpleDependencyAnalysisJoin"})}}
func(x *SimpleDependencyAnalysisJoin) Comment()[]string{if x.sourceSiliconJoin!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source SimpleDependencyAnalysisJoin raw comment held"})};return x.DependencyAnalysisJoinInfoBase.Comment()}
func(x *SimpleDependencyAnalysisJoin) IsCached()bool{x.requireSourceSiliconJoin();return x.DependencyAnalysisJoinInfoBase.IsCached()}
func ScopedSourceSiliconNewSinkDownJoin(get func()(DependencyAnalysisSourceInfo,bool),w *ScopedSourceSiliconJoinWitness)(*SimpleDependencyAnalysisJoin,bool){
    return scopedSourceSiliconNewDownJoin(get,w,false)
}
func ScopedSourceSiliconNewSourceDownJoin(get func()(DependencyAnalysisSourceInfo,bool),w *ScopedSourceSiliconJoinWitness)(*SimpleDependencyAnalysisJoin,bool){
    return scopedSourceSiliconNewDownJoin(get,w,true)
}
func scopedSourceSiliconNewDownJoin(get func()(DependencyAnalysisSourceInfo,bool),w *ScopedSourceSiliconJoinWitness,source bool)(*SimpleDependencyAnalysisJoin,bool){
    // Independent actual case companion, sourceInfo expression, Sink
    // and Down selected stable enum getters, original default false.
    if w==nil||w.Companion==nil||!w.Companion()||get==nil{return nil,false}
    info,k:=get();if !k||!ScopedSourceSiliconDependencySourceInfoKnown(info){return nil,false}
    m,k:=sourceDependencyEnumAccess("JoinType",w.Enum);if !k{return nil,false};j:=m.values[1];if source{j=m.values[0]}
    e,k:=sourceDependencyEnumSecond("EdgeType",w.Enum);if !k{return nil,false}
    if w.DefaultAccessor==nil||!w.DefaultAccessor(){return nil,false}
    assertOnly:=false
    if w.CaseClass==nil||!w.CaseClass(){return nil,false}
    x:=&SimpleDependencyAnalysisJoin{sourceInfo:info,joinType:j.raw,edgeType:e.raw,assertOnly:assertOnly}
    x.InitSelf(x);x.sourceSiliconJoin=&sourceSiliconDependencyJoinOwner{x,info,j,e,w,assertOnly,source}
    return x,ScopedSourceSiliconDependencyJoinKnown(x)
}
