// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silver
import "gobra-direct/viper/rt"
type ScopedSourceSiliconExpInfoWitness struct{
    Module func()bool
    ClassTag func()bool
    ExpCompanion func()bool
    ExpClass func()bool
}
type sourceSiliconExpDependencyOwner struct{
    self *ExpDependencyAnalysisSourceInfo
    exp Exp
    pos Position
    witness *ScopedSourceSiliconExpInfoWitness
}
func sourceSiliconDependencyExpKnown(e Exp)bool{return e!=nil&&sourcePureFunctionNodeOwned(e)&&(sourceParsedProductAdmitted(e)||scopedSourceGoCallFixedOwned(e))}
func sourceSiliconExpDependencyKnown(x *ExpDependencyAnalysisSourceInfo)bool{
    if x==nil||x.sourceAnalysisExp==nil{return false}
    o:=x.sourceAnalysisExp
    return o.self==x&&x.Self()==x&&o.exp==x.source&&o.pos==x.pos&&x.pos!=nil&&o.witness!=nil&&sourceSiliconDependencyExpKnown(o.exp)
}
func(x *ExpDependencyAnalysisSourceInfo)requireSourceSiliconExpDependency(){if x.sourceAnalysisExp!=nil&&!sourceSiliconExpDependencyKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"invalid source ExpDependencyAnalysisSourceInfo"})}}
func ScopedSourceSiliconDependencySourceInfoKnown(x DependencyAnalysisSourceInfo)bool{
    switch n:=x.(type){
    case *ExpDependencyAnalysisSourceInfo:return sourceSiliconExpDependencyKnown(n)||scopedSourceQuantifiedDependencyInfoBound(n)
    case *StringDependencyAnalysisSourceInfo:return ScopedSourceSiliconStringDependencyInfoKnown(n)||scopedSourceAssumeFalseHeadBound(n)
    default:return false
    }
}
func ScopedSourceSiliconCreateAnalysisExpInfo(get func()(Exp,bool),w *ScopedSourceSiliconExpInfoWitness)(DependencyAnalysisSourceInfo,bool){
    // Actual createAnalysisSourceInfo receiver before actual argument,
    // then two independent original getUniqueInfo occurrences as needed.
    if w==nil||w.Module==nil||!w.Module()||get==nil{return nil,false}
    e,k:=get();if !k||!sourceSiliconDependencyExpKnown(e){return nil,false}
    info:=e.Info()
    if w.ClassTag==nil||!w.ClassTag(){return nil,false}
    first,k:=scopedSourceQuantifierUniqueDependencyInfo(info,make(map[*ConsInfo]bool));if !k{return nil,false}
    if first.IsDefined(){
        info=e.Info();if !w.ClassTag(){return nil,false}
        second,k:=scopedSourceQuantifierUniqueDependencyInfo(info,make(map[*ConsInfo]bool));if !k||second.IsEmpty(){return nil,false}
        v:=second.Get();return v,ScopedSourceSiliconDependencySourceInfoKnown(v)
    }
    // Selected Exp branch, actual companion before independent original
    // exp/position constructor arguments, fresh case class after them.
    if w.ExpCompanion==nil||!w.ExpCompanion(){return nil,false};pos:=e.Pos();if pos==nil||w.ExpClass==nil||!w.ExpClass(){return nil,false}
    x:=&ExpDependencyAnalysisSourceInfo{source:e,pos:pos};x.InitSelf(x);x.sourceAnalysisExp=&sourceSiliconExpDependencyOwner{x,e,pos,w}
    return x,sourceSiliconExpDependencyKnown(x)
}
func(x *ExpDependencyAnalysisSourceInfo) Comment()[]string{
    if x.sourceAnalysisExp!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source ExpDependencyAnalysisSourceInfo raw comment held"})}
    return x.DependencyAnalysisSourceInfoBase.Comment()
}
func(x *ExpDependencyAnalysisSourceInfo) IsCached()bool{x.requireSourceSiliconExpDependency();return x.DependencyAnalysisSourceInfoBase.IsCached()}
func(x *ExpDependencyAnalysisSourceInfo) GetLineNumber()rt.Option[int]{
    if x.sourceAnalysisExp!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source ExpDependencyAnalysisSourceInfo raw Option held"})}
    return x.DependencyAnalysisSourceInfoBase.GetLineNumber()
}
func(x *ExpDependencyAnalysisSourceInfo) GetPositionString()string{
    if x.sourceAnalysisExp!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source ExpDependencyAnalysisSourceInfo formatter held"})}
    return x.DependencyAnalysisSourceInfoBase.GetPositionString()
}
