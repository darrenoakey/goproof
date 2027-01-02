// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silver

import "gobra-direct/viper/rt"

// Selected source companion and default-position case-class constructor.
// Actual companion/class/module witnesses are mandatory. The original private
// AtomicInteger(0) owner is retained; mutation/VM publication are held.
type ScopedSourceSiliconStringInfoWitness struct{
    Module func()(first,known bool)
    AtomicIntegerClass func()bool
    NoPosition func()(Position,bool)
    CaseClass func()bool
}
type sourceAnalysisAtomicInteger struct{value int32}
type sourceAnalysisStringInfoModule struct{
    self *StringDependencyAnalysisSourceInfoObjT
    witness *ScopedSourceSiliconStringInfoWitness
    id *sourceAnalysisAtomicInteger
}
type sourceAnalysisStringInfoOwner struct{
    self *StringDependencyAnalysisSourceInfo
    description string
    position Position
    module *sourceAnalysisStringInfoModule
}
func sourceAnalysisStringInfoModuleKnown(m *sourceAnalysisStringInfoModule)bool{
    return m!=nil&&m.self==StringDependencyAnalysisSourceInfoObj&&m.self.sourceAnalysisModule==m&&m.witness!=nil&&m.id!=nil&&m.id.value==0
}
func scopedSourceSiliconStringInfoModule(w *ScopedSourceSiliconStringInfoWitness)(*sourceAnalysisStringInfoModule,bool){
    if w==nil||w.Module==nil{return nil,false};first,k:=w.Module();if !k{return nil,false}
    o:=StringDependencyAnalysisSourceInfoObj
    if !first{m:=o.sourceAnalysisModule;return m,sourceAnalysisStringInfoModuleKnown(m)&&m.witness==w}
    if o.sourceAnalysisModule!=nil||o.sourceAnalysisNativeAccessed{return nil,false}
    if w.AtomicIntegerClass==nil||!w.AtomicIntegerClass(){return nil,false}
    m:=&sourceAnalysisStringInfoModule{self:o,witness:w,id:&sourceAnalysisAtomicInteger{value:0}}
    o.sourceAnalysisModule=m
    return m,true
}
func ScopedSourceSiliconNewStringDependencyInfo(description string,w *ScopedSourceSiliconStringInfoWitness)(*StringDependencyAnalysisSourceInfo,bool){
    // Actual source apply receiver, default getter, then direct constructor.
    m,k:=scopedSourceSiliconStringInfoModule(w);if !k{return nil,false}
    switch description{case "unverified function body","Auxiliary Axiom","Limited Axiom","Trigger Axiom","preconditions":default:return nil,false}
    if w.NoPosition==nil{return nil,false};p,k:=w.NoPosition();if !k||p!=NoPosition{return nil,false}
    if w.CaseClass==nil||!w.CaseClass(){return nil,false}
    x:=&StringDependencyAnalysisSourceInfo{description:description,position:p}
    x.InitSelf(x)
    x.sourceAnalysisString=&sourceAnalysisStringInfoOwner{x,description,p,m}
    return x,ScopedSourceSiliconStringDependencyInfoKnown(x)
}
func ScopedSourceSiliconStringDependencyInfoKnown(x *StringDependencyAnalysisSourceInfo)bool{
    if x==nil||x.sourceAnalysisString==nil{return false}
    o:=x.sourceAnalysisString
    return o.self==x&&x.Self()==x&&o.description==x.description&&o.position==x.position&&x.position==NoPosition&&sourceAnalysisStringInfoModuleKnown(o.module)
}
func (x *StringDependencyAnalysisSourceInfo) requireAnalysisStringInfo(){
    if x.sourceAnalysisString!=nil&&!ScopedSourceSiliconStringDependencyInfoKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"invalid source StringDependencyAnalysisSourceInfo"})}
}
func(x *StringDependencyAnalysisSourceInfo) Comment()[]string{
    x.requireAnalysisStringInfo()
    if x.sourceAnalysisString!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source StringDependencyAnalysisSourceInfo raw comment held"})}
    return x.DependencyAnalysisSourceInfoBase.Comment()
}
func(x *StringDependencyAnalysisSourceInfo) IsCached()bool{x.requireAnalysisStringInfo();return x.DependencyAnalysisSourceInfoBase.IsCached()}
func(x *StringDependencyAnalysisSourceInfo) GetLineNumber()rt.Option[int]{
    if x.sourceAnalysisString!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source StringDependencyAnalysisSourceInfo raw Option held"})}
    return x.DependencyAnalysisSourceInfoBase.GetLineNumber()
}
func(x *StringDependencyAnalysisSourceInfo) GetPositionString()string{
    x.requireAnalysisStringInfo()
    if x.sourceAnalysisString!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source StringDependencyAnalysisSourceInfo position formatter held"})}
    return x.DependencyAnalysisSourceInfoBase.GetPositionString()
}
