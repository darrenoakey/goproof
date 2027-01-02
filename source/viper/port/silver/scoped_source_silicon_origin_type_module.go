// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue")

type ScopedSourceSiliconOriginWitness struct{
    Module func()(first,known bool)
    SetModule func()bool
    CaseObject func(string,OriginType)bool
}
type sourceOriginTypeModule struct{
    self *OriginTypeObjT
    witness *ScopedSourceSiliconOriginWitness
    values scalachamp.Set[OriginType]
}
type sourceOriginTypeArg struct{tag string;value OriginType}
func sourceOriginTypeArgs()[]sourceOriginTypeArg{
    return []sourceOriginTypeArg{{"Explicit",Explicit},{"LoopInvariant",LoopInvariant},{"PathCondition",PathCondition},{"Rewrite",Rewrite},{"SourceCode",SourceCode},{"DomainAxiom",DomainAxiomObj},{"Internal",InternalObj},{"Trigger",TriggerObj},{"ExplicitPostcondition",ExplicitPostcondition},{"ImplicitPostcondition",ImplicitPostcondition},{"Imported",Imported},{"MethodCall",OriginType_MethodCallObj},{"FunctionBody",FunctionBody},{"Precondition",Precondition},{"Ghost",Ghost},{"Annotation",Annotation},{"Unknown",Unknown}}
}
func sourceOriginTypeTag(x OriginType)(string,bool){
    for _,a:=range sourceOriginTypeArgs(){if x==a.value{return a.tag,true}};return "",false
}
func sourceOriginTypeSame(a,b OriginType)(bool,bool){_,ak:=sourceOriginTypeTag(a);_,bk:=sourceOriginTypeTag(b);return a==b,ak&&bk}
func sourceOriginTypeModuleKnown(m *sourceOriginTypeModule)bool{
    return m!=nil&&m.self==OriginTypeObj&&m.self.sourceOrigin==m&&m.witness!=nil&&m.values.Valid()&&m.values.Len()==17
}
func sourceOriginTypeModuleAccess(w *ScopedSourceSiliconOriginWitness)(*sourceOriginTypeModule,bool){
    if w==nil||w.Module==nil||w.SetModule==nil||w.CaseObject==nil{return nil,false}
    first,k:=w.Module();if !k{return nil,false}
    o:=OriginTypeObj
    if !first{m:=o.sourceOrigin;return m,sourceOriginTypeModuleKnown(m)&&m.witness==w}
    if o.sourceOrigin!=nil||o.sourceOriginNativeAccessed||!w.SetModule(){return nil,false}
    // Actual Set.apply receiver, all 17 evaluated case-object arguments,
    // then the original immutable Set factory builder.
    args:=sourceOriginTypeArgs()
    for _,a:=range args{if !w.CaseObject(a.tag,a.value){return nil,false}}
    ops,k:=scalachamp.NewOps(func(x OriginType)(uint32,bool){tag,k:=sourceOriginTypeTag(x);if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash(tag)},sourceOriginTypeSame,sourceOriginTypeSame);if !k{return nil,false}
    b,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k{return nil,false}
    for _,a:=range args{if !b.Add(a.value){return nil,false}}
    m:=&sourceOriginTypeModule{o,w,b.Result()};o.sourceOrigin=m;return m,sourceOriginTypeModuleKnown(m)
}
func ScopedSourceSiliconOriginInternal(w *ScopedSourceSiliconOriginWitness)(OriginType,bool){
    _,k:=sourceOriginTypeModuleAccess(w);if !k||!w.CaseObject("Internal",InternalObj){return nil,false};return InternalObj,true
}
func ScopedSourceSiliconOriginTrigger(w *ScopedSourceSiliconOriginWitness)(OriginType,bool){
    _,k:=sourceOriginTypeModuleAccess(w);if !k||!w.CaseObject("Trigger",TriggerObj){return nil,false};return TriggerObj,true
}
func(o *OriginTypeObjT)requireOrdinaryOriginValues(){
    if o.sourceOrigin!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source OriginType native module entry held"})};o.sourceOriginNativeAccessed=true
}
