// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
// Actual selected List owner retained; independent getter sequence.
func ScopedSourceSiliconForallKnown(x *Forall)bool{o,k:=sourceLibraryQuantifierFields(x);return k&&o.vars.list.Known()&&o.triggers.list.Known()}
func ScopedSourceSiliconForallTriggers(x *Forall)(sourcewriterlist.List[*Trigger],bool){
    o,k:=sourceLibraryQuantifierFields(x);if !k||!o.triggers.list.Known(){return sourcewriterlist.List[*Trigger]{},false};return o.triggers.list,true
}
func ScopedSourceSiliconForallBodyVars(x *Forall)(Exp,sourcewriterlist.List[*LocalVar],bool){
    o,k:=sourceLibraryQuantifierFields(x);if !k||!o.vars.list.Known(){return nil,sourcewriterlist.List[*LocalVar]{},false}
    body:=x.Exp();vars,k:=sourcewriterlist.MapQualified(o.vars.list,func(v *LocalVarDecl)(*LocalVar,bool){
        if !sourcePureFunctionNodeOwned(v){return nil,false};local:=v.LocalVar();return local,ScopedSourceSiliconTranslationLeafKnown(local)
    });return body,vars,k
}
func ScopedSourceSiliconForallNoneWeight(q *Forall,weightTag,annotationTag func()bool)bool{
    if _,k:=sourceLibraryQuantifierFields(q);!k||weightTag==nil||annotationTag==nil{return false}
    // Original info receiver precedes implicit ClassTag. The second
    // info and annotation lookup execute only after first None.
    info:=q.Info();if !weightTag(){return false}
    w,k:=sourcePluginUniqueInfo[*WeightedQuantifier](info,make(map[*ConsInfo]bool));if !k||w.IsDefined(){return false}
    info=q.Info();if !annotationTag(){return false}
    a,k:=sourcePluginUniqueInfo[*AnnotationInfo](info,make(map[*ConsInfo]bool));if !k{return false}
    if a.IsEmpty(){return true}
    present,k:=a.Get().ScopedSourceMap1Contains("weight");return k&&!present
}
