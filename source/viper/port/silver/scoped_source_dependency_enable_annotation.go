// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Info.getAllInfos and DependencyAnalyzer selected complete
// getAllInfos/filter/map/headOption of retained AnnotationInfo Map1.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceDependencyAllAnnotations(info Info,active map[*ConsInfo]bool)(sourcewriterlist.List[*AnnotationInfo],bool){
    var no sourcewriterlist.List[*AnnotationInfo]
    if !sourcePluginInfoKnown(info){return no,false}
    if a,k:=info.(*AnnotationInfo);k{return sourcewriterlist.Cons(a,sourcewriterlist.Nil[*AnnotationInfo]()),true}
    if c,k:=info.(*ConsInfo);k{
        if active[c]{return no,false};active[c]=true;defer delete(active,c)
        left,k:=sourceDependencyAllAnnotations(c.head,active);if !k{return no,false}
        right,k:=sourceDependencyAllAnnotations(c.tail,active);if !k{return no,false}
        return sourcewriterlist.Concat(left,right),true
    }
    return sourcewriterlist.Nil[*AnnotationInfo](),true
}
type sourceDependencyAnnotationValues struct{vector SourceAnnotationValuesVector;nilValues *sourceCommentList}
func ScopedSourceDependencyAnnotationHead(info Info,key string,classTag func()bool)(string,bool,bool){
    if classTag==nil||!classTag(){return "",false,false}
    all,k:=sourceDependencyAllAnnotations(info,make(map[*ConsInfo]bool));if !k{return "",false,false}
    filtered,k:=sourcewriterlist.FilterQualified(all,func(a *AnnotationInfo)(bool,bool){return a.ScopedSourceMap1Contains(key)});if !k{return "",false,false}
    mapped,k:=sourcewriterlist.MapQualified(filtered,func(a *AnnotationInfo)(sourceDependencyAnnotationValues,bool){
        actual,v,n,k:=a.sourceMap1Entry();if !k||key!=actual{return sourceDependencyAnnotationValues{},false}
        return sourceDependencyAnnotationValues{vector:v,nilValues:n},true
    });if !k{return "",false,false}
    found:=sourcewriterlist.HeadOption(mapped)
    // Original annotation.isDefined && annotation.get.nonEmpty.
    if found.IsEmpty(){return "",false,true}
    first:=found.Get();if first.nilValues!=nil{return "",false,true}
    if first.vector==nil||!first.vector.SourceBackendAnnotationValuesBound(){return "",false,false}
    if first.vector.Len()==0{return "",false,true}
    // Original independent annotation.get then head.
    again:=found.Get();text,k:=again.vector.SourceBackendAnnotationValueAt(0);if !k{return "",false,false}
    return text,true,true
}
