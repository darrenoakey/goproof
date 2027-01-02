// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// FastParser449–451/867 actual annotation repetition source List,
// fresh PAnnotationsPosition and retained first-list member annotations.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceParserAnnotationsPositionOwner struct{
    self *PAnnotationsPosition
    values sourcewriterlist.List[*PAnnotation]
}
func sourceNewAnnotationsPosition(values sourcewriterlist.List[*PAnnotation],pos Pos)*PAnnotationsPosition{
    if !values.Known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual parser annotations List"})}
    x:=NewPAnnotationsPosition(values.Values(),pos)
    x.sourceAnnotations=&sourceParserAnnotationsPositionOwner{x,values}
    return x
}
func sourceAnnotationsPositionFields(x *PAnnotationsPosition)(sourcewriterlist.List[*PAnnotation],bool){
    var no sourcewriterlist.List[*PAnnotation]
    if x==nil||x.sourceAnnotations==nil{return no,false}
    o:=x.sourceAnnotations
    if o.self!=x||!sourceProgramListMatches(o.values,x.annotations)||!sourcewriterlist.Forall(o.values,func(a *PAnnotation)bool{return sourcePNodeOwned(a)}){return no,false}
    return o.values,true
}
type sourceParsedMemberAnnotationOwner struct{
    self PAnnotated
    values sourcewriterlist.List[*PAnnotation]
}
func sourceBindParsedAnnotations(x PAnnotated,ap *PAnnotationsPosition){
    values,k:=sourceAnnotationsPositionFields(ap)
    if !k||!sourcePNodeOwned(x)||!sourceProgramListMatches(values,x.Annotations())||x.pnodeBase().sourceMemberAnnotations!=nil{
        panic(SourceAnnotationInfoUnavailable{Stage:"actual retained member annotation List"})
    }
    x.pnodeBase().sourceMemberAnnotations=&sourceParsedMemberAnnotationOwner{x,values}
}
func sourceParsedMemberAnnotations(x PAnnotated)(sourcewriterlist.List[*PAnnotation],bool){
    var no sourcewriterlist.List[*PAnnotation]
    if !sourcePNodeOwned(x){return no,false}
    o:=x.pnodeBase().sourceMemberAnnotations
    if o==nil||o.self!=x||!sourceProgramListMatches(o.values,x.Annotations())||!sourcewriterlist.Forall(o.values,func(a *PAnnotation)bool{return sourcePNodeOwned(a)}){return no,false}
    return o.values,true
}
