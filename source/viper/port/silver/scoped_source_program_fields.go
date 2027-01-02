// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Silver Program.scala24–35,276 actual first-list immutable List fields,
// and selected eager scopedDecls/members. Domain scope callback requires
// its independent source fields; initially only genuine empty domains.
package silver
import(
    "reflect"
    "gobra-direct/viper/deps/sourcewriterlist"
)
type ScopedSourceProgramFields struct{
    Domains sourcewriterlist.List[*Domain]
    Fields sourcewriterlist.List[*Field]
    Functions sourcewriterlist.List[*Function]
    Predicates sourcewriterlist.List[*Predicate]
    Methods sourcewriterlist.List[*Method]
    Extensions sourcewriterlist.List[ExtensionMember]
}
type scopedSourceProgramOwner struct{
    self *Program
    fields ScopedSourceProgramFields
    scope sourcewriterlist.List[Declaration]
    members sourcewriterlist.List[Member]
    domainsNames sourceProgramNameMap[*Domain]
    domainFunctionsNames sourceProgramNameMap[*DomainFunc]
    fieldsNames sourceProgramNameMap[*Field]
    functionsNames sourceProgramNameMap[*Function]
    predicatesNames sourceProgramNameMap[*Predicate]
    methodsNames sourceProgramNameMap[*Method]
    abstractUsage sourcewriterlist.List[*ConsistencyError]
    methodApplications sourcewriterlist.List[*ConsistencyError]
    functionApplications,predicateApplications sourcewriterlist.List[*ConsistencyError]
    domainApplications sourcewriterlist.List[*ConsistencyError]
    identifierErrors sourcewriterlist.List[*ConsistencyError]
    check sourcewriterlist.List[*ConsistencyError]
}
func ScopedSourceProgramMarked(p *Program)bool{return p!=nil&&p.sourceProgram!=nil}
func sourceProgramList[A,B any](v sourcewriterlist.List[A])sourcewriterlist.List[B]{
    w,known:=sourcewriterlist.CovariantView[A,B](v)
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"source Program List covariance"})};return w
}
func sourceProgramPrimary[A any](f ScopedSourceProgramFields)sourcewriterlist.List[A]{
    d:=sourceProgramList[*Domain,A](f.Domains)
    r:=sourcewriterlist.Concat(d,sourceProgramList[*Field,A](f.Fields))
    r=sourcewriterlist.Concat(r,sourceProgramList[*Function,A](f.Functions))
    r=sourcewriterlist.Concat(r,sourceProgramList[*Predicate,A](f.Predicates))
    r=sourcewriterlist.Concat(r,sourceProgramList[*Method,A](f.Methods))
    return sourcewriterlist.Concat(r,sourceProgramList[ExtensionMember,A](f.Extensions))
}
func sourceProgramListMatches[A any](list sourcewriterlist.List[A],native []A)bool{
    if !list.Known()||list.Len()!=len(native){return false}
    i,known:=0,true
    list.Each(func(x A){
        a,b:=reflect.ValueOf(x),reflect.ValueOf(native[i]);i++
        if !a.IsValid()||!b.IsValid()||a.Type()!=b.Type()||a.Kind()!=reflect.Pointer||a.IsNil()||b.IsNil()||a.Pointer()!=b.Pointer(){known=false}
    })
    return known
}
func NewScopedSourceProgram(f ScopedSourceProgramFields,pos Position,info Info,errT ErrorTrafo)(*Program,bool){
    if !f.Domains.Known()||!f.Fields.Known()||!f.Functions.Known()||!f.Predicates.Known()||!f.Methods.Known()||!f.Extensions.Known(){return nil,false}
    p:=&Program{domains:f.Domains.Values(),fields:f.Fields.Values(),functions:f.Functions.Values(),predicates:f.Predicates.Values(),methods:f.Methods.Values(),extensions:f.Extensions.Values(),pos:pos,info:info,errT:errT}
    p.InitSelf(p)
    scope:=sourceProgramPrimary[Declaration](f)
    declarations,known:=sourcewriterlist.FlatMapSeq(f.Domains,sourceProgramDomainDeclSeq)
    if !known{return nil,false}
    scope=sourcewriterlist.Concat(scope,declarations)
    members:=sourceProgramPrimary[Member](f)
    p.scopedDecls=scope.Values();p.members=members.Values()
    p.sourceProgram=&scopedSourceProgramOwner{self:p,fields:f,scope:scope,members:members}
    _,known=ScopedSourceProgramFieldsOf(p);return p,known
}
func ScopedSourceProgramFieldsOf(p *Program)(ScopedSourceProgramFields,bool){
    var no ScopedSourceProgramFields
    if !ScopedSourceProgramMarked(p)||p.Self()!=p{return no,false}
    o:=p.sourceProgram;f:=o.fields
    if o.self!=p||!sourceProgramListMatches(f.Domains,p.domains)||!sourceProgramListMatches(f.Fields,p.fields)||!sourceProgramListMatches(f.Functions,p.functions)||!sourceProgramListMatches(f.Predicates,p.predicates)||!sourceProgramListMatches(f.Methods,p.methods)||!sourceProgramListMatches(f.Extensions,p.extensions)||!sourceProgramListMatches(o.scope,p.scopedDecls)||!sourceProgramListMatches(o.members,p.members){return no,false}
    return f,true
}
func ScopedSourceProgramNodes(p *Program)(sourcewriterlist.List[Node],bool){
    f,known:=ScopedSourceProgramFieldsOf(p)
    if !known{return sourcewriterlist.List[Node]{},false}
    return sourceProgramPrimary[Node](f),true
}

// Program.scala24–35 and Rewritable.withMeta: constructor selected by
// the original caller before the actual lazy first-list children read.
// Use the selected typed source constructor once; the ordinary mirror
// would duplicate the eager scope/member construction from projections.
func sourceProgramMetadataSlot[A any](slot any,native []A,source sourcewriterlist.List[A])bool{
    actual,ok:=slot.([]A)
    return ok&&reflect.ValueOf(actual).Pointer()==reflect.ValueOf(native).Pointer()&&sourceProgramListMatches(source,actual)
}
func scopedSourceProgramWithMeta(p *Program,second []any)(*Program,bool){
    f,known:=ScopedSourceProgramFieldsOf(p)
    if !known||len(second)!=3{return nil,false}
    children:=p.Children()
    if len(children)!=6||
        !sourceProgramMetadataSlot(children[0],p.domains,f.Domains)||
        !sourceProgramMetadataSlot(children[1],p.fields,f.Fields)||
        !sourceProgramMetadataSlot(children[2],p.functions,f.Functions)||
        !sourceProgramMetadataSlot(children[3],p.predicates,f.Predicates)||
        !sourceProgramMetadataSlot(children[4],p.methods,f.Methods)||
        !sourceProgramMetadataSlot(children[5],p.extensions,f.Extensions){return nil,false}
    pos,ok:=second[0].(Position);if !ok{return nil,false}
    info,ok:=second[1].(Info);if !ok{return nil,false}
    trafo,ok:=second[2].(ErrorTrafo);if !ok{return nil,false}
    return NewScopedSourceProgram(f,pos,info,trafo)
}
