// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual DefaultGlobalVarEncoding.scala synthesized DecreasesWildcard(None)
// and Function List primary fields, original eager scope and selected
// hash/Nodes/abstract/recursive/pure observations.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/rt"
)
type sourceGlobalWildcardOwner struct{self *DecreasesWildcard;condition sourceoption.Option[Exp];check sourcewriterlist.List[*ConsistencyError];prettyDoc *sourcePrettyDoc}
func NewScopedSourceGlobalWildcard(pos Position,info Info,errT ErrorTrafo)*DecreasesWildcard{
    condition:=sourceoption.None[Exp]()
    x:=NewDecreasesWildcard(rt.None[Exp](),pos,info,errT)
    x.sourceGlobalWildcard=&sourceGlobalWildcardOwner{self:x,condition:condition}
    return x
}
func sourceGlobalWildcardKnown(x *DecreasesWildcard)bool{
    if x==nil||x.Self()!=x||x.sourceGlobalWildcard==nil||x.sourceMeasure!=nil{return false}
    o:=x.sourceGlobalWildcard
    return o.self==x&&o.condition.Known()&&o.condition.IsEmpty()&&x.condition.IsEmpty()
}
type sourceGlobalFunctionOwner struct{
    self *Function;name string;typ Type
    args sourcewriterlist.List[*LocalVarDecl]
    pres,posts sourcewriterlist.List[Exp]
    body sourceoption.Option[Exp]
    scope sourcewriterlist.List[Declaration]
    check sourcewriterlist.List[*ConsistencyError]
}
func ScopedSourceGlobalFunctionMarked(x *Function)bool{return x!=nil&&x.sourceGlobalFunction!=nil}
func NewScopedSourceGlobalFunction(name string,typ Type,measure *DecreasesWildcard,pos Position,info Info,errT ErrorTrafo)(*Function,bool){
    if !sourcePureFunctionNodeOwned(typ)||!sourceGlobalWildcardKnown(measure){return nil,false}
    args:=sourcewriterlist.Nil[*LocalVarDecl]()
    pres:=sourcewriterlist.Cons[Exp](measure,sourcewriterlist.Nil[Exp]())
    posts:=sourcewriterlist.Nil[Exp]()
    body:=sourceoption.None[Exp]()
    scope:=sourceProgramList[*LocalVarDecl,Declaration](args)
    x:=NewFunction(name,args.Values(),typ,pres.Values(),posts.Values(),rt.None[Exp](),pos,info,errT)
    x.sourceGlobalFunction=&sourceGlobalFunctionOwner{self:x,name:name,typ:typ,args:args,pres:pres,posts:posts,body:body,scope:scope}
    _,known:=scopedSourceGlobalFunctionFields(x);return x,known
}
func scopedSourceGlobalFunctionFields(x *Function)(*sourceGlobalFunctionOwner,bool){
    if !ScopedSourceGlobalFunctionMarked(x)||x.Self()!=x||x.sourcePureFunction!=nil||x.sourceLibraryFunction!=nil||x.sourceParsedFunctionSignature!=nil{return nil,false}
    o:=x.sourceGlobalFunction
    if o.self!=x||o.name!=x.name||o.typ!=x.typ||!sourcePureFunctionNodeOwned(o.typ)||!sourceProgramListMatches(o.args,x.formalArgs)||!sourceProgramListMatches(o.pres,x.pres)||!sourceProgramListMatches(o.posts,x.posts)||!sourceProgramListMatches(o.scope,x.scopedDecls)||!o.body.Known()||!o.body.IsEmpty()||!x.body.IsEmpty(){return nil,false}
    if !o.args.IsEmpty()||!o.posts.IsEmpty()||!o.scope.IsEmpty()||o.pres.Len()!=1{return nil,false}
    term,ok:=x.pres[0].(*DecreasesWildcard)
    if !ok||!sourceGlobalWildcardKnown(term){return nil,false}
    return o,true
}
func sourceGlobalFunctionOrPanic(x *Function)*sourceGlobalFunctionOwner{
    f,known:=scopedSourceGlobalFunctionFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source global Function fields"})};return f
}
func sourceGlobalFunctionNodes(x *Function)sourcewriterlist.List[Node]{
    f:=sourceGlobalFunctionOrPanic(x)
    args:=sourceProgramList[*LocalVarDecl,Node](f.args)
    pres:=sourceProgramList[Exp,Node](f.pres)
    posts:=sourceProgramList[Exp,Node](f.posts)
    nodes:=sourcewriterlist.Concat(args,pres)
    nodes=sourcewriterlist.Concat(nodes,posts)
    nodes=sourcewriterlist.Concat(nodes,sourcewriterlist.Nil[Node]()) // None.toSeq
    // Actual Typed independent singleton and concat.
    return sourcewriterlist.Concat(nodes,sourcewriterlist.Cons[Node](f.typ,sourcewriterlist.Nil[Node]()))
}
// The original Function.check is independent of the constructor
// callsite. This carrier retains the original List/Option fields.
func sourceGlobalFunctionCheck(x *Function)[]*ConsistencyError{
    o:=sourceGlobalFunctionOrPanic(x)
    result,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
       f:=ScopedSourceLibraryFunctionFields{Args:o.args,Pres:o.pres,Posts:o.posts,Body:o.body}
       check,k:=sourceLibraryFunctionCheckResult(x,f);if !k{return nil,false}
       o.check=check;return check.Values(),true
    },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.check,v)})
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source global Function check"})};return result
}
func sourceGlobalFunctionHash(f *sourceGlobalFunctionOwner)(uint32,bool){
    name,known:=scalavalue.ScalaUTF16StringHash(f.name);if !known{return 0,false}
    args:=scalavalue.ScalaStrictSeqValueHash(nil)
    typ,known:=SourceTypeHash(f.typ);if !known{return 0,false}
    var measure uint32
    f.pres.Each(func(e Exp){
        term,ok:=e.(*DecreasesWildcard);if !ok||!sourceGlobalWildcardKnown(term){known=false;return}
        none,ok:=scalavalue.ScalaCaseClassValueHash("None");if !ok{known=false;return}
        measure,known=scalavalue.ScalaCaseClassValueHash("DecreasesWildcard",none)
    })
    if !known{return 0,false}
    pres:=scalavalue.ScalaStrictSeqValueHash([]uint32{measure})
    posts:=scalavalue.ScalaStrictSeqValueHash(nil)
    body,known:=scalavalue.ScalaCaseClassValueHash("None");if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("Function",name,args,typ,pres,posts,body)
}
