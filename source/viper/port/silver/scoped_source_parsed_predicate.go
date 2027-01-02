// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Program.scala365–393 parsed Predicate source List args and body
// Option; partial Translator signature actual null body.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/scalavalue"
 "gobra-direct/viper/rt"
)
type sourceParsedPredicateOwner struct{
 self *Predicate
 name string
 args sourcewriterlist.List[*LocalVarDecl]
 scope sourcewriterlist.List[Declaration]
 partial bool
 body sourceoption.Option[Exp]
 check sourcewriterlist.List[*ConsistencyError]
}
func sourceParsedPredicateMarked(x *Predicate)bool{return x!=nil&&x.sourceParsedPredicate!=nil}
func newSourceParsedPredicate(name string,args sourcewriterlist.List[*LocalVarDecl],body sourceoption.Option[Exp],partial bool,pos Position,info Info,errT ErrorTrafo)(*Predicate,bool){
 if !args.Known()||!sourcewriterlist.Forall(args,func(a *LocalVarDecl)bool{return a!=nil&&a.Self()==a})||partial==body.Known(){return nil,false}
 projected:=rt.None[Exp]()
 if !partial&&body.IsDefined(){v:=body.Get();if !sourcePureFunctionNodeOwned(v){return nil,false};projected=rt.Some(v)}
 x:=NewPredicate(name,args.Values(),projected,pos,info,errT)
 scope,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Declaration](args);if !known{return nil,false}
 x.sourceParsedPredicate=&sourceParsedPredicateOwner{self:x,name:name,args:args,scope:scope,partial:partial,body:body}
 _,known=sourceParsedPredicateFields(x);return x,known
}
func sourceParsedPredicateFields(x *Predicate)(*sourceParsedPredicateOwner,bool){
 if !sourceParsedPredicateMarked(x)||x.Self()!=x||ScopedSourcePredicateMarked(x){return nil,false}
 o:=x.sourceParsedPredicate
 if o.self!=x||o.name!=x.name||!sourceProgramListMatches(o.args,x.formalArgs)||!sourceProgramListMatches(o.scope,x.scopedDecls)||!sourcewriterlist.Forall(o.args,func(a *LocalVarDecl)bool{return a!=nil&&a.Self()==a}){return nil,false}
 same,known:=sourcewriterlist.Same(o.args,o.scope);if !known||!same{return nil,false}
 if o.partial{return o,!o.body.Known()&&x.body.IsEmpty()}
 if !o.body.Known()||o.body.IsEmpty()!=x.body.IsEmpty()||o.body.IsDefined()&&(!sourcePureFunctionNodeOwned(o.body.Get())||x.body.Get()!=o.body.Get()){return nil,false}
 return o,true
}
func sourceParsedPredicateOrPanic(x *Predicate)*sourceParsedPredicateOwner{
 o,known:=sourceParsedPredicateFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Predicate owner"})};return o
}
func sourceParsedPredicateComplete(x *Predicate)*sourceParsedPredicateOwner{
 o:=sourceParsedPredicateOrPanic(x);if o.partial{panic(SourceAnnotationInfoUnavailable{Stage:"actual partial source Predicate null body"})};return o
}
func sourceParsedPredicateNodeList(x *Predicate)sourcewriterlist.List[Node]{
 o:=sourceParsedPredicateComplete(x)
 args,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Node](o.args);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Predicate Nodes"})}
 if o.body.IsEmpty(){return sourcewriterlist.Concat(args,sourcewriterlist.Nil[Node]())}
 return sourcewriterlist.Concat(args,sourcewriterlist.Literal[Node](o.body.Get()))
}
func sourceParsedPredicateNodes(x *Predicate)[]Node{return sourceParsedPredicateNodeList(x).Values()}
func sourceParsedPredicateCheck(x *Predicate)[]*ConsistencyError{
 o:=sourceParsedPredicateComplete(x)
 native,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
    result,known:=sourcePredicateCheckBody(o.body);if !known{return nil,false}
    o.check=result;return result.Values(),true
 },func(native []*ConsistencyError)bool{return sourceProgramListMatches(o.check,native)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Predicate check"})};return native
}
func sourceParsedPredicateValid(x *Predicate)bool{
 o:=sourceParsedPredicateComplete(x)
 if o.body.IsEmpty(){return true}
 body:=o.body.Get()
 has,known:=sourcePredicateExists(body,func(n Node)bool{_,yes:=n.(PermExp);return yes},make(map[Node]bool))
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Predicate validity permission"})}
 if has{return false}
 has,known=sourcePredicateExists(o.body.Get(),func(n Node)bool{_,yes:=n.(*ForPerm);return yes},make(map[Node]bool))
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Predicate validity forperm"})};return !has
}
func sourceParsedPredicateHashCode(x *Predicate)int32{
 o:=sourceParsedPredicateComplete(x)
 return x.hashCode.Get(func()int32{
    name,known:=scalavalue.ScalaUTF16StringHash(x.name);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Predicate hash name"})}
    args,known:=sourcewriterlist.Hash(o.args,func(d *LocalVarDecl)(uint32,bool){return ScopedSourceFunctionChildHash(d)});if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Predicate hash args"})}
    body,known:=sourceAccessOptionHash(o.body,func(e Exp)(uint32,bool){return ScopedSourceFunctionChildHash(e)});if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Predicate hash body"})}
    h,known:=scalavalue.ScalaCaseClassValueHash("Predicate",name,args,body);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Predicate hash"})};return int32(h)
 })
}
func sourceParsedPredicateFragment(x *Predicate,pure bool)rt.Option[Exp]{
 o:=sourceParsedPredicateComplete(x)
 // Original body.flatMap, None no callback; Some returns actual
 // recursive source Option before final public native projection.
 if o.body.IsEmpty(){return rt.None[Exp]()}
 v,known:=sourcePredicateFragment(o.body.Get(),pure,make(map[Exp]bool))
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Predicate fragment"})}
 if v.IsEmpty(){return rt.None[Exp]()};return rt.Some(v.Get())
}
func sourceParsedPredicateWithMeta(x *Predicate,second []any)(*Predicate,bool){
 o,known:=sourceParsedPredicateFields(x);if !known||o.partial||len(second)!=3{return nil,false}
 c:=x.Children();if len(c)!=3||!sourceCallableNameSlot(c[0],x.name)||!sourceProgramMetadataSlot(c[1],x.formalArgs,o.args)||!sourceCallableOptionSlot(c[2],o.body){return nil,false}
 pos,ok:=second[0].(Position);if !ok{return nil,false}
 info,ok:=second[1].(Info);if !ok{return nil,false}
 trafo,ok:=second[2].(ErrorTrafo);if !ok{return nil,false}
 return newSourceParsedPredicate(x.name,o.args,o.body,false,pos,info,trafo)
}
