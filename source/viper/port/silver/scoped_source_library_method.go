// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Program.scala404–455 actual selected Closure proofIterator abstract
// List/Nil Method fields and original eager scope.Check List.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
 "gobra-direct/viper/deps/scalavalue"
 "gobra-direct/viper/rt"
)
type ScopedSourceLibraryMethodFields struct{
 Args,Returns sourcewriterlist.List[*LocalVarDecl]
 Pres,Posts sourcewriterlist.List[Exp]
 Body sourceoption.Option[*Seqn]
}
type scopedSourceLibraryMethodOwner struct{
 self *Method
 name string
 fields ScopedSourceLibraryMethodFields
 scope sourcewriterlist.List[Declaration]
 canonicalVector sourcewritervec.SourceWriterEffectVector[Stmt] // actual shared runtime Vector0 capability, not a Method field
 check,returnCheck sourcewriterlist.List[*ConsistencyError]
}
func ScopedSourceLibraryMethodMarked(x *Method)bool{return x!=nil&&x.sourceLibraryMethod!=nil}
func sourceLibraryMethodInputs(f ScopedSourceLibraryMethodFields)bool{
 return f.Args.Known()&&f.Args.IsEmpty()&&f.Returns.Known()&&f.Returns.Len()==1&&f.Pres.Known()&&f.Pres.Len()==1&&f.Posts.Known()&&f.Posts.IsEmpty()&&f.Body.Known()&&f.Body.IsEmpty()&&
 sourcewriterlist.Forall(f.Returns,func(d *LocalVarDecl)bool{return d!=nil&&d.Self()==d})&&sourcewriterlist.Forall(f.Pres,func(e Exp)bool{
    t,ok:=e.(*DecreasesTuple);if !ok{return false}
    fields,known:=sourceDecreasesFields(t);return known&&fields.tuple.list.Known()&&fields.tuple.list.IsEmpty()&&fields.cond.IsEmpty()
 })
}
func NewScopedSourceLibraryMethod(name string,f ScopedSourceLibraryMethodFields,canonical sourcewritervec.SourceWriterEffectVector[Stmt],pos Position,info Info,errT ErrorTrafo)(*Method,bool){
 if !sourceLibraryMethodInputs(f)||!canonical.Known()||canonical.Len()!=0{return nil,false}
 // Actual scope after construction fields, args ++ returns then
 // labels on actual Body None returns Nil (no traversal).
 x:=&Method{name:name,formalArgs:f.Args.Values(),formalReturns:f.Returns.Values(),pres:f.Pres.Values(),posts:f.Posts.Values(),body:rt.None[*Seqn]()}
 x.pos,x.info,x.errT=pos,info,errT;x.InitSelf(x)
 args,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Declaration](f.Args);if !known{return nil,false}
 returns,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Declaration](f.Returns);if !known{return nil,false}
 scope:=sourcewriterlist.Concat(args,returns)
 labels:=sourcewriterlist.Nil[Declaration]()
 scope=sourcewriterlist.Concat(scope,labels)
 x.scopedDecls=scope.Values()
 x.sourceLibraryMethod=&scopedSourceLibraryMethodOwner{self:x,name:name,fields:f,scope:scope,canonicalVector:canonical}
 _,known=ScopedSourceLibraryMethodFieldsOf(x);return x,known
}
func ScopedSourceLibraryMethodFieldsOf(x *Method)(ScopedSourceLibraryMethodFields,bool){
 var no ScopedSourceLibraryMethodFields
 if !ScopedSourceLibraryMethodMarked(x)||x.Self()!=x||x.sourceDefaultMethod!=nil||x.sourceOutlineVectors!=nil||x.sourceParsedMethod!=nil{return no,false}
 o:=x.sourceLibraryMethod;f:=o.fields
 if o.self!=x||o.name!=x.name||!o.canonicalVector.Known()||o.canonicalVector.Len()!=0||!sourceLibraryMethodInputs(f)||!sourceProgramListMatches(f.Args,x.formalArgs)||!sourceProgramListMatches(f.Returns,x.formalReturns)||
 !sourceProgramListMatches(f.Pres,x.pres)||!sourceProgramListMatches(f.Posts,x.posts)||!sourceProgramListMatches(o.scope,x.scopedDecls)||!x.body.IsEmpty(){return no,false}
 same,known:=sourcewriterlist.Same(f.Returns,o.scope)
 if !known||!same{return no,false};return f,true
}
func sourceLibraryMethodOrPanic(x *Method)ScopedSourceLibraryMethodFields{
 f,known:=ScopedSourceLibraryMethodFieldsOf(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source library Method fields"})};return f
}
func sourceLibraryMethodNodes(x *Method)(sourcewriterlist.List[Node],bool){
 var no sourcewriterlist.List[Node]
 f,known:=ScopedSourceLibraryMethodFieldsOf(x);if !known{return no,false}
 args,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Node](f.Args);if !known{return no,false}
 returns,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Node](f.Returns);if !known{return no,false}
 nodes:=sourcewriterlist.Concat(args,returns)
 pres,known:=sourcewriterlist.CovariantView[Exp,Node](f.Pres);if !known{return no,false}
 nodes=sourcewriterlist.Concat(nodes,pres)
 posts,known:=sourcewriterlist.CovariantView[Exp,Node](f.Posts);if !known{return no,false}
 nodes=sourcewriterlist.Concat(nodes,posts)
 return sourcewriterlist.Concat(nodes,sourcewriterlist.Nil[Node]()),true
}
func sourceLibraryMethodHash(x *Method,f ScopedSourceLibraryMethodFields)(uint32,bool){
 name,known:=scalavalue.ScalaUTF16StringHash(x.name);if !known{return 0,false}
 args,known:=sourcewriterlist.Hash(f.Args,func(d *LocalVarDecl)(uint32,bool){return ScopedSourceFunctionChildHash(d)});if !known{return 0,false}
 returns,known:=sourcewriterlist.Hash(f.Returns,func(d *LocalVarDecl)(uint32,bool){return ScopedSourceFunctionChildHash(d)});if !known{return 0,false}
 pres,known:=sourcewriterlist.Hash(f.Pres,func(e Exp)(uint32,bool){return ScopedSourceFunctionChildHash(e)});if !known{return 0,false}
 posts,known:=sourcewriterlist.Hash(f.Posts,func(e Exp)(uint32,bool){return ScopedSourceFunctionChildHash(e)});if !known{return 0,false}
 var body uint32
 if !f.Body.Known(){return 0,false}
 if f.Body.IsEmpty(){body,known=scalavalue.ScalaCaseClassValueHash("None")}else{
    bodyHash,k:=scopedSourceMethodStmtHash(f.Body.Get(),make(map[Node]bool));if !k{return 0,false}
    body,known=scalavalue.ScalaCaseClassValueHash("Some",bodyHash)
 }
 if !known{return 0,false}
 return scalavalue.ScalaCaseClassValueHash("Method",name,args,returns,pres,posts,body)
}
func sourceLibraryMethodWithMeta(x *Method,second []any)(*Method,bool){
 f,known:=ScopedSourceLibraryMethodFieldsOf(x);if !known||len(second)!=3{return nil,false}
 c:=x.Children();if len(c)!=6{return nil,false}
 name,ok:=c[0].(string);if !ok||name!=x.name||!sourceProgramMetadataSlot(c[1],x.formalArgs,f.Args)||!sourceProgramMetadataSlot(c[2],x.formalReturns,f.Returns)||
 !sourceProgramMetadataSlot(c[3],x.pres,f.Pres)||!sourceProgramMetadataSlot(c[4],x.posts,f.Posts){return nil,false}
 body,ok:=c[5].(rt.Option[*Seqn]);if !ok||!body.IsEmpty(){return nil,false}
 pos,ok:=second[0].(Position);if !ok{return nil,false}
 info,ok:=second[1].(Info);if !ok{return nil,false}
 trafo,ok:=second[2].(ErrorTrafo);if !ok{return nil,false}
 return NewScopedSourceLibraryMethod(name,f,x.sourceLibraryMethod.canonicalVector,pos,info,trafo)
}
func sourceLibraryMethodReturnCheck(x *Method,f ScopedSourceLibraryMethodFields)sourcewriterlist.List[*ConsistencyError]{
 return sourceListMethodReturnCheck(x,f,&x.sourceLibraryMethod.returnCheck)
}
func sourceListMethodReturnCheck(x *Method,f ScopedSourceLibraryMethodFields,retained *sourcewriterlist.List[*ConsistencyError])sourcewriterlist.List[*ConsistencyError]{
 actual,known:=x.checkReturnsNotUsedInPreconditions.GetQualified(func()([]*ConsistencyError,bool){
    result,k:=sourceMethodReturnCheckFrom(SourceDomainSeqList(f.Pres),SourceDomainSeqList(f.Returns));if !k{return nil,false}
    *retained=result;return result.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(*retained,v)})
 if !known||!sourceProgramListMatches(*retained,actual){panic(SourceAnnotationInfoUnavailable{Stage:"actual source library Method returns check"})};return *retained
}
func sourceLibraryMethodCheck(x *Method)[]*ConsistencyError{
 f:=sourceLibraryMethodOrPanic(x);o:=x.sourceLibraryMethod
 return sourceListMethodCheck(x,f,&o.check,&o.returnCheck)
}
func sourceListMethodCheck(x *Method,f ScopedSourceLibraryMethodFields,check,returns *sourcewriterlist.List[*ConsistencyError])[]*ConsistencyError{
 actual,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
    result,k:=sourceContractErrorsList(f.Pres,sourceContractPreList);if !k{return nil,false}
    post,k:=sourceContractErrorsList(f.Posts,sourceContractPostList);if !k{return nil,false}
    result=sourcewriterlist.Concat(result,post)
    postResult,k:=sourceContractErrorsList(f.Posts,func(p Exp)(sourcewriterlist.List[*ConsistencyError],bool){
        return sourceContractNoClassError(p,func(n Node)bool{_,ok:=n.(*Result);return ok},"Method postconditions must have no result variables.")
    });if !k{return nil,false}
    result=sourcewriterlist.Concat(result,postResult)
    // Original body.fold(Seq.empty)(checkNoArgsReassigned): actual
    // by-name Nil branch only on None, source selected callback on Some.
    var bodyErrors sourcewriterlist.List[*ConsistencyError]
    if f.Body.IsEmpty(){bodyErrors=sourcewriterlist.Nil[*ConsistencyError]()}else{
        actual,known:=sourceParsedMethodNoArgsReassigned(f.Args,f.Body.Get());if !known{return nil,false}
        bodyErrors=actual
    }
    result=sourcewriterlist.Concat(result,bodyErrors)
    decls:=sourcewriterlist.Concat(f.Args,f.Returns)
    typeErrors:=sourcewriterlist.Nil[*ConsistencyError]()
    if !sourcewriterlist.Forall(decls,func(d *LocalVarDecl)bool{return d.Typ().IsConcrete()}){typeErrors=sourcewriterlist.Literal(NewConsistencyError("Formal args and returns must have concrete types.",x.Pos()))}
    result=sourcewriterlist.Concat(result,typeErrors)
    perms,k:=sourceContractErrorsList(sourcewriterlist.Concat(f.Pres,f.Posts),sourceContractNoPermForpermList);if !k{return nil,false}
    result=sourcewriterlist.Concat(result,perms)
    result=sourcewriterlist.Concat(result,sourceListMethodReturnCheck(x,f,returns))
    contracts:=sourcewriterlist.Concat(f.Pres,f.Posts)
    all,known:=sourcewriterlist.CovariantView[Exp,Node](contracts);if !known{return nil,false}
    bodySeq:=sourcewriterlist.Nil[Node]();if f.Body.IsDefined(){bodySeq=sourcewriterlist.Literal[Node](f.Body.Get())}
    all=sourcewriterlist.Concat(all,bodySeq)
    wild,k:=sourcewriterlist.FlatMapSeq(all,func(e Node)(sourcewriterlist.List[*ConsistencyError],sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){
        v,k:=sourceContractWildcardUsage(e,false);return v,sourcewritervec.SourceWriterEffectVector[*ConsistencyError]{},k
    });if !k{return nil,false}
    result=sourcewriterlist.Concat(result,wild)
    *check=result;return result.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(*check,v)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source library Method check"})};return actual
}

func sourceLibraryMethodLabels(x *Method)[]*Label{return sourcewriterlist.Nil[*Label]().Values()}

func sourceLibraryMethodAssumeFalse(x *Method)*Seqn{
 _=sourceLibraryMethodOrPanic(x)
 o:=x.sourceLibraryMethod
 result,known:=x.bodyOrAssume.GetQualified(func()(*Seqn,bool){
    // Actual None branch only now constructs fresh dependency info,
    // Inhale(FalseLit), Vector(Inhale) and independent Vector.empty.
    return scopedSourceNewAssumeFalseBodyFromVector(o.canonicalVector)
 },scopedSourceMethodAssumeFalseBodyAdmitted)
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source library Method bodyOrAssumeFalse"})};return result
}
