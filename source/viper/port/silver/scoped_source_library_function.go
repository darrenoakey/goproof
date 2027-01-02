// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Conditions/Slice/Embedding library Function concrete List
// fields and body Option, Program.scala465–493 source primary fields.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/scalavalue"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
 "gobra-direct/viper/rt"
)
type ScopedSourceLibraryFunctionFields struct{
 Args sourcewriterlist.List[*LocalVarDecl]
 Pres,Posts sourcewriterlist.List[Exp]
 Body sourceoption.Option[Exp]
}
type scopedSourceLibraryFunctionOwner struct{
 self *Function
 name string
 typ Type
 fields ScopedSourceLibraryFunctionFields
 scope sourcewriterlist.List[Declaration]
 check sourcewriterlist.List[*ConsistencyError]
}
func ScopedSourceLibraryFunctionMarked(f *Function)bool{return f!=nil&&f.sourceLibraryFunction!=nil}
func sourceLibraryFunctionInputs(typ Type,f ScopedSourceLibraryFunctionFields)bool{
 return sourcePureFunctionNodeOwned(typ)&&f.Args.Known()&&f.Pres.Known()&&f.Posts.Known()&&f.Body.Known()&&
 sourcewriterlist.Forall(f.Args,func(d *LocalVarDecl)bool{return d!=nil&&d.Self()==d})&&
 sourcewriterlist.Forall(f.Pres,sourcePureFunctionNodeOwnedExp)&&sourcewriterlist.Forall(f.Posts,sourcePureFunctionNodeOwnedExp)&&
 (f.Body.IsEmpty()||sourcePureFunctionNodeOwned(f.Body.Get()))
}
func NewScopedSourceLibraryFunction(name string,typ Type,f ScopedSourceLibraryFunctionFields,pos Position,info Info,errT ErrorTrafo)(*Function,bool){
 if !sourceLibraryFunctionInputs(typ,f){return nil,false}
 projected:=rt.None[Exp]()
 if f.Body.IsDefined(){projected=rt.Some(f.Body.Get())}
 x:=NewFunction(name,f.Args.Values(),typ,f.Pres.Values(),f.Posts.Values(),projected,pos,info,errT)
 scope,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Declaration](f.Args);if !known{return nil,false}
 x.sourceLibraryFunction=&scopedSourceLibraryFunctionOwner{self:x,name:name,typ:typ,fields:f,scope:scope}
 _,known=ScopedSourceLibraryFunctionFieldsOf(x);return x,known
}
func ScopedSourceLibraryFunctionFieldsOf(x *Function)(ScopedSourceLibraryFunctionFields,bool){
 var no ScopedSourceLibraryFunctionFields
 if !ScopedSourceLibraryFunctionMarked(x)||x.Self()!=x||x.sourceGlobalFunction!=nil||x.sourcePureFunction!=nil||x.sourceParsedFunctionSignature!=nil{return no,false}
 o:=x.sourceLibraryFunction;f:=o.fields
 if o.self!=x||o.name!=x.name||o.typ!=x.typ||!sourceLibraryFunctionInputs(x.typ,f)||!sourceProgramListMatches(f.Args,x.formalArgs)||
    !sourceProgramListMatches(f.Pres,x.pres)||!sourceProgramListMatches(f.Posts,x.posts)||!sourceProgramListMatches(o.scope,x.scopedDecls){return no,false}
 same,known:=sourcewriterlist.Same(f.Args,o.scope);if !known||!same{return no,false}
 if x.body.IsEmpty()!=f.Body.IsEmpty()||x.body.IsDefined()&&x.body.Get()!=f.Body.Get(){return no,false}
 return f,true
}
func sourceLibraryFunctionOrPanic(x *Function)ScopedSourceLibraryFunctionFields{
 f,known:=ScopedSourceLibraryFunctionFieldsOf(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source library Function fields"})};return f
}
func sourceLibraryFunctionNodes(x *Function)(sourcewriterlist.List[Node],bool){
 var no sourcewriterlist.List[Node]
 f,known:=ScopedSourceLibraryFunctionFieldsOf(x);if !known{return no,false}
 args,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Node](f.Args);if !known{return no,false}
 pres,known:=sourcewriterlist.CovariantView[Exp,Node](f.Pres);if !known{return no,false}
 nodes:=sourcewriterlist.Concat(args,pres)
 posts,known:=sourcewriterlist.CovariantView[Exp,Node](f.Posts);if !known{return no,false}
 nodes=sourcewriterlist.Concat(nodes,posts)
 if f.Body.IsEmpty(){
    nodes=sourcewriterlist.Concat(nodes,sourcewriterlist.Nil[Node]())
 }else{
    // Original implicit Option->Iterable.single, not a List, so
    // the actual List++ generic iterator has a fresh positive result.
    view:=&sourceDecreasesSingleIterable{value:f.Body.Get()}
    mapped,known:=sourceDomainAppMapNAppend(SourceDomainSeqList(nodes),[]Node{view.value})
    if !known{return no,false};nodes=mapped.list
 }
 return sourcewriterlist.Concat(nodes,sourcewriterlist.Literal[Node](x.typ)),true
}
func sourceLibraryFunctionHash(x *Function,f ScopedSourceLibraryFunctionFields)(uint32,bool){
 name,known:=scalavalue.ScalaUTF16StringHash(x.name);if !known{return 0,false}
 a,known:=sourcewriterlist.Hash(f.Args,func(d *LocalVarDecl)(uint32,bool){return ScopedSourceFunctionChildHash(d)});if !known{return 0,false}
 typ,known:=SourceTypeHash(x.typ);if !known{return 0,false}
 p,known:=sourcewriterlist.Hash(f.Pres,func(e Exp)(uint32,bool){return ScopedSourceFunctionChildHash(e)});if !known{return 0,false}
 post,known:=sourcewriterlist.Hash(f.Posts,func(e Exp)(uint32,bool){return ScopedSourceFunctionChildHash(e)});if !known{return 0,false}
 body,known:=sourceAccessOptionHash(f.Body,func(e Exp)(uint32,bool){return ScopedSourceFunctionChildHash(e)});if !known{return 0,false}
 return scalavalue.ScalaCaseClassValueHash("Function",name,a,typ,p,post,body)
}
func sourceLibraryFunctionWithMeta(x *Function,second []any)(*Function,bool){
 f,known:=ScopedSourceLibraryFunctionFieldsOf(x);if !known||len(second)!=3{return nil,false}
 c:=x.Children();if len(c)!=6{return nil,false}
 name,ok:=c[0].(string);if !ok||name!=x.name||!sourceProgramMetadataSlot(c[1],x.formalArgs,f.Args){return nil,false}
 typ,ok:=c[2].(Type);if !ok||typ!=x.typ||!sourceProgramMetadataSlot(c[3],x.pres,f.Pres)||!sourceProgramMetadataSlot(c[4],x.posts,f.Posts){return nil,false}
 body,ok:=c[5].(rt.Option[Exp]);if !ok||body.IsEmpty()!=f.Body.IsEmpty()||body.IsDefined()&&body.Get()!=f.Body.Get(){return nil,false}
 pos,ok:=second[0].(Position);if !ok{return nil,false}
 info,ok:=second[1].(Info);if !ok{return nil,false}
 trafo,ok:=second[2].(ErrorTrafo);if !ok{return nil,false}
 return NewScopedSourceLibraryFunction(name,typ,f,pos,info,trafo)
}

func sourceLibraryFunctionContracts(f ScopedSourceLibraryFunctionFields)sourcewriterlist.List[Exp]{
 return sourcewriterlist.Concat(f.Pres,f.Posts)
}
func sourceLibraryFunctionError(message string,pos Position)sourcewriterlist.List[*ConsistencyError]{
 return sourcewriterlist.Literal(NewConsistencyError(message,pos))
}
func sourceLibraryFunctionBodyCheck(e Exp)sourcewriterlist.List[*ConsistencyError]{
 result:=sourcewriterlist.Nil[*ConsistencyError]()
 appendError:=func(s string){result=sourcewriterlist.Concat(result,sourceLibraryFunctionError(s,e.Pos()))}
 if !Consistency.NoOld(e){appendError("Old expressions are not allowed in functions bodies.")}
 if !Consistency.NoResult(e){appendError("Result expressions are not allowed in functions bodies.")}
 if !Consistency.NoForPerm(e){appendError("Function bodies are not allowed to contain forperm expressions")}
 if !Consistency.NoPerm(e){appendError("Function bodies are not allowed to contain perm expressions")}
 var pure sourcewriterlist.List[*ConsistencyError]
 if !e.IsPure(){pure=sourceLibraryFunctionError(fmt.Sprintf("%s is non pure and appears where only pure expressions are allowed.",rt.Str(e)),e.Pos())}else{pure=sourcewriterlist.Nil[*ConsistencyError]()}
 return sourcewriterlist.Concat(result,pure)
}
func sourceLibraryFunctionFormalDistinct(args sourcewriterlist.List[*LocalVarDecl])(sourcewriterlist.List[*LocalVarDecl],bool){
 var no sourcewriterlist.List[*LocalVarDecl]
 ops,known:=scalachamp.NewOps(
    func(d *LocalVarDecl)(uint32,bool){return ScopedSourceFunctionChildHash(d)},
    func(a,b *LocalVarDecl)(bool,bool){
        if a==nil||b==nil||a.Self()!=a||b.Self()!=b{return false,false}
        if a==b{return true,true}
        same,known:=SourceCauseStringEqual(a.Name(),b.Name());if !known||!same{return same,known}
        return SourceCauseTypeEqual(a.Typ(),b.Typ(),make(map[SourceCauseTypePair]bool))
    },
    func(a,b *LocalVarDecl)(bool,bool){if a==nil||b==nil||a.Self()!=a||b.Self()!=b{return false,false};return a==b,true},
 )
 if !known{return no,false}
 values,known:=scalachamp.SourceStrictListDistinct(args.Values(),ops);if !known{return no,false}
 return sourcewriterlist.Literal(values...),true
}
func sourceLibraryFunctionCheckResult(x *Function,f ScopedSourceLibraryFunctionFields)(sourcewriterlist.List[*ConsistencyError],bool){
 result,known:=sourceContractErrorsList(f.Posts,func(p Exp)(sourcewriterlist.List[*ConsistencyError],bool){
    return sourceContractNoOldError(p,"Function post-conditions must not have old expressions.")
 });if !known{return result,false}
 perms,k:=sourceContractErrorsList(sourceLibraryFunctionContracts(f),sourceContractNoPermForpermList);if !k{return result,false}
 result=sourcewriterlist.Concat(result,perms)
 all:=sourceLibraryFunctionContracts(f)
 bodySeq:=sourcewriterlist.Nil[Exp]()
 if f.Body.IsDefined(){bodySeq=sourcewriterlist.Literal(f.Body.Get())}
 all=sourcewriterlist.Concat(all,bodySeq)
 wild,k:=sourceContractErrorsList(all,func(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){return sourceContractWildcardUsage(e,true)});if !k{return result,false}
 result=sourcewriterlist.Concat(result,wild)
 bodyType:=sourcewriterlist.Nil[*ConsistencyError]()
 if f.Body.IsDefined(){ok,k:=sourceSingletonDomainSubtype(f.Body.Get().Typ(),x.typ);if !k{return result,false};if !ok{bodyType=sourceLibraryFunctionError("Type of function body must match function type.",x.Pos())}}
 result=sourcewriterlist.Concat(result,bodyType)
 permPost,k:=sourceContractErrorsList(f.Posts,sourceContractNoPermPostList);if !k{return result,false}
 result=sourcewriterlist.Concat(result,permPost)
 pre,k:=sourceContractErrorsList(f.Pres,sourceContractPreList);if !k{return result,false}
 result=sourcewriterlist.Concat(result,pre)
 post,k:=sourceContractErrorsList(f.Posts,sourceContractPostList);if !k{return result,false}
 result=sourcewriterlist.Concat(result,post)
 permissionPost,k:=sourceContractErrorsList(f.Posts,func(p Exp)(sourcewriterlist.List[*ConsistencyError],bool){
    ok,k:=sourceContractNoPermissions(p);return sourceContractError(ok,k,func()string{return "Function post-conditions must not contain permissions."},p.Pos)
 });if !k{return result,false}
 result=sourcewriterlist.Concat(result,permissionPost)
 bodyCheck:=sourcewriterlist.Nil[*ConsistencyError]()
 if f.Body.IsDefined(){var k bool;bodyCheck,k=sourceContractBodyList(f.Body.Get());if !k{return result,false}}
 result=sourcewriterlist.Concat(result,bodyCheck)
 distinct,known:=sourceLibraryFunctionFormalDistinct(f.Args);if !known{return result,false}
 duplicateCheck:=sourcewriterlist.Nil[*ConsistencyError]()
 if distinct.Len()!=f.Args.Len(){duplicateCheck=sourceLibraryFunctionError("There must be no duplicates in formal args.",x.Pos())}
 result=sourcewriterlist.Concat(result,duplicateCheck)
 errors:=sourcewriterlist.Nil[*ConsistencyError]()
 if !sourcewriterlist.Forall(f.Pres,func(pre Exp)bool{
    visitor:=&sourcePredicateWandVisitor{active:make(map[Node]bool),onWand:func(m *MagicWand){errors=sourcewriterlist.Concat(errors,sourceLibraryFunctionError("Magic wands are not supported in function's preconditions.",m.Pos()))}}
    return visitor.visit(pre)
 }){return result,false}
 return sourcewriterlist.Concat(result,errors),true
}
func sourceLibraryFunctionCheck(x *Function)[]*ConsistencyError{
 f:=sourceLibraryFunctionOrPanic(x);o:=x.sourceLibraryFunction
 result,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
    check,known:=sourceLibraryFunctionCheckResult(x,f);if !known{return nil,false}
    o.check=check;return check.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.check,v)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source library Function check"})};return result
}
func sourceLibraryFunctionContains(f ScopedSourceLibraryFunctionFields,test func(Exp)bool)bool{
 mapped:=sourcewriterlist.Map(sourceLibraryFunctionContracts(f),test)
 return !sourcewriterlist.Forall(mapped,func(b bool)bool{return !b})
}
func sourceLibraryFunctionBodyContains(f ScopedSourceLibraryFunctionFields,test func(Exp)bool)bool{
 var mapped sourceoption.Option[bool]
 if f.Body.IsEmpty(){mapped=sourceoption.None[bool]()}else{mapped=sourceoption.Some(test(f.Body.Get()))}
 return mapped.IsDefined()&&mapped.Get()
}
func sourceLibraryFunctionValid(x *Function)bool{
 f:=sourceLibraryFunctionOrPanic(x)
 if sourceLibraryFunctionContains(f,func(e Exp)bool{return Node_Contains2[*MagicWand](e)}){return false}
 if sourceLibraryFunctionBodyContains(f,func(e Exp)bool{return Node_Contains2[*MagicWand](e)}){return false}
 if sourceLibraryFunctionContains(f,func(e Exp)bool{return Node_Contains2[*CurrentPerm](e)}){return false}
 if sourceLibraryFunctionBodyContains(f,func(e Exp)bool{return Node_Contains2[*CurrentPerm](e)}){return false}
 if sourceLibraryFunctionContains(f,func(e Exp)bool{return Node_Contains2[*ForPerm](e)}){return false}
 if sourceLibraryFunctionBodyContains(f,func(e Exp)bool{return Node_Contains2[*ForPerm](e)}){return false}
 return true
}
func sourceLibraryFunctionRecursive(x *Function)bool{
 f:=sourceLibraryFunctionOrPanic(x)
 return x.isRecursive.Get(func()bool{
    if f.Body.IsEmpty(){return false}
    return Node_ExistsDefined(f.Body.Get(),func(n Node)(struct{},bool){
        app,ok:=n.(*FuncApp);if !ok{return struct{}{},false}
        name:=app.Funcname()
        if ScopedSourceFuncAppListMarked(app){if _,known:=ScopedSourceFuncAppListArgs(app);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source library Function recursive List args"})}}else if ScopedSourceFuncAppVectorMarked(app){if _,known:=ScopedSourceFuncAppArgs(app);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source library Function recursive args"})}}else{_ = app.Args()}
        same,known:=SourceCauseStringEqual(x.name,name);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source library Function recursive name"})}
        return struct{}{},same
    })
 })
}
func sourceLibraryFunctionPure(x *Function)bool{
 f:=sourceLibraryFunctionOrPanic(x)
 return x.isPure.Get(func()bool{return sourcewriterlist.Forall(f.Pres,func(e Exp)bool{return e.IsPure()})})
}
