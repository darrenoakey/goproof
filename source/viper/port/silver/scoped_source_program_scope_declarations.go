// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Program.scala219–233 actual selected scope declaration pass,
// independent HashMap.empty/updated and source CHAMP concat.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/scalavalue"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceProgramDeclarationMap=scalachamp.Map[string,Declaration]
func sourceProgramDeclarationKnown(d Declaration)bool{n,ok:=d.(Node);return ok&&sourcePureFunctionNodeOwned(n)}
func sourceProgramDeclarationOps()(*scalachamp.MapOps[string,Declaration],bool){
 keys,known:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,SourceCauseStringEqual,func(a,b string)(bool,bool){return false,false})
 if !known{return nil,false}
 return scalachamp.NewMapOps(keys,func(a,b Declaration)(bool,bool){if !sourceProgramDeclarationKnown(a)||!sourceProgramDeclarationKnown(b){return false,false};return a==b,true})
}
func sourceProgramDeclarationGet(m sourceProgramDeclarationMap,name string)(sourceoption.Option[Declaration],bool){
 no:=sourceoption.None[Declaration]()
 if !m.Valid(){return no,false}
 v,found,known:=m.Get(name);if !known{return no,false}
 if !found{return no,true}
 if !sourceProgramDeclarationKnown(v){return no,false}
 return sourceoption.Some(v),true
}
func sourceProgramScopeDeclarations(sc Scope)(SourceDomainSeq[Declaration],bool){
 var no SourceDomainSeq[Declaration]
 switch x:=sc.(type){
 case *Program:
    if _,known:=ScopedSourceProgramFieldsOf(x);!known{return no,false}
    return SourceDomainSeqList(x.sourceProgram.scope),true
 case *Field,*NamedDomainAxiom,*AnonymousDomainAxiom:
    if !sourcePureFunctionNodeOwned(sc.(Node)){return no,false}
    return SourceDomainSeqList(sourcewriterlist.Nil[Declaration]()),true
 case *Domain:
    if _,_,known:=scopedSourceDomainFields(x);!known{return no,false}
    return SourceDomainSeqList(sourcewriterlist.Nil[Declaration]()),true
 case *DomainFunc:
    if !scopedSourceDomainFuncKnown(x){return no,false};o:=x.sourceDomainFunc
    if o.vector{return SourceDomainSeqVector(o.scope),true};return SourceDomainSeqList(o.listScope),true
 case *Function:
    if x.sourcePIMixedFunction!=nil{o,k:=sourcePIMixedFunctionFields(x);if !k{return no,false};return SourceDomainSeqVector(o.scope),true}
    if ScopedSourceGlobalFunctionMarked(x){o,k:=scopedSourceGlobalFunctionFields(x);if !k{return no,false};return SourceDomainSeqList(o.scope),true}
    if ScopedSourcePureFunctionMarked(x){v,k:=ScopedSourcePureFunctionScope(x);return SourceDomainSeqVector(v),k}
    if _,known:=ScopedSourceLibraryFunctionFieldsOf(x);!known{return no,false}
    return SourceDomainSeqList(x.sourceLibraryFunction.scope),true
 case *Predicate:
    if ScopedSourcePredicateMarked(x){v,k:=ScopedSourcePredicateScope(x);return SourceDomainSeqVector(v),k}
    o,known:=sourceParsedPredicateFields(x);if !known||o.partial{return no,false}
    return SourceDomainSeqList(o.scope),true
 case *Method:
    if x.sourceTerminationMethod!=nil{o,k:=sourceTerminationMethodFields(x);if !k{return no,false};return SourceDomainSeqVector(o.scope),true}
    if ScopedSourceDefaultMethodMarked(x){v,k:=ScopedSourceDefaultMethodScope(x);return SourceDomainSeqVector(v),k}
    if ScopedSourceLibraryMethodMarked(x){if _,k:=ScopedSourceLibraryMethodFieldsOf(x);!k{return no,false};return SourceDomainSeqList(x.sourceLibraryMethod.scope),true}
    o,known:=sourceParsedMethodFields(x);if !known||o.partial{return no,false}
    return SourceDomainSeqList(o.scope),true
 case *Seqn:
    if x.sourceTerminationSeqn!=nil{return sourceTerminationMixedSeqnScope(x)}
    if sourceGeneratedSeqnScopeMarked(x){return sourceGeneratedSeqnScopedDecls(x)}
    if _,known:=sourceParsedSeqnFieldsOf(x);!known{return no,false}
    _=sourceParsedSeqnScope(x)
    return SourceDomainSeqList(x.sourceParsedSeqn.scope),x.sourceParsedSeqn.scope.Known()
 case *Let:
    o,k:=sourceSilverLetFields(x);if !k{return no,false};return SourceDomainSeqList(o.scope),true
 case *ForPerm:
    o,known:=sourceForPermFields(x);if !known{return no,false};return SourceDomainSeqList(o.scope),true
 case *Forall,*Exists:
    q:=sc.(QuantifiedExp)
    if ScopedSourceLibraryQuantifierMarked(q){o,known:=sourceLibraryQuantifierFields(q);if !known{return no,false};return o.scope,o.scope.known()}
    v,k:=ScopedSourceLowerQuantifiedDecls(q);return SourceDomainSeqVector(v),k
 case *Quasihavocall:
    o,known:=sourceParsedHavocFields(x);if !known{return no,false};return SourceDomainSeqList(o.scope),true
 default:return no,false
 }
}
type sourceProgramDeclaredBinding struct{name string;declaration Declaration}
func sourceProgramScopeDeclare(sc Scope,outer sourceProgramDeclarationMap,ops *scalachamp.MapOps[string,Declaration])(sourceProgramDeclarationMap,sourcewriterlist.List[*ConsistencyError],bool){
 var no sourceProgramDeclarationMap;var noErrors sourcewriterlist.List[*ConsistencyError]
 // Original separate immutable.HashMap.empty then errors Seq.empty.
 newMap,known:=scalachamp.EmptyMap(ops,scalachamp.HashMapFactory);if !known||!outer.Valid(){return no,noErrors,false}
 errors:=sourcewriterlist.Nil[*ConsistencyError]()
 var declarations SourceDomainSeq[Declaration]
 var legacy *scopedSourceOutlineSeqnVectors
 if x,ok:=sc.(*Seqn);ok&&x.sourceOutlineVectors!=nil{
    o,_,k:=sourceOutlineLegacyScopedDecls(x);if !k{return no,noErrors,false};legacy=o
 }else{
    v,k:=sourceProgramScopeDeclarations(sc);if !k||!v.known(){return no,noErrors,false};declarations=v
 }
 visit:=func(d Declaration)bool{
    if !sourceProgramDeclarationKnown(d){return false}
    valid,known:=sourceValidUserDefinedIdentifier(Consistency,d.Name());if !known{return false}
    if !valid{errors=sourcewriterlist.AppendOne(errors,NewConsistencyError(fmt.Sprintf("%s is not a valid identifier.",d.Name()),d.Pos()))}
    found,known:=sourceProgramDeclarationGet(newMap,d.Name());if !known{return false}
    if found.IsDefined(){errors=sourcewriterlist.AppendOne(errors,NewConsistencyError(fmt.Sprintf("Duplicate identifier `%s` found.",d.Name()),d.Pos()));return true}
    pair:=&sourceProgramDeclaredBinding{d.Name(),d}
    newMap,known=newMap.Updated(pair.name,pair.declaration);return known
 }
 if legacy!=nil{for _,d:=range legacy.declarations.values{if !visit(d){return no,noErrors,false}}}else if declarations.list.Known(){if !sourcewriterlist.Forall(declarations.list,visit){return no,noErrors,false}}else{for i:=0;i<declarations.vector.Len();i++{if !visit(declarations.vector.At(i)){return no,noErrors,false}}}
 merged,_,known:=scalachamp.MapConcat(outer,newMap)
 if !known{return no,noErrors,false};return merged,errors,true
}
