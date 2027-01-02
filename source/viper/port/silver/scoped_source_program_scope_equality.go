// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Program.scala219–274 actual stable scope equality. The selected
// generated concrete primary products are independent of parsed ones.
package silver
import("reflect";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/sourcewriterlist")
func sourceProgramScopeProductAdmitted(n Node)bool{
 if !sourcePureFunctionNodeOwned(n){return false}
 switch x:=n.(type){
 case *DecreasesWildcard:if sourceGlobalWildcardKnown(x){return true}
 case *Domain:_,_,k:=scopedSourceDomainFields(x);return k
 case *DomainFunc:return scopedSourceDomainFuncKnown(x)
 case *Function:
    if ScopedSourceGlobalFunctionMarked(x){_,k:=scopedSourceGlobalFunctionFields(x);return k}
    if ScopedSourcePureFunctionMarked(x){_,k:=ScopedSourcePureFunctionFieldsOf(x);return k}
 case *Predicate:
    if ScopedSourcePredicateMarked(x){_,k:=ScopedSourcePredicateFieldsOf(x);return k}
 case *Method:
    if x.sourceTerminationMethod!=nil{_,k:=sourceTerminationMethodFields(x);return k}
    if ScopedSourceDefaultMethodMarked(x){_,k:=ScopedSourceDefaultMethodFieldsOf(x);return k}
    if ScopedSourceLibraryMethodMarked(x){_,k:=ScopedSourceLibraryMethodFieldsOf(x);return k}
 case *Label:
    if sourceGeneratedLabelMarked(x){_,k:=sourceGeneratedLabelInvs(x);return k}
 case *Seqn:
    if x.sourceTerminationSeqn!=nil{_,k:=sourceTerminationSeqnFields(x);return k}
    if x.sourceOutlineVectors!=nil{_,k:=sourceTransitiveOutlineLegacyFields(x);return k}
    if sourceGeneratedSeqnScopeMarked(x){_,_,k:=sourceGeneratedSeqnScopeFields(x);return k}
 }
 return sourceParsedProductAdmitted(n)
}
func sourceProgramScopeVecEqual[A Node](a,b sourcewritervec.SourceWriterEffectVector[A],eq func(Node,Node)(bool,bool))(bool,bool){
 return scopedSourceMethodCallVectorEqual(a,b,func(a,b A)(bool,bool){return eq(a,b)})
}
func sourceProgramScopeNodeEqual(a,b Node,active map[sourceParsedNodePair]bool)(bool,bool){
 if !sourceProgramScopeProductAdmitted(a)||!sourceProgramScopeProductAdmitted(b){return false,false}
 if reflect.TypeOf(a)!=reflect.TypeOf(b){return false,true}
 if a==b{return true,true}
 pair:=sourceParsedNodePair{a,b};if active[pair]{return false,false};active[pair]=true;defer delete(active,pair)
 eq:=func(a,b Node)(bool,bool){return sourceProgramScopeNodeEqual(a,b,active)}
 expEq:=func(a,b Exp)(bool,bool){return eq(a,b)}
 switch x:=a.(type){
 case *DecreasesWildcard:
    y:=b.(*DecreasesWildcard);if sourceGlobalWildcardKnown(x)||sourceGlobalWildcardKnown(y){if !sourceGlobalWildcardKnown(x)||!sourceGlobalWildcardKnown(y){return false,false};return true,true}
 case *Domain:
    y:=b.(*Domain);u,uo,uk:=scopedSourceDomainFields(x);v,vo,vk:=scopedSourceDomainFields(y);if !uk||!vk{return false,false}
    same,k:=SourceCauseStringEqual(x.name,y.name);if !k||!same{return same,k}
    same,k=sourceDomainRewriteEqual(u.Functions,v.Functions,eq);if !k||!same{return same,k}
    same,k=sourceDomainRewriteEqual(u.Axioms,v.Axioms,eq);if !k||!same{return same,k}
    same,k=sourceDomainRewriteEqual(u.TypVars,v.TypVars,eq);if !k||!same{return same,k}
    return sourceInterpretationOptionEqual(uo,vo)
 case *DomainFunc:
    y:=b.(*DomainFunc);u,v:=x.sourceDomainFunc,y.sourceDomainFunc
    if u.parsed&&v.parsed{return sourceParsedNodeEqual(a,b)}
    if x.unique!=y.unique{return false,true}
    same,k:=SourceCauseStringEqual(x.name,y.name);if !k||!same{return same,k}
    if u.parsed!=v.parsed||u.vector!=v.vector{return false,false}
    if u.vector{same,k=sourceProgramScopeVecEqual(u.arguments,v.arguments,eq)}else{same,k=sourceParsedListEqual(u.listArgs,v.listArgs,eq)}
    if !k||!same{return same,k}
    same,k=eq(x.typ,y.typ);if !k||!same{return same,k}
    if sourceoption.Same(u.interpretation,v.interpretation){return true,true}
    if u.interpretation.IsEmpty()||v.interpretation.IsEmpty(){return false,true}
    return SourceCauseStringEqual(u.interpretation.Get(),v.interpretation.Get())
 case *Function:
    y:=b.(*Function)
    if ScopedSourceGlobalFunctionMarked(x)!=ScopedSourceGlobalFunctionMarked(y)||ScopedSourcePureFunctionMarked(x)!=ScopedSourcePureFunctionMarked(y){
       // Both owners validated above; original first-list name may
       // decide inequality before demand of mixed Seq field equality.
       same,k:=SourceCauseStringEqual(x.name,y.name);if !k||!same{return same,k};return false,false
    }
    if ScopedSourceGlobalFunctionMarked(x)||ScopedSourceGlobalFunctionMarked(y){
       u,uk:=scopedSourceGlobalFunctionFields(x);v,vk:=scopedSourceGlobalFunctionFields(y);if !uk||!vk{return false,false}
       same,k:=SourceCauseStringEqual(u.name,v.name);if !k||!same{return same,k}
       same,k=sourceParsedListEqual(u.args,v.args,eq);if !k||!same{return same,k}
       same,k=eq(u.typ,v.typ);if !k||!same{return same,k}
       same,k=sourceParsedListEqual(u.pres,v.pres,eq);if !k||!same{return same,k}
       same,k=sourceParsedListEqual(u.posts,v.posts,eq);if !k||!same{return same,k}
       return sourceAccessOptionEqual(u.body,v.body,expEq)
    }
    if ScopedSourcePureFunctionMarked(x)||ScopedSourcePureFunctionMarked(y){
       u,uk:=ScopedSourcePureFunctionFieldsOf(x);v,vk:=ScopedSourcePureFunctionFieldsOf(y);if !uk||!vk{return false,false}
       same,k:=SourceCauseStringEqual(x.name,y.name);if !k||!same{return same,k}
       same,k=sourceProgramScopeVecEqual(u.Args,v.Args,eq);if !k||!same{return same,k}
       same,k=eq(x.typ,y.typ);if !k||!same{return same,k}
       same,k=sourceProgramScopeVecEqual(u.Pres,v.Pres,eq);if !k||!same{return same,k}
       same,k=sourceProgramScopeVecEqual(u.Posts,v.Posts,eq);if !k||!same{return same,k}
       return sourceAccessOptionEqual(u.Body,v.Body,expEq)
    }
 case *Predicate:
    y:=b.(*Predicate)
    if ScopedSourcePredicateMarked(x)!=ScopedSourcePredicateMarked(y){
       same,k:=SourceCauseStringEqual(x.name,y.name);if !k||!same{return same,k};return false,false
    }
    if ScopedSourcePredicateMarked(x)||ScopedSourcePredicateMarked(y){
       u,uk:=ScopedSourcePredicateFieldsOf(x);v,vk:=ScopedSourcePredicateFieldsOf(y);if !uk||!vk{return false,false}
       same,k:=SourceCauseStringEqual(x.name,y.name);if !k||!same{return same,k}
       same,k=sourceProgramScopeVecEqual(u.Args,v.Args,eq);if !k||!same{return same,k}
       return sourceAccessOptionEqual(u.Body,v.Body,expEq)
    }
 case *Method:
    y:=b.(*Method)
    if x.sourceTerminationMethod!=nil||y.sourceTerminationMethod!=nil{return sourceTerminationMixedMethodScopeEqual(x,y,eq)}
    if ScopedSourceDefaultMethodMarked(x)!=ScopedSourceDefaultMethodMarked(y)||ScopedSourceLibraryMethodMarked(x)!=ScopedSourceLibraryMethodMarked(y){
       same,k:=SourceCauseStringEqual(x.name,y.name);if !k||!same{return same,k};return false,false
    }
    if ScopedSourceDefaultMethodMarked(x)||ScopedSourceDefaultMethodMarked(y){
       u,uk:=ScopedSourceDefaultMethodFieldsOf(x);v,vk:=ScopedSourceDefaultMethodFieldsOf(y);if !uk||!vk{return false,false}
       same,k:=SourceCauseStringEqual(x.name,y.name);if !k||!same{return same,k}
       same,k=sourceProgramScopeVecEqual(u.Args,v.Args,eq);if !k||!same{return same,k}
       same,k=sourceProgramScopeVecEqual(u.Returns,v.Returns,eq);if !k||!same{return same,k}
       same,k=sourceProgramScopeVecEqual(u.Pres,v.Pres,eq);if !k||!same{return same,k}
       same,k=sourceProgramScopeVecEqual(u.Posts,v.Posts,eq);if !k||!same{return same,k}
       return sourceMethodBodyEqual(u.Body,v.Body,eq)
    }
    if ScopedSourceLibraryMethodMarked(x)||ScopedSourceLibraryMethodMarked(y){
       u,uk:=ScopedSourceLibraryMethodFieldsOf(x);v,vk:=ScopedSourceLibraryMethodFieldsOf(y);if !uk||!vk{return false,false}
       same,k:=SourceCauseStringEqual(x.name,y.name);if !k||!same{return same,k}
       same,k=sourceParsedListEqual(u.Args,v.Args,eq);if !k||!same{return same,k}
       same,k=sourceParsedListEqual(u.Returns,v.Returns,eq);if !k||!same{return same,k}
       same,k=sourceParsedListEqual(u.Pres,v.Pres,eq);if !k||!same{return same,k}
       same,k=sourceParsedListEqual(u.Posts,v.Posts,eq);if !k||!same{return same,k}
       return sourceMethodBodyEqual(u.Body,v.Body,eq)
    }
 case *Label:
    y:=b.(*Label)
    if sourceGeneratedLabelMarked(x)||sourceGeneratedLabelMarked(y){
       same,k:=SourceCauseStringEqual(x.name,y.name);if !k||!same{return same,k}
       u,uk:=sourceGeneratedLabelInvs(x);v,vk:=sourceGeneratedLabelInvs(y);if !uk||!vk{return false,false}
       // Actual marked invariant collections are canonical empty.
       return u.IsEmpty()&&v.IsEmpty(),true
    }
 case *Seqn:
    y:=b.(*Seqn)
    if x.sourceTerminationSeqn!=nil||y.sourceTerminationSeqn!=nil{return sourceTerminationSeqnEqual(x,y,eq)}
    if x.sourceOutlineVectors!=nil||y.sourceOutlineVectors!=nil{
       u,uk:=sourceTransitiveOutlineLegacyFields(x);v,vk:=sourceTransitiveOutlineLegacyFields(y)
       if !uk||!vk{
          // Independently retained generated writer Vector length can
          // decide inequality before element equality, without claiming
          // mixed legacy/lower reference correspondence.
          if uk&&sourceGeneratedSeqnScopeMarked(y){s,_,k:=sourceGeneratedSeqnScopeFields(y);if k&&len(u.statements.values)!=s.Len(){return false,true}}
          if vk&&sourceGeneratedSeqnScopeMarked(x){s,_,k:=sourceGeneratedSeqnScopeFields(x);if k&&s.Len()!=len(v.statements.values){return false,true}}
          return false,false
       }
       if u.statements.id!=v.statements.id{
          if len(u.statements.values)!=len(v.statements.values){return false,true}
          for i,a:=range u.statements.values{same,k:=eq(a,v.statements.values[i]);if !k||!same{return same,k}}
       }
       if u.declarations.id==v.declarations.id{return true,true}
       if len(u.declarations.values)!=len(v.declarations.values){return false,true}
       for i,a:=range u.declarations.values{
          an,ak:=a.(Node);bn,bk:=v.declarations.values[i].(Node);if !ak||!bk{return false,false}
          same,k:=eq(an,bn);if !k||!same{return same,k}
       }
       return true,true
    }
    if sourceGeneratedSeqnScopeMarked(x)||sourceGeneratedSeqnScopeMarked(y){
       us,ud,uk:=sourceGeneratedSeqnScopeFields(x);vs,vd,vk:=sourceGeneratedSeqnScopeFields(y);if !uk||!vk{return false,false}
       same,k:=sourceProgramScopeVecEqual(us,vs,eq);if !k||!same{return same,k}
       if ud.list.Known()!=vd.list.Known(){return false,false}
       if ud.list.Known(){u,k:=sourcewriterlist.NarrowView[Declaration,*LocalVarDecl](ud.list);v,vk:=sourcewriterlist.NarrowView[Declaration,*LocalVarDecl](vd.list);if !k||!vk{return false,false};return sourceParsedListEqual(u,v,eq)}
       u,k:=sourcewritervec.NarrowView[Declaration,*LocalVarDecl](ud.vector);v,vk:=sourcewritervec.NarrowView[Declaration,*LocalVarDecl](vd.vector);if !k||!vk{return false,false};return sourceProgramScopeVecEqual(u,v,eq)
    }
 case *Forall,*Exists:return ScopedSourceQuantifiedProductEqual(a.(QuantifiedExp),b.(QuantifiedExp),eq)
 }
 return sourceParsedNodeEqual(a,b)
}
