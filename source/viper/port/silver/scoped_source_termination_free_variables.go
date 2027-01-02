// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original Expressions.scala183–201 freeVariablesExcluding.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceFreeVariableResult struct{set scalachamp.Set[AbstractLocalVar];seq SourceDomainSeq[AbstractLocalVar]}
func sourceFreeVarOps()(*scalachamp.Ops[AbstractLocalVar],bool){
 known:=func(v AbstractLocalVar)bool{
    if !sourcePureFunctionNodeOwned(v){return false};switch v.(type){case *LocalVar,*Result:return sourceTerminationProductKnown(v);default:return false}
 }
 return scalachamp.NewOps(
    func(v AbstractLocalVar)(uint32,bool){if !known(v){return 0,false};return ScopedSourceFunctionChildHash(v)},
    func(a,b AbstractLocalVar)(bool,bool){if !known(a)||!known(b){return false,false};return sourceTerminationNodeEqual(a,b,make(map[sourceParsedNodePair]bool))},
    func(a,b AbstractLocalVar)(bool,bool){return a==b,known(a)&&known(b)},
 )
}
func sourceFreeVarToSet(s SourceDomainSeq[AbstractLocalVar],ops *scalachamp.Ops[AbstractLocalVar])(scalachamp.Set[AbstractLocalVar],bool){
 var no scalachamp.Set[AbstractLocalVar]
 if !s.known()||ops==nil{return no,false};if s.IsEmpty(){return scalachamp.Empty(ops,scalachamp.SetFactory)}
 b,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k||!sourceLibrarySeqForall(s,b.Add){return no,false}
 return b.Result(),true
}
func sourceFreeVariableUnion(a,b scalachamp.Set[AbstractLocalVar],ops *scalachamp.Ops[AbstractLocalVar])(scalachamp.Set[AbstractLocalVar],bool){
 var no scalachamp.Set[AbstractLocalVar]
 if !a.Valid()||!b.Valid()||a.Factory()!=scalachamp.SetFactory{return no,false} // HashSet specialized union held
 if a.Len()==0{
    // Original EmptySet generic concat uses View.Concat then Set.from.
    if b.Len()==0{return scalachamp.Empty(ops,scalachamp.SetFactory)}
    builder,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k||!b.Each(builder.Add){return no,false};return builder.Result(),true
 }
 r:=a
 if !b.Each(func(v AbstractLocalVar)bool{var k bool;r,k=r.Add(v);return k}){return no,false};return r,true
}
func sourceFreeQuantifierVariables(q QuantifiedExp)(SourceDomainSeq[*LocalVarDecl],bool){
 v,k:=sourceTerminationPrimarySlots(q);if !k||len(v)!=3{return SourceDomainSeq[*LocalVarDecl]{},false};return sourcePIMemberSeq[*LocalVarDecl](v[0])
}
func sourceFreeQuantifierSubExps(q QuantifiedExp)(SourceDomainSeq[Exp],bool){
 if scopedSourceLowerQuantifierMarked(q){v,k:=ScopedSourceQuantifiedSubExps(q);return SourceDomainSeqVector(v),k}
 v,k:=sourceParsedExpSubExps(q);return SourceDomainSeqList(v),k
}
func sourceFreeVarExcluding(e Exp,ignore scalachamp.Set[AbstractLocalVar],ops *scalachamp.Ops[AbstractLocalVar],active map[Node]bool)(scalachamp.Set[AbstractLocalVar],bool){
 var no scalachamp.Set[AbstractLocalVar]
 if !sourcePureFunctionNodeOwned(e)||!ignore.Valid()||ops==nil||active==nil{return no,false}
 lift:=func(n Node)(sourceoption.Option[*sourceFreeVariableResult],bool){
    empty:=sourceoption.None[*sourceFreeVariableResult]()
    switch v:=n.(type){
    case *Let:
       binding,bound,body:=v.Variable(),v.Exp(),v.Body()
       left,k:=sourceFreeVarExcluding(bound,ignore,ops,active);if !k{return empty,false}
       if binding==nil||binding.Self()!=binding{return empty,false}
       ignored,k:=ignore.Add(binding.LocalVar());if !k{return empty,false}
       right,k:=sourceFreeVarExcluding(body,ignored,ops,active);if !k{return empty,false}
       union,k:=sourceFreeVariableUnion(left,right,ops);if !k{return empty,false}
       return sourceoption.Some(&sourceFreeVariableResult{set:union}),true
    case QuantifiedExp:
       vars,k:=sourceFreeQuantifierVariables(v);if !k{return empty,false}
       locals,k:=sourceLibrarySeqMap(vars,func(d *LocalVarDecl)(AbstractLocalVar,bool){if d==nil||d.Self()!=d{return nil,false};v:=d.LocalVar();return v,sourcePureFunctionNodeOwned(v)});if !k{return empty,false}
       set,k:=sourceFreeVarToSet(locals,ops);if !k{return empty,false}
       ignored,k:=sourceFreeVariableUnion(ignore,set,ops);if !k{return empty,false}
       subs,k:=sourceFreeQuantifierSubExps(v);if !k{return empty,false}
       check:=func(e Exp)(scalachamp.Set[AbstractLocalVar],bool){return sourceFreeVarExcluding(e,ignored,ops,active)}
       var seq SourceDomainSeq[AbstractLocalVar]
       if subs.list.Known(){r,k:=sourcewriterlist.FlatMapListSetQualified(subs.list,check);if !k{return empty,false};seq=SourceDomainSeqList(r)}else{
          var values []AbstractLocalVar
          for i:=0;i<subs.vector.Len();i++{r,k:=check(subs.vector.At(i));if !k||!r.Each(func(v AbstractLocalVar)bool{values=append(values,v);return true}){return empty,false}}
          r,k:=sourcewritervec.BuildFrom(subs.vector,values);if !k{return empty,false};seq=SourceDomainSeqVector(r)
       }
       return sourceoption.Some(&sourceFreeVariableResult{seq:seq}),true
    case AbstractLocalVar:
       switch v.(type){case *LocalVar,*Result:default:return empty,false}
       // Original AbstractLocalVar(_) extractor Some(name), then
       // independent guard; a bound var with false guard falls through.
       name:=sourceoption.Some(v.Name());if !name.Known(){return empty,false}
       member,k:=ignore.Contains(v);if !k{return empty,false}
       if !member{return sourceoption.Some(&sourceFreeVariableResult{seq:SourceDomainSeqList(sourcewriterlist.Literal[AbstractLocalVar](v))}),true}
    }
    return empty,true
 }
 roots:=sourcewriterlist.Literal[Node](e)
 collected,k:=sourcewriterlist.FlatMapSeq(roots,func(n Node)(sourcewriterlist.List[*sourceFreeVariableResult],sourcewritervec.SourceWriterEffectVector[*sourceFreeVariableResult],bool){
    v,k:=sourceTerminationShallow(n,lift,active);return v.list,v.vector,k&&v.known()
 });if !k{return no,false}
 // Original shallowCollect complete then independent flatten then toSet.
 flat,k:=sourcewriterlist.FlattenSourceIterable(collected,func(r *sourceFreeVariableResult,f func(AbstractLocalVar)bool)bool{
    if r==nil{return false};if r.set.Valid(){return r.set.Each(f)};return sourceLibrarySeqForall(r.seq,f)
 });if !k{return no,false};return sourceFreeVarToSet(SourceDomainSeqList(flat),ops)
}
func sourceTerminationFreeVariables(e Exp)(scalachamp.Set[AbstractLocalVar],bool){
 var no scalachamp.Set[AbstractLocalVar]
 ops,k:=sourceFreeVarOps();if !k{return no,false}
 ignore,k:=scalachamp.Empty(ops,scalachamp.SetFactory);if !k{return no,false}
 return sourceFreeVarExcluding(e,ignore,ops,make(map[Node]bool))
}
