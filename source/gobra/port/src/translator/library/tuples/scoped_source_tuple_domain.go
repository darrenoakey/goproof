// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual TuplesImpl.scala56–141 Range.map source IndexedSeq Vector,
// strict separate typeVar/decl/var and getter maps, both eager axioms
// before conditional List, and mixed Domain/DomainType source fields.
// Actual mixed Forall fields retained; ordinary runtime/backing held.
package tuples
import(
    "fmt"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/translator/names"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
    vpr "gobra-direct/viper/silver"
)
func sourceTupleRangeMap[A any](arity int,f func(int)A)in.SourceDesugarResultVector[A]{
    if int64(arity)!=int64(int32(arity)){panic(in.ScopedLookupTableUnavailable{Stage:"source Tuple arity Int"})}
    size:=arity;if size<0{size=0}
    out:=make([]A,size)
    for i:=range out{out[i]=f(i)}
    return in.NewSourceDesugarResultVectorFromMappedResult(out)
}
func sourceTupleMap[A,B any](v in.SourceDesugarResultVector[A],f func(A)B)in.SourceDesugarResultVector[B]{
    out:=make([]B,v.Len());for i:=range out{out[i]=f(v.At(i))}
    return in.NewSourceDesugarResultVectorFromMappedResult(out)
}
func sourceTupleRequireDomainFunc(f *vpr.DomainFunc,known bool)*vpr.DomainFunc{
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual tuple source DomainFunc"})};return f
}
func(t *TuplesImpl)addSourceNTuplesDomain(arity int){
    name:=fmt.Sprintf("%s%d",names.TupleDomain,arity)
    typeVars:=sourceTupleRangeMap(arity,func(i int)*vpr.TypeVar{return vpr.NewTypeVar(fmt.Sprintf("T%d",i))})
    decls:=sourceTupleRangeMap(arity,func(i int)*vpr.LocalVarDecl{return vpr.NewLocalVarDecl(fmt.Sprintf("t%d",i),typeVars.At(i),np,ni,nt)})
    vars:=sourceTupleMap(decls,func(d *vpr.LocalVarDecl)vpr.Exp{return d.LocalVar()})
    // Actual typeVars.zip(typeVars) strict fresh source Tuple2 before
    // the distinct toMap builder. The Type covariance keeps the same
    // actual tuple objects and their ordered key/value fields.
    tuples:=make([]*vpr.ScopedSourceTypeBinding,typeVars.Len())
    for i:=range tuples{tuples[i]=vpr.NewScopedSourceTypeBinding(typeVars.At(i),typeVars.At(i))}
    zipped:=in.NewSourceDesugarResultVectorFromMappedResult(tuples)
    mapOwner,known:=vpr.NewScopedSourceDomainTypeMapN(zipped.SourceEffects())
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual Tuple source typeVarMap"})}
    domainTyp,known:=vpr.NewScopedSourceVectorDomainType(name,mapOwner,typeVars.SourceEffects())
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual Tuple source DomainType"})}
    domainDecl:=vpr.NewLocalVarDecl("p",domainTyp,np,ni,nt)
    domainVar:=domainDecl.LocalVar()
    tuple:=sourceTupleRequireDomainFunc(vpr.NewScopedSourceDomainFuncVector(fmt.Sprintf("tuple%d",arity),decls.SourceEffects(),domainTyp,np,ni,name,nt))
    getters:=sourceTupleRangeMap(arity,func(i int)*vpr.DomainFunc{
        getterName:=fmt.Sprintf("get%dof%d",i,arity)
        args:=sourcewriterlist.Literal(domainDecl)
        return sourceTupleRequireDomainFunc(vpr.NewScopedSourceDomainFuncList(getterName,args,typeVars.At(i),false,np,ni,name,nt))
    })
    // Original eager both axioms (even arity zero).
    nTuple:=sourceTupleMapNApp(tuple,vpr.SourceDomainSeqVector(vars.SourceEffects()),mapOwner)
    eqs:=sourceTupleRangeMap(arity,func(i int)vpr.Exp{
        return vpr.NewEqCmp(sourceTupleMapNApp(getters.At(i),vpr.SourceDomainSeqList(sourcewriterlist.Literal[vpr.Exp](nTuple)),mapOwner),vars.At(i),np,ni,nt)
    })
    getOver:=vpr.NewNamedDomainAxiom(fmt.Sprintf("getter_over_tuple%d",arity),sourceTupleForall(vpr.SourceDomainSeqVector(decls.SourceEffects()),vpr.SourceDomainSeqList(sourcewriterlist.Literal(sourceTupleTrigger(sourcewriterlist.Literal[vpr.Exp](nTuple)))),sourceTupleBigAnd(eqs.SourceEffects())),np,ni,name,nt)
    apps:=sourceTupleMap(getters,func(f *vpr.DomainFunc)vpr.Exp{return sourceTupleMapNApp(f,vpr.SourceDomainSeqList(sourcewriterlist.Literal[vpr.Exp](domainVar)),mapOwner)})
    tupleOverName:=fmt.Sprintf("tuple%d_over_getter",arity)
    forallVars:=sourcewriterlist.Literal(domainDecl)
    triggers:=sourceTupleMap(apps,func(e vpr.Exp)*vpr.Trigger{return sourceTupleTrigger(sourcewriterlist.Literal[vpr.Exp](e))})
    tupleOver:=vpr.NewNamedDomainAxiom(tupleOverName,sourceTupleForall(vpr.SourceDomainSeqList(forallVars),vpr.SourceDomainSeqVector(triggers.SourceEffects()),vpr.NewEqCmp(sourceTupleMapNApp(tuple,vpr.SourceDomainSeqVector(apps.SourceEffects()),mapOwner),domainVar,np,ni,nt)),np,ni,name,nt)
    axioms:=sourcewriterlist.Nil[vpr.DomainAxiom]()
    if arity!=0{axioms=sourcewriterlist.Literal[vpr.DomainAxiom](getOver,tupleOver)}
    // Original independent positive Vector prepend.
    functions:=in.NewSourceDesugarResultVectorFromMappedResult(append([]*vpr.DomainFunc{tuple},getters.Values()...))
    domain,known:=vpr.NewScopedSourceMixedDomain(name,vpr.ScopedSourceMixedDomainFields{Functions:vpr.SourceDomainSeqVector(functions.SourceEffects()),Axioms:vpr.SourceDomainSeqList(axioms),TypVars:vpr.SourceDomainSeqVector(typeVars.SourceEffects())},np,ni,nt)
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual tuple mixed Domain"})}
    // Existing registry projection; source update key carriers held.
    t.domains[arity]=domain
    t.constructors[arity]=tuple
    for i:=0;i<getters.Len();i++{t.getters[getterKey{i,arity}]=getters.At(i)}
    t.generatedDomains=&tupleDomainCons{head:domain,tail:t.generatedDomains}
}

func sourceTupleMapNApp(f *vpr.DomainFunc,args vpr.SourceDomainSeq[vpr.Exp],types vpr.ScopedSourceDomainTypeMapN)*vpr.DomainFuncApp{
    result,known:=vpr.ScopedSourceDomainAppMapNApply(f,args,types,np,ni,nt)
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source Tuple DomainFuncApp"})};return result
}
func sourceTupleTrigger(terms sourcewriterlist.List[vpr.Exp])*vpr.Trigger{
    result,known:=vpr.ScopedSourceNewLibraryTrigger(terms,np,ni,nt)
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source Tuple Trigger"})};return result
}

func sourceTupleForall(vars vpr.SourceDomainSeq[*vpr.LocalVarDecl],triggers vpr.SourceDomainSeq[*vpr.Trigger],body vpr.Exp)*vpr.Forall{
    result,known:=vpr.ScopedSourceNewMixedLibraryForall(vars,triggers,body,np,ni,nt)
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source Tuple Forall"})};return result
}
// Pinned Silicon Utils.scala28–32,119–126: selected AST BigAnd
// constructor only. The eager unit argument precedes isEmpty;
// positive actual Vector maps all identity callbacks before reduceLeft.
func sourceTupleBigAnd(eqs sourcewritervec.SourceWriterEffectVector[vpr.Exp])vpr.Exp{
    unit:=vpr.Exp(vpr.NewTrueLit(vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos))
    if !eqs.Known(){panic(in.ScopedLookupTableUnavailable{Stage:"actual source Tuple BigAnd"})}
    if eqs.Len()==0{return unit}
    mapped,known:=sourcewritervec.Map(eqs,func(e vpr.Exp)(vpr.Exp,bool){return e,true})
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source Tuple BigAnd map"})}
    result:=mapped.At(0)
    for i:=1;i<mapped.Len();i++{result=vpr.NewAnd(result,mapped.At(i),result.Pos(),result.Info(),vpr.NoTrafos)}
    return result
}
