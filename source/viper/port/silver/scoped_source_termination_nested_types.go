// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original NestedPredicates.scala97–104.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceNestedFormalTypes(f *DomainFunc)(SourceDomainSeq[Type],bool){
 var no SourceDomainSeq[Type]
 if !scopedSourceDomainFuncKnown(f){return no,false}
 o:=f.sourceDomainFunc
 // Original complete formalArgs.map(_.typ), including unnamed
 // parsed formal arguments and independently of params length.
 if o.parsed{
    r,k:=sourcewriterlist.MapQualified(o.parsedArgs,func(a sourceParsedDomainFuncArg)(Type,bool){t:=a.Typ();return t,sourcePureFunctionNodeOwned(t)})
    return SourceDomainSeqList(r),k
 }
 fn:=func(a *LocalVarDecl)(Type,bool){t:=a.Typ();return t,sourcePureFunctionNodeOwned(t)}
 if !o.vector{r,k:=sourcewriterlist.MapQualified(o.listArgs,fn);return SourceDomainSeqList(r),k}
 r,k:=sourcewritervec.Map(o.arguments,fn);return SourceDomainSeqVector(r),k
}
func sourceNestedRelationTypeMap(b *NestedPredicatesBase)(*sourceTerminationTypeListMap,bool){
 o,k:=sourceNestedPredicatesFields(b);if !k{return nil,false}
 // Actual program getter before nestedFunc demand, then findDomain.
 program:=o.self.Program()
 if _,k:=ScopedSourceProgramFieldsOf(program);!k{return nil,false}
 nested,k:=sourceNestedPredicateFunction(b);if !k||nested.IsEmpty(){return nil,false}
 domainName:=nested.Get().DomainName()
 program.DomainsByName()
 domain:=sourceProgramNameGet(&program.sourceProgram.domainsNames,domainName);if domain.IsEmpty(){return nil,false}
 f,_,k:=scopedSourceDomainFields(domain.Get());if !k{return nil,false}
 params:=f.TypVars
 // Original independent nestedFunc.get then complete formal map.
 nested,k=sourceNestedPredicateFunction(b);if !k||nested.IsEmpty(){return nil,false}
 types,k:=sourceNestedFormalTypes(nested.Get());if !k{return nil,false}
 pairs,k:=sourceTerminationSeqZip(params,types,NewScopedSourceTypeBinding);if !k{return nil,false}
 return sourceTerminationListMapFrom(pairs)
}
