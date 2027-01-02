// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original DecreasesCheck.scala108–123 actual independent formal type
// map, typeVariables flatMap and fresh reason factories.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceTerminationFormalTypes(f *DomainFunc)(SourceDomainSeq[Type],bool){
 var no SourceDomainSeq[Type]
 if !scopedSourceDomainFuncKnown(f){return no,false};o:=f.sourceDomainFunc
 if o.parsed{
   return sourceLibrarySeqMap(SourceDomainSeqList(o.parsedArgs),func(a sourceParsedDomainFuncArg)(Type,bool){if !sourcePureFunctionNodeOwned(a){return nil,false};t:=a.Typ();return t,sourcePureFunctionNodeOwned(t)})
 }
 var args SourceDomainSeq[*LocalVarDecl]
 if o.vector{args=SourceDomainSeqVector(o.arguments)}else{args=SourceDomainSeqList(o.listArgs)}
 return sourceLibrarySeqMap(args,func(a *LocalVarDecl)(Type,bool){if !sourcePureFunctionNodeOwned(a){return nil,false};t:=a.Typ();return t,sourcePureFunctionNodeOwned(t)})
}
func sourceTerminationArgTypeVars(params SourceDomainSeq[Type])(SourceDomainSeq[*TypeVar],bool){
 var no SourceDomainSeq[*TypeVar];if !params.known(){return no,false}
 if params.list.Known(){v,k:=sourcewriterlist.FlatMapListSetQualified(params.list,sourceSelectedTypeVariables);return SourceDomainSeqList(v),k}
 // Actual strict Vector.flatMap result builder; each complete
 // source typeVariables Set is consumed before the next callback.
 var values []*TypeVar
 for i:=0;i<params.vector.Len();i++{
   set,k:=sourceSelectedTypeVariables(params.vector.At(i));if !k{return no,false}
   if !set.Each(func(v *TypeVar)bool{values=append(values,v);return true}){return no,false}
 }
 v,k:=sourcewritervec.BuildFrom(params.vector,values);return SourceDomainSeqVector(v),k
}
type sourceTerminationLexSetup struct{
 simple,decreases,bound *ReTrafo
 decreasingVars,boundedVars SourceDomainSeq[*TypeVar]
}
func sourceNewTerminationLexSetup(b *DecreasesCheckBase,factory *ReasonTrafoFactory)(*sourceTerminationLexSetup,bool){
 o,k:=sourceDecreasesCheckFields(b);if !k||o.decreasingFunc.IsEmpty(){return nil,false}
 o,k=sourceDecreasesCheckFields(b);if !k||o.boundedFunc.IsEmpty(){return nil,false}
 if _,k:=sourceReasonFactoryFields(factory);!k{return nil,false}
 simple,k:=sourceReasonFactoryGenerate(factory,factory.OffendingNode(),3);if !k{return nil,false}
 decreases,k:=sourceReasonFactoryGenerate(factory,factory.OffendingNode(),4);if !k{return nil,false}
 bound,k:=sourceReasonFactoryGenerate(factory,factory.OffendingNode(),5);if !k{return nil,false}
 o,k=sourceDecreasesCheckFields(b);if !k||o.decreasingFunc.IsEmpty(){return nil,false}
 paramDecr,k:=sourceTerminationFormalTypes(o.decreasingFunc.Get());if !k{return nil,false}
 varsDecr,k:=sourceTerminationArgTypeVars(paramDecr);if !k{return nil,false}
 o,k=sourceDecreasesCheckFields(b);if !k||o.boundedFunc.IsEmpty(){return nil,false}
 paramBound,k:=sourceTerminationFormalTypes(o.boundedFunc.Get());if !k{return nil,false}
 varsBound,k:=sourceTerminationArgTypeVars(paramBound);if !k{return nil,false}
 return &sourceTerminationLexSetup{simple,decreases,bound,varsDecr,varsBound},true
}
