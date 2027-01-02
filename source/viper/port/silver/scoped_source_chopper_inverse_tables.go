// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala788–796 independent inverse lookup tables.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceChopperInversePair[A any]struct{name string;value A}
type sourceChopperInverseDomainFunction struct{function *DomainFunc;domain *Domain}
type sourceChopperInverseTables struct{
 methods scalachamp.Map[string,*Method]
 functions scalachamp.Map[string,*Function]
 predicates scalachamp.Map[string,*Predicate]
 fields scalachamp.Map[string,*Field]
 domains scalachamp.Map[string,*Domain]
 domainFunctions scalachamp.Map[string,*sourceChopperInverseDomainFunction]
}
func sourceChopperInversePairsToMap[A any](pairs sourcewriterlist.List[*sourceChopperInversePair[A]])(scalachamp.Map[string,A],bool){
 var no scalachamp.Map[string,A];if !pairs.Known(){return no,false}
 keys,k:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,SourceCauseStringEqual,func(a,b string)(bool,bool){return false,false});if !k{return no,false}
 ops,k:=scalachamp.NewMapOps(keys,func(a,b A)(bool,bool){return false,false});if !k{return no,false}
 builder,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k{return no,false}
 if !sourcewriterlist.Forall(pairs,func(p *sourceChopperInversePair[A])bool{return p!=nil&&builder.Add(p.name,p.value)}){return no,false};return builder.Result(),true
}
func sourceChopperInverseNamedTable[A sourceNamedProgramMember](list sourcewriterlist.List[A])(scalachamp.Map[string,A],bool){
 // Original complete first strict map, before independent toMap.
 pairs,k:=sourcewriterlist.MapQualified(list,func(n A)(*sourceChopperInversePair[A],bool){if !sourcePureFunctionNodeOwned(n){return nil,false};return &sourceChopperInversePair[A]{n.Name(),n},true});if !k{return scalachamp.Map[string,A]{},false};return sourceChopperInversePairsToMap(pairs)
}
func sourceChopperNewInverseTables(p *Program)(*sourceChopperInverseTables,bool){
 f,k:=ScopedSourceProgramFieldsOf(p);if !k{return nil,false}
 methods,k:=sourceChopperInverseNamedTable(f.Methods);if !k{return nil,false}
 functions,k:=sourceChopperInverseNamedTable(f.Functions);if !k{return nil,false}
 predicates,k:=sourceChopperInverseNamedTable(f.Predicates);if !k{return nil,false}
 fields,k:=sourceChopperInverseNamedTable(f.Fields);if !k{return nil,false}
 domains,k:=sourceChopperInverseNamedTable(f.Domains);if !k{return nil,false}
 pairs,k:=sourcewriterlist.FlatMapSeq(f.Domains,func(d *Domain)(sourcewriterlist.List[*sourceChopperInversePair[*sourceChopperInverseDomainFunction]],sourcewritervec.SourceWriterEffectVector[*sourceChopperInversePair[*sourceChopperInverseDomainFunction]],bool){
    fields,_,k:=scopedSourceDomainFields(d);if !k{return sourcewriterlist.List[*sourceChopperInversePair[*sourceChopperInverseDomainFunction]]{},sourcewritervec.SourceWriterEffectVector[*sourceChopperInversePair[*sourceChopperInverseDomainFunction]]{},false}
    r,k:=sourceLibrarySeqMap(fields.Functions,func(f *DomainFunc)(*sourceChopperInversePair[*sourceChopperInverseDomainFunction],bool){if !scopedSourceDomainFuncKnown(f){return nil,false};name:=f.Name();pair:=&sourceChopperInverseDomainFunction{f,d};return &sourceChopperInversePair[*sourceChopperInverseDomainFunction]{name,pair},true});return r.list,r.vector,k
 });if !k{return nil,false}
 domainFunctions,k:=sourceChopperInversePairsToMap(pairs);if !k{return nil,false}
 return &sourceChopperInverseTables{methods,functions,predicates,fields,domains,domainFunctions},true
}
