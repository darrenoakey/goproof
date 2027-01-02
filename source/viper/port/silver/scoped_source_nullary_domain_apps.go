// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected nullary library companion and direct application
// using source List args and canonical Map0 or one literal type binding.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourcewriterlist"
)
func NewScopedSourceEmptyDomainTypeOf(d *Domain,partial ScopedSourceDomainTypeMap0)(*DomainType,bool){
 if d==nil||!partial.known(){return nil,false}
 name:=d.Name()
 fields,_,known:=scopedSourceDomainFields(d);if !known||!fields.TypVars.list.Known(){return nil,false}
 return NewScopedSourceEmptyDomainType(name,partial,fields.TypVars.list)
}
func ScopedSourceEmptyDomainMapN()ScopedSourceDomainTypeMapN{
 // Canonical immutable Map0 literal capability, not source builder
 // from a native empty slice. Actual MapN private owner points at
 // the same Map0 singleton as existing type-map occurrence.
 m,known:=scalachamp.EmptyMap(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory)
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual Map0 literal"})}
 result,known:=sourceDomainTypeMapNResult(m)
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual Map0 owner"})};return result
}
func ScopedSourceDirectDomainAppList1(name string,args sourcewriterlist.List[Exp],types ScopedSourceDomainTypeMap1,pos Position,info Info,typ Type,domain string,errT ErrorTrafo)(*DomainFuncApp,bool){
 return scopedSourceNewDomainAppList1(name,args,types,pos,info,typ,domain,errT)
}
