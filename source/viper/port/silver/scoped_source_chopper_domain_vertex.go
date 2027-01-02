// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala728/753–783 and Type.scala185–188.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceChopperDomainVertexOwner struct{self *Vertices_DomainType;value *DomainType}
func sourceChopperNewDomainVertex(t *DomainType)(*Vertices_DomainType,bool){
 if sourceDomainTypeFamily(t)==0{return nil,false}
 x:=NewVertices_DomainType(t);x.sourceVertex=&sourceChopperDomainVertexOwner{x,t};return x,true
}
func sourceChopperDomainVertexFields(v *Vertices_DomainType)(*DomainType,bool){
 if v==nil||v.sourceVertex==nil||v.sourceVertex.self!=v||v.sourceVertex.value!=v.v||sourceDomainTypeFamily(v.v)==0{return nil,false}
 return v.v,true
}
func sourceChopperDomainMemberVertex(p *Program,d *Domain)(Vertex,bool){
 fields,k:=ScopedSourceProgramFieldsOf(p);if !k{return nil,false}
 if sourcewriterlist.Forall(fields.Domains,func(x *Domain)bool{return x!=d}){return nil,false}
 // Original m.typVars zip m.typVars, then independent toMap.
 left,_,k:=scopedSourceDomainFields(d);if !k{return nil,false}
 right,_,k:=scopedSourceDomainFields(d);if !k{return nil,false}
 pairs,k:=sourceTerminationSeqZip(left.TypVars,right.TypVars,func(a,b *TypeVar)*ScopedSourceTypeBinding{return NewScopedSourceTypeBinding(a,b)});if !k{return nil,false}
 var partial ScopedSourceDomainTypeMapN
 if pairs.list.Known(){partial,k=sourceDomainTypeMapNBuildList(pairs.list)}else{partial,k=sourceDomainTypeMapNBuild(pairs.vector)}
 if !k{return nil,false}
 // Original DomainType(domain,typVarsMap) companion demands domain.name
 // then retained domain.typVars afresh before actual second-list ctor.
 name:=d.Name()
 again,_,k:=scopedSourceDomainFields(d);if !k{return nil,false}
 var t *DomainType
 if again.TypVars.list.Known(){t,k=sourceNewListDomainType(name,partial,again.TypVars.list)}else{t,k=NewScopedSourceVectorDomainType(name,partial,again.TypVars.vector)}
 if !k{return nil,false}
 return sourceChopperNewDomainVertex(t)
}
