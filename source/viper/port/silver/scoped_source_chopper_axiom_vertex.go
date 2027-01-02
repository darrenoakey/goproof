// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala725 case class and Program.scala554–616 products.
package silver
import("gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourcewriterlist")
type sourceChopperAxiomVertexOwner struct{self *Vertices_DomainAxiom;axiom DomainAxiom;domain *Domain}
func sourceChopperAxiomVertexKnown(x *Vertices_DomainAxiom)bool{
 if x==nil||x.sourceVertex==nil{return false};o:=x.sourceVertex
 if o.self!=x||o.axiom!=x.V()||o.domain!=x.D(){return false}
 _,_,k:=scopedSourceDomainFields(o.domain);return k&&sourceProgramScopeProductAdmitted(o.axiom)
}
func sourceChopperAxiomVertex(a DomainAxiom,d *Domain)(Vertex,bool){
 x:=NewVertices_DomainAxiom(a,d);x.sourceVertex=&sourceChopperAxiomVertexOwner{x,a,d};return x,sourceChopperAxiomVertexKnown(x)
}
func sourceChopperAxiomVertexEqual(a,b *Vertices_DomainAxiom)(bool,bool){
 if !sourceChopperAxiomVertexKnown(a)||!sourceChopperAxiomVertexKnown(b){return false,false}
 eq,k:=sourceProgramScopeNodeEqual(a.V(),b.V(),make(map[sourceParsedNodePair]bool));if !k||!eq{return eq,k}
 return sourceProgramScopeNodeEqual(a.D(),b.D(),make(map[sourceParsedNodePair]bool))
}
func sourceChopperDomainSeqHash[A any](s SourceDomainSeq[A],hash func(A)(uint32,bool))(uint32,bool){
 if !s.known(){return 0,false}
 if s.list.Known(){return sourcewriterlist.Hash(s.list,hash)}
 hs:=make([]uint32,s.vector.Len());for i:=range hs{v,k:=hash(s.vector.At(i));if !k{return 0,false};hs[i]=v};return scalavalue.ScalaStrictSeqValueHash(hs),true
}
func sourceChopperAxiomHash(a DomainAxiom)(uint32,bool){
 if !sourceProgramScopeProductAdmitted(a){return 0,false}
 switch x:=a.(type){
 case *NamedDomainAxiom:
    n,k:=scalavalue.ScalaUTF16StringHash(x.Name());if !k{return 0,false};h,k:=ScopedSourceFunctionChildHash(x.Exp());if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash("NamedDomainAxiom",n,h)
 case *AnonymousDomainAxiom:
    h,k:=ScopedSourceFunctionChildHash(x.Exp());if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash("AnonymousDomainAxiom",h)
 };return 0,false
}
func sourceChopperDomainArgumentHash(a sourceParsedDomainFuncArg)(uint32,bool){
 if !sourceParsedDomainFuncArgOwned(a){return 0,false}
 switch x:=a.(type){
 case *LocalVarDecl:return ScopedSourceFunctionChildHash(x)
 case *UnnamedLocalVarDecl:h,k:=SourceTypeHash(x.Typ());if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash("UnnamedLocalVarDecl",h)
 };return 0,false
}
func sourceChopperDomainFuncHash(x *DomainFunc)(uint32,bool){
 if !scopedSourceDomainFuncKnown(x){return 0,false};o:=x.sourceDomainFunc
 n,k:=scalavalue.ScalaUTF16StringHash(x.Name());if !k{return 0,false}
 var a uint32
 local:=func(v *LocalVarDecl)(uint32,bool){return ScopedSourceFunctionChildHash(v)}
 if o.parsed{a,k=sourcewriterlist.Hash(o.parsedArgs,sourceChopperDomainArgumentHash)}else if o.vector{a,k=sourceChopperDomainSeqHash(SourceDomainSeqVector(o.arguments),local)}else{a,k=sourcewriterlist.Hash(o.listArgs,local)};if !k{return 0,false}
 t,k:=SourceTypeHash(x.Typ());if !k{return 0,false};u:=uint32(1237);if x.Unique(){u=1231}
 var i uint32;if o.interpretation.IsDefined(){h,k:=scalavalue.ScalaUTF16StringHash(o.interpretation.Get());if !k{return 0,false};i,k=scalavalue.ScalaCaseClassValueHash("Some",h);if !k{return 0,false}}else{i,k=scalavalue.ScalaCaseClassValueHash("None");if !k{return 0,false}}
 return scalavalue.ScalaCaseClassValueHash("DomainFunc",n,a,t,u,i)
}
func sourceChopperDomainHash(d *Domain)(uint32,bool){
 f,o,k:=scopedSourceDomainFields(d);if !k{return 0,false}
 n,k:=scalavalue.ScalaUTF16StringHash(d.Name());if !k{return 0,false}
 fs,k:=sourceChopperDomainSeqHash(f.Functions,sourceChopperDomainFuncHash);if !k{return 0,false}
 as,k:=sourceChopperDomainSeqHash(f.Axioms,sourceChopperAxiomHash);if !k{return 0,false}
 ts,k:=sourceChopperDomainSeqHash(f.TypVars,func(t *TypeVar)(uint32,bool){return SourceTypeHash(t)});if !k{return 0,false}
 var i uint32;if o.IsDefined(){h,k:=sourceInterpretationMapHash(o.Get());if !k{return 0,false};i,k=scalavalue.ScalaCaseClassValueHash("Some",h);if !k{return 0,false}}else{i,k=scalavalue.ScalaCaseClassValueHash("None");if !k{return 0,false}}
 return scalavalue.ScalaCaseClassValueHash("Domain",n,fs,as,ts,i)
}
func sourceChopperAxiomVertexHash(x *Vertices_DomainAxiom)(uint32,bool){
 if !sourceChopperAxiomVertexKnown(x){return 0,false}
 a,k:=sourceChopperAxiomHash(x.V());if !k{return 0,false};d,k:=sourceChopperDomainHash(x.D());if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash("DomainAxiom",a,d)
}
