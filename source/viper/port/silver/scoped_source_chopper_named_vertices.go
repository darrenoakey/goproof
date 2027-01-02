// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala688–783 selected named Vertex case classes.
package silver
import("gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourcewriterlist")
type sourceChopperNamedVertexOwner struct{self Vertex;kind uint8;name string}
func sourceChopperNamedVertex(kind uint8,name string)(Vertex,bool){
 if _,k:=SourceCauseStringEqual(name,name);!k{return nil,false}
 switch kind{
 case 1:x:=NewVertices_Method(name);x.sourceVertex=&sourceChopperNamedVertexOwner{x,kind,name};return x,true
 case 2:x:=NewMethodSpec(name);x.sourceVertex=&sourceChopperNamedVertexOwner{x,kind,name};return x,true
 case 3:x:=NewVertices_Function(name);x.sourceVertex=&sourceChopperNamedVertexOwner{x,kind,name};return x,true
 case 4:x:=NewFunctionSpec(name);x.sourceVertex=&sourceChopperNamedVertexOwner{x,kind,name};return x,true
 case 5:x:=NewPredicateBody(name);x.sourceVertex=&sourceChopperNamedVertexOwner{x,kind,name};return x,true
 case 6:x:=NewPredicateSig(name);x.sourceVertex=&sourceChopperNamedVertexOwner{x,kind,name};return x,true
 case 7:x:=NewVertices_Field(name);x.sourceVertex=&sourceChopperNamedVertexOwner{x,kind,name};return x,true
 case 9:x:=NewDomainFunction(name);x.sourceVertex=&sourceChopperNamedVertexOwner{x,kind,name};return x,true
 }
 return nil,false
}
func sourceChopperNamedVertexFields(v Vertex)(*sourceChopperNamedVertexOwner,bool){
 var o *sourceChopperNamedVertexOwner;var name string;var kind uint8
 switch x:=v.(type){
 case *Vertices_Method:if x==nil{return nil,false};o=x.sourceVertex;name=x.methodName;kind=1
 case *MethodSpec:if x==nil{return nil,false};o=x.sourceVertex;name=x.methodName;kind=2
 case *Vertices_Function:if x==nil{return nil,false};o=x.sourceVertex;name=x.functionName;kind=3
 case *FunctionSpec:if x==nil{return nil,false};o=x.sourceVertex;name=x.functionName;kind=4
 case *PredicateBody:if x==nil{return nil,false};o=x.sourceVertex;name=x.predicateName;kind=5
 case *PredicateSig:if x==nil{return nil,false};o=x.sourceVertex;name=x.predicateName;kind=6
 case *Vertices_Field:if x==nil{return nil,false};o=x.sourceVertex;name=x.fieldName;kind=7
 case *DomainFunction:if x==nil{return nil,false};o=x.sourceVertex;name=x.funcName;kind=9
 default:return nil,false
 }
 return o,o!=nil&&o.self==v&&o.kind==kind&&o.name==name
}
func sourceChopperVertexKnown(v Vertex)bool{
 if v==Always{return true}
 if d,k:=v.(*Vertices_DomainAxiom);k{return sourceChopperAxiomVertexKnown(d)}
 if d,k:=v.(*Vertices_DomainType);k{_,known:=sourceChopperDomainVertexFields(d);return known}
 _,k:=sourceChopperNamedVertexFields(v);return k
}
func sourceChopperVertexSame(a,b Vertex)(bool,bool){return a==b,sourceChopperVertexKnown(a)&&sourceChopperVertexKnown(b)}
func sourceChopperVertexEqual(a,b Vertex)(bool,bool){
 if !sourceChopperVertexKnown(a)||!sourceChopperVertexKnown(b){return false,false}
 if a==b{return true,true}
 if a==Always||b==Always{return false,true}
 if d,k:=a.(*Vertices_DomainAxiom);k{t,k:=b.(*Vertices_DomainAxiom);if !k{return false,true};return sourceChopperAxiomVertexEqual(d,t)}
 if _,k:=b.(*Vertices_DomainAxiom);k{return false,true}
 if d,k:=a.(*Vertices_DomainType);k{
    t,k:=b.(*Vertices_DomainType);if !k{return false,true}
    l,_:=sourceChopperDomainVertexFields(d);r,_:=sourceChopperDomainVertexFields(t)
    return SourceTypeEqual(l,r)
 }
 if _,k:=b.(*Vertices_DomainType);k{return false,true}
 l,_:=sourceChopperNamedVertexFields(a);r,_:=sourceChopperNamedVertexFields(b)
 if l.kind!=r.kind{return false,true}
 return SourceCauseStringEqual(l.name,r.name)
}
func sourceChopperVertexHash(v Vertex)(uint32,bool){
 if v==Always{return scalavalue.ScalaCaseClassValueHash("Always")}
 if d,k:=v.(*Vertices_DomainAxiom);k{return sourceChopperAxiomVertexHash(d)}
 if d,k:=v.(*Vertices_DomainType);k{
    t,k:=sourceChopperDomainVertexFields(d);if !k{return 0,false}
    h,k:=SourceTypeHash(t);if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash("DomainType",h)
 }
 o,k:=sourceChopperNamedVertexFields(v);if !k{return 0,false}
 hash,k:=scalavalue.ScalaUTF16StringHash(o.name);if !k{return 0,false}
 return scalavalue.ScalaCaseClassValueHash(v.ProductPrefix(),hash)
}
func sourceChopperNamedMemberVertex(p *Program,m Member,use bool)(Vertex,bool){
 f,k:=ScopedSourceProgramFieldsOf(p);if !k{return nil,false}
 // Source Program membership technical provenance of selected actual
 // member; original semantic helper only compares concrete class/name.
 switch x:=m.(type){
 case *Method:
    if sourcewriterlist.Forall(f.Methods,func(v *Method)bool{return v!=x}){return nil,false}
    if use{return sourceChopperNamedVertex(2,x.Name())};return sourceChopperNamedVertex(1,x.Name())
 case *Function:
    if sourcewriterlist.Forall(f.Functions,func(v *Function)bool{return v!=x}){return nil,false}
    if use{return sourceChopperNamedVertex(4,x.Name())};return sourceChopperNamedVertex(3,x.Name())
 case *Predicate:
    if sourcewriterlist.Forall(f.Predicates,func(v *Predicate)bool{return v!=x}){return nil,false}
    if use{return sourceChopperNamedVertex(6,x.Name())};return sourceChopperNamedVertex(5,x.Name())
 case *Domain:return sourceChopperDomainMemberVertex(p,x)
 case *Field:
    if sourcewriterlist.Forall(f.Fields,func(v *Field)bool{return v!=x}){return nil,false}
    return sourceChopperNamedVertex(7,x.Name())
 }
 return nil,false
}
