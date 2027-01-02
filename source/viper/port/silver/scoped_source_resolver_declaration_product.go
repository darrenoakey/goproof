// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala235/331–350/387/1505 and Keyword17 selected case
// products, including actual reserved singleton token values.
package silver
import(
    "unicode/utf8"
    "gobra-direct/viper/deps/scalavalue"
)
func sourceResolverIdnEqual(a,b *PIdnDef)(bool,bool){
    if !sourcePNodeOwned(a)||!sourcePNodeOwned(b){return false,false}
    if a==b{return true,true}
    x,y:=a.Name(),b.Name()
    return x==y,utf8.ValidString(x)&&utf8.ValidString(y)
}
func sourceResolverIdnHash(x *PIdnDef)(uint32,bool){
    if !sourcePNodeOwned(x){return 0,false}
    h,k:=scalavalue.ScalaUTF16StringHash(x.Name());if !k{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("PIdnDef",h)
}
func sourceResolverReservedKnown(r *PReserved)(string,bool){
    if !sourcePNodeOwned(r){return "",false}
    // The actual selected case object, not token string equality
    // (PSymOp.Colon is a distinct singleton from PSym.Colon).
    switch r.Rs(){
    case Colon:return "Colon",true
    case IntObj:return "Int",true
    case BoolObj:return "Bool",true
    case PermObj:return "Perm",true
    case RefObj:return "Ref",true
    case RationalObj:return "Rational",true
    case PPredicateInstanceKeyword:return "PPredicateInstanceKeyword",true
    case Seq:return "Seq",true
    case Set:return "Set",true
    case Multiset:return "Multiset",true
    case Map:return "Map",true
    case LBracket:return "LBracket",true
    case RBracket:return "RBracket",true
    case Comma:return "Comma",true
    default:return "",false
    }
}
func sourceResolverReservedEqual(a,b *PReserved)(bool,bool){
    x,k:=sourceResolverReservedKnown(a);if !k{return false,false}
    y,k:=sourceResolverReservedKnown(b);if !k{return false,false}
    if a==b{return true,true}
    return x==y,true
}
func sourceResolverReservedHash(r *PReserved)(uint32,bool){
    name,k:=sourceResolverReservedKnown(r);if !k{return 0,false}
    // Original generated case object hashCode = decoded case name
    // JVM String.hashCode, then PReserved first-list product.
    h,k:=scalavalue.ScalaUTF16StringHash(name);if !k{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("PReserved",h)
}
func sourceResolverPrimitive(x PType)(*PReserved,bool){
    if !sourcePNodeOwned(x){return nil,false}
    var r *PReserved;var expected PReservedString
    switch p:=x.(type){
    case *PPrimitiv[*IntObjT]:r,expected=p.Name(),IntObj
    case *PPrimitiv[*BoolObjT]:r,expected=p.Name(),BoolObj
    case *PPrimitiv[*PermObjT]:r,expected=p.Name(),PermObj
    case *PPrimitiv[*RefObjT]:r,expected=p.Name(),RefObj
    case *PPrimitiv[*RationalObjT]:r,expected=p.Name(),RationalObj
    case *PPrimitiv[*PPredicateInstanceKeywordT]:r,expected=p.Name(),PPredicateInstanceKeyword
    default:return nil,false
    }
    if !sourcePNodeOwned(r)||r.Rs()!=expected{return nil,false}
    return r,true
}
func sourceResolverPrimitiveEqual(a,b PType)(bool,bool){
    x,k:=sourceResolverPrimitive(a);if !k{return false,false}
    y,k:=sourceResolverPrimitive(b);if !k{return false,false}
    if a==b{return true,true}
    return sourceResolverReservedEqual(x,y)
}
func sourceResolverPrimitiveHash(t PType)(uint32,bool){
    r,k:=sourceResolverPrimitive(t);if !k{return 0,false}
    h,k:=sourceResolverReservedHash(r);if !k{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("PPrimitiv",h)
}
func sourceResolverDeclarationKind(d PDeclaration)(string,bool){
    if !sourcePNodeOwned(d){return "",false}
    switch d.(type){
    case *PFormalArgDecl:return "PFormalArgDecl",true
    case *PFormalReturnDecl:return "PFormalReturnDecl",true
    case *PLogicalVarDecl:return "PLogicalVarDecl",true
    case *PLocalVarDecl:return "PLocalVarDecl",true
    case *PFieldDecl:return "PFieldDecl",true
    case *PTypeVarDecl:return "PTypeVarDecl",true
    default:return "",false
    }
}
type sourceResolverTypedDecl interface{C()*PReserved;Typ()PType}
func sourceResolverDeclarationEqual(a,b PDeclaration)(bool,bool){
    at,k:=sourceResolverDeclarationKind(a);if !k{return false,false}
    bt,k:=sourceResolverDeclarationKind(b);if !k{return false,false}
    if a==b{return true,true}
    if at!=bt{return false,true}
    same,k:=sourceResolverIdnEqual(a.Idndef(),b.Idndef());if !k||!same{return same,k}
    if at=="PTypeVarDecl"{return true,true}
    x,y:=a.(sourceResolverTypedDecl),b.(sourceResolverTypedDecl)
    xc,yc:=x.C(),y.C()
    if !sourcePNodeOwned(xc)||!sourcePNodeOwned(yc)||xc.Rs()!=Colon||yc.Rs()!=Colon{return false,false}
    same,k=sourceResolverReservedEqual(xc,yc);if !k||!same{return same,k}
    return sourceResolverPrimitiveEqual(x.Typ(),y.Typ())
}
func sourceResolverDeclarationHash(d PDeclaration)(uint32,bool){
    tag,k:=sourceResolverDeclarationKind(d);if !k{return 0,false}
    id,k:=sourceResolverIdnHash(d.Idndef());if !k{return 0,false}
    if tag=="PTypeVarDecl"{return scalavalue.ScalaCaseClassValueHash(tag,id)}
    x:=d.(sourceResolverTypedDecl)
    c:=x.C();if !sourcePNodeOwned(c)||c.Rs()!=Colon{return 0,false}
    colon,k:=sourceResolverReservedHash(c);if !k{return 0,false}
    typ,k:=sourceResolverPrimitiveHash(x.Typ());if !k{return 0,false}
    return scalavalue.ScalaCaseClassValueHash(tag,id,colon,typ)
}
