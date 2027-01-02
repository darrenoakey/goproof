// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Terms.scala Var concrete class primary and eager fields.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/silver")
type sourceVarArguments struct{id Identifier;sort Sort;wildcard bool}
type sourceVarOwner struct{
 self *Var;members *sourceVarArguments;applicable *Var
 args sourcewriterlist.List[Term];argSorts sourcewriterlist.List[Sort];resultSort Sort
 stringKnown bool
}
func sourceActualCreateVar(args *sourceVarArguments,modules *sourceAtomicSortModuleWitness)(*Var,bool){
 if args==nil||!sourceSortKnown(args.sort){return nil,false};if _,k:=sourceIdentifierStringValue(args.id);!k{return nil,false}
 // Original primary constructor then independent equalityDefiningMembers
 // tuple, applicable self, empty args and actual Unit singleton demand.
 x:=&Var{id:args.id,sort:args.sort,isWildcard:args.wildcard};x.InitSelf(x)
 members:=&sourceVarArguments{args.id,args.sort,args.wildcard};x.initCF(x,members)
 owner:=&sourceVarOwner{self:x,members:members,applicable:x,args:sourcewriterlist.Nil[Term]()}
 unit,k:=sourceAtomicSort("Unit",modules);if !k{return nil,false}
 owner.argSorts=sourcewriterlist.Cons(unit,sourcewriterlist.Nil[Sort]());owner.resultSort=args.sort
 x.sourceVar=owner;return x,sourceVarKnown(x)
}
func sourceVarKnown(x *Var)bool{
 if x==nil||x.sourceVar==nil||x.Self()!=x{return false};o:=x.sourceVar
 if o.self!=x||o.members==nil||x.CondFlyweight.self!=x||x.CondFlyweight.equalityDefiningMembers!=o.members||o.members.id!=x.id||o.members.sort!=x.sort||o.members.wildcard!=x.isWildcard||o.applicable!=x||o.resultSort!=x.sort||!o.args.Known()||!o.args.IsEmpty()||!o.argSorts.Known()||o.argSorts.Len()!=1{return false}
 _,k:=sourceIdentifierStringValue(x.id);return k&&sourceSortKnown(x.sort)&&o.argSorts.Head()==Unit&&sourceAtomicSortKnown(Unit)
}
func(x *Var)requireSourceVar(){if !sourceVarKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Var owner unavailable"})}}
func(x *Var)requireOrdinaryVar(){if x.sourceVar!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Var native product/equality/copy held"})}}
func sourceVarString(x *Var)(string,bool){
 if !sourceVarKnown(x){return "",false};o:=x.sourceVar
 return x.toString.GetQualified(func()(string,bool){text,k:=sourceIdentifierStringValue(x.id);if !k{return "",false};o.stringKnown=true;return text,true},func(string)bool{return o.stringKnown})
}
func sourceVarNativeArgs(id Identifier,sort Sort){if sourceIdentifierMarked(id)||sourceSortMarked(sort){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Var native constructor held"})}}
func sourceTermNativeGuard(t any){switch x:=t.(type){case *Let:if x!=nil&&x.sourceLet!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Let native entry held"})};case *And:if x!=nil&&x.sourceAnd!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source And native entry held"})};case *Implies:if x!=nil&&x.sourceImplies!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Implies native entry held"})};case *Combine:if x!=nil&&x.sourceCombine!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Combine native entry held"})};case *First:if x!=nil&&x.sourceProjection!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source First native entry held"})};case *Second:if x!=nil&&x.sourceProjection!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Second native entry held"})};case *UnitObjT:if x!=nil{x.requireOrdinarySourceUnit()};case *NoPermT:if x!=nil{sourcePermissionLiteralNativeGuard(&x.permLiteralBase)};case *FullPermT:if x!=nil{sourcePermissionLiteralNativeGuard(&x.permLiteralBase)};case *Distinct:if x!=nil{x.requireOrdinaryDistinct()};case *TrueObjT:if x!=nil{if x.sourceBoolean!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source True native entry held"})};x.sourceNativeBoolean=true};case *FalseObjT:if x!=nil{if x.sourceBoolean!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source False native entry held"})};x.sourceNativeBoolean=true};case *Quantification:if x!=nil{x.requireOrdinarySourceQuantification()};case *BuiltinEquals:if x!=nil{x.requireOrdinaryBuiltinEquals()};case *CustomEquals:if x!=nil{x.requireOrdinaryCustomEquals()};case *Var:if x!=nil{x.requireOrdinaryVar()};case *IntLiteral:if x!=nil{x.requireOrdinaryIntLiteral()};case *App:if x!=nil{x.requireOrdinaryApp()};case *SortWrapperDecl:if x!=nil{x.requireOrdinaryWrapper()};case *Fun:if x!=nil{x.requireOrdinaryFun()};case *HeapDepFun:if x!=nil{x.requireOrdinaryOtherFun()};case *DomainFun:if x!=nil{x.requireOrdinaryOtherFun()};case *SMTFun:if x!=nil{x.requireOrdinaryOtherFun()};case *FunctionDecl:if x!=nil{x.requireOrdinaryFunctionDecl()};case *SortDecl:if x!=nil{x.requireOrdinarySortDecl()}}}
