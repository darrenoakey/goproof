// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original Rewritable.scala103–128 selected actual condition withMeta.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceTerminationWithReasonMeta(e Exp,pos Position,info Info,reT *ReTrafo)(Exp,bool){
 if !sourcePureFunctionNodeOwned(e){return nil,false}
 if _,k:=sourceReTrafoFields(reT);!k{return nil,false}
 // Original fresh posInfoTrafo tuple is supplied before constructor
 // mirror and original cached children. Selected expression families
 // below use normal Node metadata second list, not application special.
 pair:=&sourceTerminationMeta3{pos,info,reT}
 switch e.(type){
 case *FuncApp,*DomainFuncApp,*BackendFuncApp,*PredicateAccess,*PredicateAccessPredicate,*FieldAccessPredicate,*ForPerm,*Forall,*Exists,*Let,*LocalVar,*Result,*FalseLit,*TrueLit,*Add,*Sub,*Mul,*Div,*Mod,*LtCmp,*LeCmp,*GtCmp,*GeCmp,*EqCmp,*NeCmp,*And,*Or,*Implies,*MagicWand,*FractionalPerm,*PermAdd,*PermSub,*PermMul,*IntPermMul,*PermDiv,*PermPermDiv,*PermLtCmp,*PermLeCmp,*PermGtCmp,*PermGeCmp,*InhaleExhaleExp,*Asserting,*Not,*Minus,*PermMinus,*Old,*CondExp,*Applying,*Unfolding,*CurrentPerm,*FieldAccess,*LabelledOld:
 default:return nil,false
 }
 _=RewritableObj.primaryConstructors(e)
 children,k:=sourceTerminationPrimaryChildren(e);if !k{return nil,false}
 var second sourcewriterlist.List[any]
 switch x:=e.(type){
 case *FuncApp:second=sourcewriterlist.Literal[any](pair.pos,pair.info,x.Typ(),pair.trafo)
 case *DomainFuncApp:second=sourcewriterlist.Literal[any](pair.pos,pair.info,x.Typ(),x.DomainName(),pair.trafo)
 case *BackendFuncApp:second=sourcewriterlist.Literal[any](pair.pos,pair.info,x.Typ(),x.Interpretation(),pair.trafo)
 default:second=sourcewriterlist.Literal[any](pair.pos,pair.info,pair.trafo)
 }
 all:=sourcewriterlist.Concat(children,second);a:=all.Values();if len(a)!=children.Len()+second.Len(){return nil,false}
 switch e.(type){
 case *FuncApp,*DomainFuncApp,*BackendFuncApp,*PredicateAccess,*PredicateAccessPredicate,*FieldAccessPredicate,*ForPerm,*Forall,*Exists,*Let:
   n,k:=sourcePIExpressionConstruct(e,a,children.Len());if !k{return nil,false};v,k:=n.(Exp);return v,k
 case *LocalVar:
   if children.Len()!=2{return nil,false};name,k:=a[0].(string);if !k{return nil,false};typ,k:=a[1].(Type);if !k{return nil,false}
   return NewLocalVar(name,typ,pos,info,reT),true
 case *Result:
   if children.Len()!=1{return nil,false};typ,k:=a[0].(Type);if !k{return nil,false};return NewResult(typ,pos,info,reT),true
 case *FalseLit:
   if !children.IsEmpty(){return nil,false};return NewFalseLit(pos,info,reT),true
 case *TrueLit:
   if !children.IsEmpty(){return nil,false};return NewTrueLit(pos,info,reT),true
 }
 n,k:=sourcePIFixedConstruct(e,a,children.Len(),pos,info,reT);if !k{return nil,false}
 v,k:=n.(Exp);return v,k
}
