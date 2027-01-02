// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Rewritable.scala42–84 changed selected fixed scalar products.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourcePIFixedChanged(n Node,mapped sourcewriterlist.List[any])(Node,bool){
 slots,k:=sourceTerminationPrimarySlots(n);if !k||!mapped.Known()||mapped.Len()!=len(slots){return nil,false}
 switch n.(type){case *Add,*Sub,*Mul,*Div,*Mod,*LtCmp,*LeCmp,*GtCmp,*GeCmp,*EqCmp,*NeCmp,*And,*Or,*Implies,*MagicWand,*FractionalPerm,*PermAdd,*PermSub,*PermMul,*IntPermMul,*PermDiv,*PermPermDiv,*PermLtCmp,*PermLeCmp,*PermGtCmp,*PermGeCmp,*InhaleExhaleExp,*Asserting,*Not,*Minus,*PermMinus,*Old,*Assert,*Assume,*Inhale,*Exhale,*CondExp,*Applying,*Unfolding,*CurrentPerm,*FieldAccess,*LabelledOld:default:return nil,false}
 _=RewritableObj.primaryConstructors(n)
 initial:=sourcewriterlist.Nil[any]();if !initial.IsEmpty(){return nil,false}
 raw:=n.GetMetadata();if len(raw)!=3{return nil,false}
 pos,k:=raw[0].(Position);if !k{return nil,false};info,k:=raw[1].(Info);if !k{return nil,false};errT,k:=raw[2].(ErrorTrafo);if !k{return nil,false}
 all:=sourcewriterlist.Concat(mapped,sourcewriterlist.Literal[any](pos,info,errT));a:=all.Values();if len(a)!=len(slots)+3{return nil,false}
 return sourcePIFixedConstruct(n,a,len(slots),pos,info,errT)
}
func sourcePIFixedConstruct(n Node,a []any,count int,pos Position,info Info,errT ErrorTrafo)(Node,bool){
 if len(a)!=count+3{return nil,false}
 exp:=func(i int)(Exp,bool){if i<0||i>=count{return nil,false};v,k:=a[i].(Exp);return v,k&&sourcePureFunctionNodeOwned(v)}
 own:=func(v Node)(Node,bool){return v,sourcePureFunctionNodeOwned(v)}
 switch n.(type){
 case *Add,*Sub,*Mul,*Div,*Mod,*LtCmp,*LeCmp,*GtCmp,*GeCmp,*EqCmp,*NeCmp,*And,*Or,*Implies,*MagicWand,*FractionalPerm,*PermAdd,*PermSub,*PermMul,*IntPermMul,*PermDiv,*PermPermDiv,*PermLtCmp,*PermLeCmp,*PermGtCmp,*PermGeCmp,*InhaleExhaleExp,*Asserting:
   if count!=2{return nil,false};left,k:=exp(0);if !k{return nil,false};right,k:=exp(1);if !k{return nil,false}
   switch n.(type){
   case *Add:return own(NewAdd(left,right,pos,info,errT))
   case *Sub:return own(NewSub(left,right,pos,info,errT))
   case *Mul:return own(NewMul(left,right,pos,info,errT))
   case *Div:return own(NewDiv(left,right,pos,info,errT))
   case *Mod:return own(NewMod(left,right,pos,info,errT))
   case *LtCmp:return own(NewLtCmp(left,right,pos,info,errT))
   case *LeCmp:return own(NewLeCmp(left,right,pos,info,errT))
   case *GtCmp:return own(NewGtCmp(left,right,pos,info,errT))
   case *GeCmp:return own(NewGeCmp(left,right,pos,info,errT))
   case *EqCmp:return own(NewEqCmp(left,right,pos,info,errT))
   case *NeCmp:return own(NewNeCmp(left,right,pos,info,errT))
   case *And:return own(NewAnd(left,right,pos,info,errT))
   case *Or:return own(NewOr(left,right,pos,info,errT))
   case *Implies:return own(NewImplies(left,right,pos,info,errT))
   case *MagicWand:return own(NewMagicWand(left,right,pos,info,errT))
   case *FractionalPerm:return own(NewFractionalPerm(left,right,pos,info,errT))
   case *PermAdd:return own(NewPermAdd(left,right,pos,info,errT))
   case *PermSub:return own(NewPermSub(left,right,pos,info,errT))
   case *PermMul:return own(NewPermMul(left,right,pos,info,errT))
   case *IntPermMul:return own(NewIntPermMul(left,right,pos,info,errT))
   case *PermDiv:return own(NewPermDiv(left,right,pos,info,errT))
   case *PermPermDiv:return own(NewPermPermDiv(left,right,pos,info,errT))
   case *PermLtCmp:return own(NewPermLtCmp(left,right,pos,info,errT))
   case *PermLeCmp:return own(NewPermLeCmp(left,right,pos,info,errT))
   case *PermGtCmp:return own(NewPermGtCmp(left,right,pos,info,errT))
   case *PermGeCmp:return own(NewPermGeCmp(left,right,pos,info,errT))
   case *InhaleExhaleExp:return own(NewInhaleExhaleExp(left,right,pos,info,errT))
   case *Asserting:return own(NewAsserting(left,right,pos,info,errT))
   }
 case *Not,*Minus,*PermMinus,*Old,*Assert,*Assume,*Inhale,*Exhale:
   if count!=1{return nil,false};e,k:=exp(0);if !k{return nil,false}
   switch n.(type){
   case *Not:return own(NewNot(e,pos,info,errT))
   case *Minus:return own(NewMinus(e,pos,info,errT))
   case *PermMinus:return own(NewPermMinus(e,pos,info,errT))
   case *Old:return own(NewOld(e,pos,info,errT))
   case *Assert:return own(NewAssert(e,pos,info,errT))
   case *Assume:return own(NewAssume(e,pos,info,errT))
   case *Inhale:return own(NewInhale(e,pos,info,errT))
   case *Exhale:return own(NewExhale(e,pos,info,errT))
   }
 case *CondExp:
   c,k:=exp(0);if !k{return nil,false};t,k:=exp(1);if !k{return nil,false};e,k:=exp(2);if !k{return nil,false};return own(NewCondExp(c,t,e,pos,info,errT))
 case *Applying:
   w,k:=a[0].(*MagicWand);if !k{return nil,false};e,k:=exp(1);if !k{return nil,false};return own(NewApplying(w,e,pos,info,errT))
 case *Unfolding:
   acc,k:=a[0].(*PredicateAccessPredicate);if !k{return nil,false};e,k:=exp(1);if !k{return nil,false};return own(NewUnfolding(acc,e,pos,info,errT))
 case *CurrentPerm:
   r,k:=a[0].(ResourceAccess);if !k{return nil,false};return own(NewCurrentPerm(r,pos,info,errT))
 case *FieldAccess:
   r,k:=exp(0);if !k{return nil,false};f,k:=a[1].(*Field);if !k{return nil,false};return own(NewFieldAccess(r,f,pos,info,errT))
 case *LabelledOld:
   e,k:=exp(0);if !k{return nil,false};label,k:=a[1].(string);if !k{return nil,false};return own(NewLabelledOld(e,label,pos,info,errT))
 }
 return nil,false
}
