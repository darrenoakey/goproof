// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original selected Viper Refute Strategy Rewritable.children
// actual productIterator.toSeq on original same Lazy.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceRefuteStrategySlots(n Node)([]any,bool){
 if !sourcePureFunctionNodeOwned(n){return nil,false}
 switch x:=n.(type){
 case *Method:
  o,k:=sourceParsedMethodFields(x);if !k||o.partial{return nil,false};f:=o.fields
  return []any{x.name,f.Args,f.Returns,f.Pres,f.Posts,f.Body},true
 case *Seqn:
  f,k:=sourceParsedSeqnFieldsOf(x);if !k{return nil,false}
  return []any{f.statements,f.declarations},true
 case *While:
  o,k:=sourceParsedWhileFields(x);if !k{return nil,false}
  return []any{o.cond,o.invs,o.body},true
 case *If:return []any{x.Cond(),x.Thn(),x.Els()},true
 case *Assert:return []any{x.Exp()},true
 case *Assume:return []any{x.Exp()},true
 case *Inhale:return []any{x.Exp()},true
 case *Exhale:return []any{x.Exp()},true
 case *Refute:o,k:=sourceRefuteFields(x);if !k{return nil,false};return []any{o.exp},true
 case *CondExp:return []any{x.Cond(),x.Thn(),x.Els()},true
 case *Applying:return []any{x.Wand(),x.Body()},true
 case *Unfolding:return []any{x.Acc(),x.Body()},true
 case *CurrentPerm:return []any{x.Res()},true
 case *InhaleExhaleExp:return []any{x.In(),x.Ex()},true
 case *MagicWand:return []any{x.Left(),x.Right()},true
 case *FuncApp:
  a,k:=sourceProgramFunctionAppArgs(x);if !k{return nil,false}
  if a.list.Known(){return []any{x.Funcname(),a.list},true}
  return []any{x.Funcname(),a.vector},true
 case *Add,*Sub,*Mul,*Div,*Mod,*LtCmp,*LeCmp,*GtCmp,*GeCmp,*EqCmp,*NeCmp,*And,*Or,*Implies,
      *FractionalPerm,*PermAdd,*PermSub,*PermMul,*IntPermMul,*PermDiv,*PermPermDiv,*PermLtCmp,*PermLeCmp,*PermGtCmp,*PermGeCmp:
  b:=n.(interface{Left()Exp;Right()Exp});return []any{b.Left(),b.Right()},true
 case *Not,*Minus,*PermMinus,*Old:
  b:=n.(interface{Exp()Exp});return []any{b.Exp()},true
 case *FieldAccess:return []any{x.Rcv(),x.Field()},true
 case *Field:return []any{x.Name(),x.Typ()},true
 case *LocalVar:return []any{x.Name(),x.Typ()},true
 case *LocalVarDecl:return []any{x.Name(),x.Typ()},true
 case *TrueLit,*FalseLit,*NullLit,*BoolT,*IntT,*RefT,*PermT:return nil,true
 }
 return nil,false
}
func sourceRefuteStrategySlotMatches(x,native any)bool{
 switch v:=x.(type){
 case string:w,ok:=native.(string);return ok&&v==w
 case Node:w,ok:=native.(Node);return ok&&v==w&&sourcePureFunctionNodeOwned(v)
 case sourceoption.Option[*Seqn]:return sourceMethodBodySlot(native,v)
 case sourcewriterlist.List[*LocalVarDecl]:w,ok:=native.([]*LocalVarDecl);return ok&&sourceProgramListMatches(v,w)
 case sourcewriterlist.List[Declaration]:w,ok:=native.([]Declaration);return ok&&sourceProgramListMatches(v,w)
 case sourcewriterlist.List[Exp]:w,ok:=native.([]Exp);return ok&&sourceProgramListMatches(v,w)
 case sourcewritervec.SourceWriterEffectVector[Exp]:w,ok:=native.([]Exp);return ok&&SourceDomainSeqVector(v).matches(w)
 case sourcewriterlist.List[Stmt]:w,ok:=native.([]Stmt);return ok&&sourceProgramListMatches(v,w)
 }
 return false
}
func sourceRefuteStrategySlotSame(a,b any)(bool,bool){
 switch x:=a.(type){
 case string:y,ok:=b.(string);return ok&&x==y,ok
 case Node:y,ok:=b.(Node);return ok&&x==y,ok&&sourcePureFunctionNodeOwned(x)&&sourcePureFunctionNodeOwned(y)
 case sourceoption.Option[*Seqn]:y,ok:=b.(sourceoption.Option[*Seqn]);if !ok||!x.Known()||!y.Known(){return false,false};return sourceoption.Same(x,y),true
 case sourcewriterlist.List[*LocalVarDecl]:y,ok:=b.(sourcewriterlist.List[*LocalVarDecl]);if !ok{return false,false};return sourcewriterlist.Same(x,y)
 case sourcewriterlist.List[Declaration]:y,ok:=b.(sourcewriterlist.List[Declaration]);if !ok{return false,false};return sourcewriterlist.Same(x,y)
 case sourcewriterlist.List[Exp]:y,ok:=b.(sourcewriterlist.List[Exp]);if !ok{return false,false};return sourcewriterlist.Same(x,y)
 case sourcewritervec.SourceWriterEffectVector[Exp]:y,ok:=b.(sourcewritervec.SourceWriterEffectVector[Exp]);if !ok{return false,false};return sourcewritervec.Same(x,y)
 case sourcewriterlist.List[Stmt]:y,ok:=b.(sourcewriterlist.List[Stmt]);if !ok{return false,false};return sourcewriterlist.Same(x,y)
 }
 return false,false
}
func sourceRefuteStrategyChildren(n Node)(sourcewriterlist.List[any],bool){
 var no sourcewriterlist.List[any]
 slots,known:=sourceRefuteStrategySlots(n);if !known{return no,false}
 base,ok:=n.(interface{sourceNodeBase()*NodeBase});if !ok{return no,false}
 b:=base.sourceNodeBase()
 _,known=b.children.GetQualified(func()([]any,bool){
  i:=0;list,known:=sourcewriterlist.FromIteratorQualified(func()(any,bool,bool){if i==len(slots){return nil,false,true};v:=slots[i];i++;return v,true,true})
  if !known{return nil,false};b.sourceRefuteChildren=list
  return n.ProductElements(),true
 },func(raw []any)bool{
  list:=b.sourceRefuteChildren
  if !list.Known()||list.Len()!=len(slots)||len(raw)!=len(slots){return false}
  i:=0;known:=true;list.Each(func(v any){same,k:=sourceRefuteStrategySlotSame(v,slots[i]);if !k||!same||!sourceRefuteStrategySlotMatches(v,raw[i]){known=false};i++})
  return known
 })
 if !known{return no,false};return b.sourceRefuteChildren,true
}
