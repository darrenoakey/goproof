// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Rewritable.children primary product of selected Program,
// Function and Method for Termination extractDecreasesClauses Strategy.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/rt")
func sourceTerminationPrimarySlots(n Node)([]any,bool){
 if !sourcePureFunctionNodeOwned(n){return nil,false}
 switch x:=n.(type){
 case *DecreasesTuple:
   o,k:=sourceDecreasesFields(x);if !k{return nil,false}
   tuple,k:=sourcePISequenceSlot(o.tuple);if !k{return nil,false}
   return []any{tuple,o.cond},true
 case *DecreasesWildcard:
   if sourceGlobalWildcardKnown(x){return []any{x.sourceGlobalWildcard.condition},true}
   o,k:=sourceDecreasesFields(x);if !k{return nil,false};return []any{o.cond},true
 case *DecreasesStar:
   if _,k:=sourceDecreasesFields(x);!k{return nil,false};return []any{},true
 case *PredicateInstance:
   o,k:=sourcePredicateInstanceFields(x);if !k{return nil,false}
   return []any{x.P(),o.args},true
 case *Program:
   f,k:=ScopedSourceProgramFieldsOf(x);if !k{return nil,false}
   return []any{f.Domains,f.Fields,f.Functions,f.Predicates,f.Methods,f.Extensions},true
 case *Function:
   args,k:=sourceProgramFunctionFormalArgs(x);if !k{return nil,false}
   f,k:=sourceFunctionContractFieldsOf(x);if !k{return nil,false}
   if args.list.Known()&&f.pres.list.Known()&&f.posts.list.Known(){return []any{x.Name(),args.list,x.Typ(),f.pres.list,f.posts.list,f.body},true}
   if args.vector.Known()&&f.pres.vector.Known()&&f.posts.vector.Known(){return []any{x.Name(),args.vector,x.Typ(),f.pres.vector,f.posts.vector,f.body},true}
   return nil,false
 case *Method:
   if x.sourceTerminationMethod!=nil{return sourceTerminationMixedMethodSlots(x)}
   m,k:=sourceProgramMethodCallFields(x);if !k{return nil,false}
   f,k:=sourceTerminationMethodContractsOf(x);if !k{return nil,false}
   if m.args.list.Known()&&m.returns.list.Known()&&f.pres.list.Known()&&f.posts.list.Known(){return []any{x.Name(),m.args.list,m.returns.list,f.pres.list,f.posts.list,m.body},true}
   if m.args.vector.Known()&&m.returns.vector.Known()&&f.pres.vector.Known()&&f.posts.vector.Known(){return []any{x.Name(),m.args.vector,m.returns.vector,f.pres.vector,f.posts.vector,m.body},true}
   return nil,false
 }
 if slots,k:=sourcePIMemberPrimarySlots(n);k{return slots,true}
 if slots,k:=sourcePIExpressionPrimarySlots(n);k{return slots,true}
 if slots,k:=sourcePIStatementPrimarySlots(n);k{return slots,true}
 return sourceRefuteStrategySlots(n)
}
// Actual erased collection comparison carrier. Declaration does not
// statically embed Node in Silver Go; widen to any, then concrete callback
// validates each actual Node. No cell copying or invented subtype.
func sourceTerminationListNodeView(v any)(sourcewriterlist.List[any],bool){
 switch x:=v.(type){
 case sourcewriterlist.List[*Domain]:return sourcewriterlist.CovariantView[*Domain,any](x)
 case sourcewriterlist.List[*Field]:return sourcewriterlist.CovariantView[*Field,any](x)
 case sourcewriterlist.List[*Function]:return sourcewriterlist.CovariantView[*Function,any](x)
 case sourcewriterlist.List[*Predicate]:return sourcewriterlist.CovariantView[*Predicate,any](x)
 case sourcewriterlist.List[*Method]:return sourcewriterlist.CovariantView[*Method,any](x)
 case sourcewriterlist.List[ExtensionMember]:return sourcewriterlist.CovariantView[ExtensionMember,any](x)
 case sourcewriterlist.List[*LocalVarDecl]:return sourcewriterlist.CovariantView[*LocalVarDecl,any](x)
 case sourcewriterlist.List[Declaration]:return sourcewriterlist.CovariantView[Declaration,any](x)
 case sourcewriterlist.List[Exp]:return sourcewriterlist.CovariantView[Exp,any](x)
 case sourcewriterlist.List[Stmt]:return sourcewriterlist.CovariantView[Stmt,any](x)
 }
 return sourcePIMemberListView(v)
}
func sourceTerminationVectorNodeView(v any)(sourcewritervec.SourceWriterEffectVector[Node],bool){
 switch x:=v.(type){
 case sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]:return sourcewritervec.CovariantView[*LocalVarDecl,Node](x)
 case sourcewritervec.SourceWriterEffectVector[Exp]:return sourcewritervec.CovariantView[Exp,Node](x)
 }
 return sourcewritervec.SourceWriterEffectVector[Node]{},false
}
func sourceTerminationSlotMatches(v,raw any)bool{
 if same,k:=sourcePIMemberSlotMatches(v,raw);k{return same}
 if same,k:=sourcePIExpressionSlotMatches(v,raw);k{return same}
 if same,k:=sourcePIStatementSlotMatches(v,raw);k{return same}
 switch x:=v.(type){
 case sourcewriterlist.List[*Domain]:a,k:=raw.([]*Domain);return k&&sourceProgramListMatches(x,a)
 case sourcewriterlist.List[*Field]:a,k:=raw.([]*Field);return k&&sourceProgramListMatches(x,a)
 case sourcewriterlist.List[*Function]:a,k:=raw.([]*Function);return k&&sourceProgramListMatches(x,a)
 case sourcewriterlist.List[*Predicate]:a,k:=raw.([]*Predicate);return k&&sourceProgramListMatches(x,a)
 case sourcewriterlist.List[*Method]:a,k:=raw.([]*Method);return k&&sourceProgramListMatches(x,a)
 case sourcewriterlist.List[ExtensionMember]:a,k:=raw.([]ExtensionMember);return k&&sourceProgramListMatches(x,a)
 case sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]:a,k:=raw.([]*LocalVarDecl);return k&&SourceDomainSeqVector(x).matches(a)
 case sourceoption.Option[Exp]:a,k:=raw.(rt.Option[Exp]);return k&&sourceFrontendOptionMatches(x,a)
 default:return sourceRefuteStrategySlotMatches(v,raw)
 }
}
func sourceTerminationSlotSame(a,b any)(bool,bool){
 if x,k:=sourcePIMemberVectorView(a);k{y,k:=sourcePIMemberVectorView(b);if !k{return false,false};return sourcewritervec.Same(x,y)}
 switch x:=a.(type){
 case ScopedSourceDomainTypeMap0:y,k:=b.(ScopedSourceDomainTypeMap0);return k&&x.source==y.source,k&&x.known()&&y.known()
 case *sourceTerminationTypeListMap:y,k:=b.(*sourceTerminationTypeListMap);if !k||!sourceTerminationListMapKnown(x)||!sourceTerminationListMapKnown(y){return false,false};return x.root==y.root,true
 case sourceoption.Option[*sourceInterpretationMap]:y,k:=b.(sourceoption.Option[*sourceInterpretationMap]);if !k||!x.Known()||!y.Known(){return false,false};return sourceoption.Same(x,y),true
 case sourceoption.Option[string]:y,k:=b.(sourceoption.Option[string]);if !k||!x.Known()||!y.Known(){return false,false};return sourceoption.Same(x,y),true
 case bool:y,k:=b.(bool);return k&&x==y,k
 }
 if x,k:=sourceTerminationListNodeView(a);k{y,k:=sourceTerminationListNodeView(b);if !k{return false,false};return sourcewriterlist.Same(x,y)}
 if x,k:=sourceTerminationVectorNodeView(a);k{y,k:=sourceTerminationVectorNodeView(b);if !k{return false,false};return sourcewritervec.Same(x,y)}
 if x,k:=a.(sourceoption.Option[Exp]);k{y,k:=b.(sourceoption.Option[Exp]);if !k||!x.Known()||!y.Known(){return false,false};return sourceoption.Same(x,y),true}
 return sourceRefuteStrategySlotSame(a,b)
}
func sourceTerminationPrimaryChildren(n Node)(sourcewriterlist.List[any],bool){
 var no sourcewriterlist.List[any]
 slots,k:=sourceTerminationPrimarySlots(n);if !k{return no,false}
 base,k:=n.(interface{sourceNodeBase()*NodeBase});if !k{return no,false}
 b:=base.sourceNodeBase()
 _,k=b.children.GetQualified(func()([]any,bool){
   i:=0;list,k:=sourcewriterlist.FromIteratorQualified(func()(any,bool,bool){if i==len(slots){return nil,false,true};v:=slots[i];i++;return v,true,true})
   if !k{return nil,false};b.sourceRefuteChildren=list
   if m,ok:=n.(*Method);ok&&m.sourceTerminationMethod!=nil{return sourceTerminationMethodProjection(m)}
   if s,ok:=n.(*Seqn);ok&&s.sourceTerminationSeqn!=nil{return sourceTerminationSeqnProjection(s)}
   return n.ProductElements(),true
 },func(raw []any)bool{
   list:=b.sourceRefuteChildren
   if !list.Known()||list.Len()!=len(slots)||len(raw)!=len(slots){return false}
   i:=0;known:=true;list.Each(func(v any){same,k:=sourceTerminationSlotSame(v,slots[i]);if !k||!same||!sourceTerminationSlotMatches(v,raw[i]){known=false};i++})
   return known
 })
 if !k{return no,false};return b.sourceRefuteChildren,true
}
