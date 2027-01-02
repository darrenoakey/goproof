// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Rewritable changed selected Statement primary/metadata.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourcePIStatementChanged(n Node,mapped sourcewriterlist.List[any])(Node,bool){
 slots,k:=sourcePIStatementPrimarySlots(n);if !k||!mapped.Known()||mapped.Len()!=len(slots){return nil,false}
 switch n.(type){case *NewStmt,*MethodCall,*LocalVarAssign,*FieldAssign,*Fold,*Unfold,*Package,*Apply,*Label,*Quasihavoc,*Quasihavocall:default:return nil,false}
 _=RewritableObj.primaryConstructors(n)
 initial:=sourcewriterlist.Nil[any]();if !initial.IsEmpty(){return nil,false}
 raw:=n.GetMetadata();if len(raw)!=3{return nil,false}
 pos,k:=raw[0].(Position);if !k{return nil,false};info,k:=raw[1].(Info);if !k{return nil,false};errT,k:=raw[2].(ErrorTrafo);if !k{return nil,false}
 all:=sourcewriterlist.Concat(mapped,sourcewriterlist.Literal[any](pos,info,errT));a:=all.Values();if len(a)!=len(slots)+3{return nil,false}
 own:=func(v Node)(Node,bool){return v,sourcePureFunctionNodeOwned(v)}
 switch n.(type){
 case *NewStmt:
   lhs,k:=a[0].(*LocalVar);if !k{return nil,false};fields,k:=a[1].(sourcewriterlist.List[*Field]);if !k{return nil,false}
   return newSourceNewStmtList(lhs,fields,pos,info,errT)
 case *MethodCall:
   name,k:=a[0].(string);if !k{return nil,false};args,k:=sourcePIMemberSeq[Exp](a[1]);if !k{return nil,false};targets,k:=sourcePIMemberSeq[*LocalVar](a[2]);if !k{return nil,false}
   if args.list.Known()&&targets.list.Known(){return newSourceMethodCallList(name,args.list,targets.list,pos,info,errT)}
   if args.vector.Known()&&targets.vector.Known(){return ScopedSourceNewMethodCallVectors(name,args.vector,targets.vector,pos,info,errT)}
   return nil,false
 case *LocalVarAssign:
   lhs,k:=a[0].(*LocalVar);if !k{return nil,false};rhs,k:=a[1].(Exp);if !k{return nil,false};return own(NewLocalVarAssign(lhs,rhs,pos,info,errT))
 case *FieldAssign:
   lhs,k:=a[0].(*FieldAccess);if !k{return nil,false};rhs,k:=a[1].(Exp);if !k{return nil,false};return own(NewFieldAssign(lhs,rhs,pos,info,errT))
 case *Fold,*Unfold:
   acc,k:=a[0].(*PredicateAccessPredicate);if !k{return nil,false}
   if _,k:=n.(*Fold);k{return own(NewFold(acc,pos,info,errT))};return own(NewUnfold(acc,pos,info,errT))
 case *Package:
   wand,k:=a[0].(*MagicWand);if !k{return nil,false};proof,k:=a[1].(*Seqn);if !k{return nil,false};return own(NewPackage(wand,proof,pos,info,errT))
 case *Apply:
   wand,k:=a[0].(*MagicWand);if !k{return nil,false};return own(NewApply(wand,pos,info,errT))
 case *Label:
   name,k:=a[0].(string);if !k{return nil,false};invs,k:=a[1].(sourcewriterlist.List[Exp]);if !k{return nil,false};return newSourceParsedLabel(name,invs,pos,info,errT)
 case *Quasihavoc:
   lhs,k:=a[0].(sourceoption.Option[Exp]);if !k{return nil,false};resource,k:=a[1].(ResourceAccess);if !k{return nil,false};return newSourceParsedHavoc(lhs,resource,pos,info,errT)
 case *Quasihavocall:
   vars,k:=a[0].(sourcewriterlist.List[*LocalVarDecl]);if !k{return nil,false};lhs,k:=a[1].(sourceoption.Option[Exp]);if !k{return nil,false};resource,k:=a[2].(ResourceAccess);if !k{return nil,false};return newSourceParsedHavocall(vars,lhs,resource,pos,info,errT)
 }
 return nil,false
}
