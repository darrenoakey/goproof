// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Rewritable.scala changed first/second-list selected source
// access, application, quantifier and Let constructors.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourcePIExpressionChanged(n Node,mapped sourcewriterlist.List[any])(Node,bool){
 slots,k:=sourceTerminationPrimarySlots(n);if !k||!mapped.Known()||mapped.Len()!=len(slots){return nil,false}
 switch n.(type){case *FuncApp,*DomainFuncApp,*BackendFuncApp,*PredicateAccess,*PredicateAccessPredicate,*FieldAccessPredicate,*ForPerm,*Forall,*Exists,*Trigger,*Let:default:return nil,false}
 _=RewritableObj.primaryConstructors(n)
 initial:=sourcewriterlist.Nil[any]();if !initial.IsEmpty(){return nil,false}
 var metadata sourcewriterlist.List[any]
 switch x:=n.(type){
 case *FuncApp:metadata=sourcewriterlist.Literal[any](x.Pos(),x.Info(),x.Typ(),x.ErrT())
 case *DomainFuncApp:metadata=sourcewriterlist.Literal[any](x.Pos(),x.Info(),x.Typ(),x.DomainName(),x.ErrT())
 case *BackendFuncApp:metadata=sourcewriterlist.Literal[any](x.Pos(),x.Info(),x.Typ(),x.Interpretation(),x.ErrT())
 default:
   raw:=n.GetMetadata();if len(raw)!=3{return nil,false}
   pos,k:=raw[0].(Position);if !k{return nil,false};info,k:=raw[1].(Info);if !k{return nil,false};errT,k:=raw[2].(ErrorTrafo);if !k{return nil,false}
   metadata=sourcewriterlist.Literal[any](pos,info,errT)
 }
 all:=sourcewriterlist.Concat(mapped,metadata);a:=all.Values();base:=len(slots)
 if len(a)!=base+metadata.Len(){return nil,false}
 return sourcePIExpressionConstruct(n,a,base)
}
func sourcePIExpressionConstruct(n Node,a []any,base int)(Node,bool){
 pos,k:=a[base].(Position);if !k{return nil,false};info,k:=a[base+1].(Info);if !k{return nil,false};errT,k:=a[len(a)-1].(ErrorTrafo);if !k{return nil,false}
 switch n.(type){
 case *FuncApp,*DomainFuncApp,*BackendFuncApp:
   name,k:=a[0].(string);if !k{return nil,false};args,k:=sourcePIMemberSeq[Exp](a[1]);if !k{return nil,false}
   typ,k:=a[base+2].(Type);if !k{return nil,false}
   switch n.(type){
   case *FuncApp:
      if args.list.Known(){return ScopedSourceNewFuncAppList(name,args.list,pos,info,typ,errT)}
      v,k:=ScopedSourceFuncAppFromWriterVector(args.vector);if !k{return nil,false};return ScopedSourceNewFuncAppVector(name,v,pos,info,typ,errT)
   case *DomainFuncApp:
      if x,k:=n.(*DomainFuncApp);k&&sourceTerminationListMapAppMarked(x){
         if !sourceTerminationListMapAppKnown(x)||!args.list.Known(){return nil,false}
         types,k:=a[2].(*sourceTerminationTypeListMap);if !k{return nil,false}
         domain,k:=a[base+3].(string);if !k{return nil,false}
         return sourceConstructTerminationListMapApp(name,args.list,types,pos,info,typ,domain,errT)
      }
      types,k:=a[2].(ScopedSourceDomainTypeMap0);if !k||!args.vector.Known(){return nil,false}
      domain,k:=a[base+3].(string);if !k{return nil,false}
      v,k:=ScopedSourceFuncAppFromWriterVector(args.vector);if !k{return nil,false};return ScopedSourceNewDomainApp(name,v,types,pos,info,typ,domain,errT)
   case *BackendFuncApp:
      interpretation,k:=a[base+3].(string);if !k||!args.list.Known(){return nil,false}
      return sourceNewBackendApp(name,args.list,pos,info,typ,interpretation,errT)
   }
 case *PredicateAccess:
   args,k:=sourcePIMemberSeq[Exp](a[0]);if !k{return nil,false};name,k:=a[1].(string);if !k{return nil,false}
   if args.list.Known(){return sourceNewPredicateAccessList(args.list,name,pos,info,errT)}
   v,k:=ScopedSourceFuncAppFromWriterVector(args.vector);if !k{return nil,false};return ScopedSourceNewPredicateAccessVector(v,name,pos,info,errT)
 case *PredicateAccessPredicate:
   loc,k:=a[0].(*PredicateAccess);if !k{return nil,false};opt,k:=a[1].(sourceoption.Option[Exp]);if !k{return nil,false}
   return ScopedSourceNewPredicateAccessPredicateOption(loc,opt,pos,info,errT)
 case *FieldAccessPredicate:
   loc,k:=a[0].(*FieldAccess);if !k{return nil,false};opt,k:=a[1].(sourceoption.Option[Exp]);if !k{return nil,false}
   return ScopedSourceNewFieldAccessPredicateOption(loc,opt,pos,info,errT)
 case *ForPerm:
   vars,k:=a[0].(sourcewriterlist.List[*LocalVarDecl]);if !k{return nil,false};resource,k:=a[1].(ResourceAccess);if !k{return nil,false};body,k:=a[2].(Exp);if !k{return nil,false}
   return newSourceForPerm(vars,resource,body,pos,info,errT)
 case *Forall,*Exists:
   vars,k:=sourcePIMemberSeq[*LocalVarDecl](a[0]);if !k{return nil,false};triggers,k:=sourcePIMemberSeq[*Trigger](a[1]);if !k{return nil,false};body,k:=a[2].(Exp);if !k{return nil,false}
   if _,k:=n.(*Forall);k{return ScopedSourceNewMixedLibraryForall(vars,triggers,body,pos,info,errT)}
   return ScopedSourceNewMixedLibraryExists(vars,triggers,body,pos,info,errT)
 case *Trigger:
   terms,k:=sourcePIMemberSeq[Exp](a[0]);if !k{return nil,false}
   if terms.list.Known(){return ScopedSourceNewLibraryTrigger(terms.list,pos,info,errT)}
   return ScopedSourceNewExplicitTrigger(terms.vector,pos,info,errT)
 case *Let:
   variable,k:=a[0].(*LocalVarDecl);if !k{return nil,false};exp,k:=a[1].(Exp);if !k{return nil,false};body,k:=a[2].(Exp);if !k{return nil,false}
   return sourceNewSilverLet(variable,exp,body,pos,info,errT)
 }
 return nil,false
}
