// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original NestedPredicates.scala79–116.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceNestedPredicateLocation(p *PredicateAccessPredicate)(*PredicateAccess,bool){
 if !sourcePureFunctionNodeOwned(p){return nil,false}
 if _,k:=ScopedSourceAccessPermissionOption(p);!k{return nil,false}
 v,k:=p.Loc().(*PredicateAccess);return v,k&&sourcePureFunctionNodeOwned(v)
}
func sourceNestedTransformPredicateBody(b *NestedPredicatesBase,body Exp,unfoldedPredVar *LocalVarDecl,unfoldPermission Exp)(Stmt,bool){
 if _,k:=sourceNestedPredicatesFields(b);!k||!sourceTerminationProductKnown(body)||!sourcePureFunctionNodeOwned(unfoldedPredVar)||!sourcePureFunctionNodeOwned(unfoldPermission){return nil,false}
 return sourceNestedTransformPredicateBodyRec(b,body,unfoldedPredVar,unfoldPermission,make(map[Exp]bool))
}
func sourceNestedTransformPredicateBodyRec(b *NestedPredicatesBase,body Exp,unfoldedPredVar *LocalVarDecl,unfoldPermission Exp,active map[Exp]bool)(Stmt,bool){
 if !sourceTerminationProductKnown(body)||active[body]{return nil,false}
 active[body]=true;defer delete(active,body)
 next:=func(e Exp)(Stmt,bool){return sourceNestedTransformPredicateBodyRec(b,e,unfoldedPredVar,unfoldPermission,active)}
 // Original AccessPredicate match precedes all BinExp cases.
 if ap,k:=body.(AccessPredicate);k{
   switch x:=ap.(type){
   case *FieldAccessPredicate:
     if _,k:=ScopedSourceAccessPermissionOption(x);!k{return nil,false}
     return actualSourceParsedEmptyStmt(),true
   case *PredicateAccessPredicate:
     nested,k:=sourceNestedPredicateFunction(b);if !k||nested.IsEmpty(){return nil,false}
     caller:=unfoldedPredVar
     loc,k:=sourceNestedPredicateLocation(x);if !k{return nil,false}
     callee,k:=sourceNestedUniquePredicateInstanceVar(b,loc);if !k{return nil,false}
     assLocation:=callee.LocalVar()
     loc,k=sourceNestedPredicateLocation(x);if !k{return nil,false}
     assign,k:=sourceNestedGeneratePredicateAssign(assLocation,loc);if !k{return nil,false}
     types,k:=sourceNestedRelationTypeMap(b);if !k{return nil,false}
     nested,k=sourceNestedPredicateFunction(b);if !k||nested.IsEmpty(){return nil,false}
     f:=nested.Get()
     args:=sourcewriterlist.Literal[Exp](callee.LocalVar(),caller.LocalVar())
     app,k:=sourceNewTerminationListMapApp(f,args,types,x.Pos(),NoInfo,NoTrafos);if !k{return nil,false}
     inhale:=NewInhale(app,x.Pos(),NoInfo,NoTrafos)
     return sourceTerminationProofSeqn(sourcewriterlist.Literal[Stmt](assign,inhale),sourcewriterlist.Literal[Declaration](callee),x.Pos(),NoInfo,NoTrafos)
   case *MagicWand:
     // Actual sys.error formatter/general exception held.
     return nil,false
   default:return nil,false
   }
 }
 switch x:=body.(type){
 case *CondExp:
   thn,k:=next(x.Thn());if !k{return nil,false}
   els,k:=next(x.Els());if !k{return nil,false}
   cond:=x.Cond()
   t,k:=sourceTerminationProofSeqn(sourcewriterlist.Literal[Stmt](thn),sourcewriterlist.Nil[Declaration](),x.Pos(),NoInfo,NoTrafos);if !k{return nil,false}
   e,k:=sourceTerminationProofSeqn(sourcewriterlist.Literal[Stmt](els),sourcewriterlist.Nil[Declaration](),x.Pos(),NoInfo,NoTrafos);if !k{return nil,false}
   return NewIf(cond,t,e,x.Pos(),NoInfo,NoTrafos),true
 case *Implies:
   thn,k:=next(x.Right());if !k{return nil,false}
   cond:=x.Left()
   t,k:=sourceTerminationProofSeqn(sourcewriterlist.Literal[Stmt](thn),sourcewriterlist.Nil[Declaration](),x.Pos(),NoInfo,NoTrafos);if !k{return nil,false}
   return NewIf(cond,t,actualSourceParsedEmptyStmt(),x.Pos(),NoInfo,NoTrafos),true
 case BinExp:
   left,k:=next(x.Left());if !k{return nil,false}
   right,k:=next(x.Right());if !k{return nil,false}
   return sourceTerminationProofSeqn(sourcewriterlist.Literal(left,right),sourcewriterlist.Nil[Declaration](),x.Pos(),NoInfo,NoTrafos)
 case UnExp:return next(x.Exp())
 default:return actualSourceParsedEmptyStmt(),true
 }
}
