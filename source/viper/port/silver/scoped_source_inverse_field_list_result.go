// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// InverseFunctions.scala36–50 selected actual field branch List receiver.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceInverseFieldLibraryListResult(p *sourceInverseFieldPrefix)(*sourceInverseFunctionsResult,bool){
 if p==nil||!p.qvars.list.Known()||!p.invs.list.Known()||!p.invsOfR.list.Known(){return nil,false}
 equalities,known:=sourceInverseFieldEqualities(p);if !known{return nil,false}
 original,known:=sourceLibraryQuantifierFields(p.forall);if !known{return nil,false}
 // Original retained qvars, independently read forall.triggers then
 // implication and actual constructor. No trigger remap.
 triggers:=original.triggers
 implication:=NewImplies(p.cond,equalities,p.pos,p.info,p.errT)
 axiom1,known:=ScopedSourceNewMixedLibraryForall(p.qvars,triggers,implication,p.pos,p.info,p.errT)
 if !known{return nil,false}
 replaced,known:=sourceInverseFieldReplace(p);if !known{return nil,false}
 // Each original Seq(r) and Seq(Trigger(...)) is independently fresh.
 axiom2Vars:=sourcewriterlist.Cons(p.r,sourcewriterlist.Nil[*LocalVarDecl]())
 terms,known:=sourcewriterlist.CovariantView[*DomainFuncApp,Exp](p.invsOfR.list);if !known{return nil,false}
 trigger,known:=ScopedSourceNewLibraryTrigger(terms,p.pos,p.info,p.errT);if !known{return nil,false}
 axiom2Triggers:=sourcewriterlist.Cons(trigger,sourcewriterlist.Nil[*Trigger]())
 cmp:=NewEqCmp(replaced.receiver,p.r.LocalVar(),p.pos,p.info,p.errT)
 body:=NewImplies(replaced.cond,cmp,p.pos,p.info,p.errT)
 axiom2,known:=ScopedSourceNewLibraryForall(axiom2Vars,axiom2Triggers,body,p.pos,p.info,p.errT);if !known{return nil,false}
 r:=p.r.LocalVar()
 loc,ok:=p.acc.Loc().(*FieldAccess);if !ok||loc==nil||loc.Self()!=loc{return nil,false}
 access:=NewFieldAccess(r,loc.Field(),NoPosition,NoInfo,NoTrafos)
 acc1,known:=ScopedSourceNewFieldAccessPredicateOption(access,replaced.perm,NoPosition,NoInfo,NoTrafos);if !known{return nil,false}
 forallVars:=sourcewriterlist.Cons(p.r,sourcewriterlist.Nil[*LocalVarDecl]())
 terms,known=sourcewriterlist.CovariantView[*DomainFuncApp,Exp](p.invsOfR.list);if !known{return nil,false}
 trigger,known=ScopedSourceNewLibraryTrigger(terms,NoPosition,NoInfo,NoTrafos);if !known{return nil,false}
 forallTriggers:=sourcewriterlist.Cons(trigger,sourcewriterlist.Nil[*Trigger]())
 forallBody:=NewImplies(replaced.cond,acc1,p.pos,p.info,p.errT)
 forall1,known:=ScopedSourceNewLibraryForall(forallVars,forallTriggers,forallBody,p.pos,p.info,p.errT);if !known{return nil,false}
 fields:=ScopedSourceDomainListFields{Functions:p.invs.list,Axioms:sourcewriterlist.Nil[DomainAxiom](),TypVars:sourcewriterlist.Nil[*TypeVar]()}
 domain,known:=NewScopedSourceListDomain(p.domain,fields,p.pos,p.info,p.errT);if !known{return nil,false}
 pair:=sourceoption.Some(&sourceInverseFunctionsPair{p.invs,domain})
 axioms:=sourceoption.Some(sourcewriterlist.Cons(axiom1,sourcewriterlist.Cons(axiom2,sourcewriterlist.Nil[*Forall]())))
 return &sourceInverseFunctionsResult{pair,axioms,forall1},true
}
