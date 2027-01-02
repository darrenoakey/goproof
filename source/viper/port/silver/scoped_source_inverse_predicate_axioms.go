// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// InverseFunctions.scala58–68 actual predicate List branch independent axioms/condition.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceInversePredicateAxioms struct{first,second *Forall;condition Exp}
func sourceInversePredicateListAxioms(p *sourceInversePredicatePrefix)(*sourceInversePredicateAxioms,bool){
 if p==nil||!p.qvars.list.Known()||!p.args.list.Known()||!p.invsOfArgs.list.Known(){return nil,false}
 invArgs,known:=sourceInversePredicateInvArgs(p);if !known{return nil,false}
 substitution,known:=sourceInverseLocalVarMap(p);if !known{return nil,false}
 invArgs1,known:=sourceInversePredicateInvArgs1(p,substitution);if !known{return nil,false}
 invArgsConj,known:=sourceInverseArgsConjunction(invArgs1,p.pos,p.info,p.errT);if !known{return nil,false}
 // Actual qvars then independent forall.triggers before the
 // inline original invArgs.tail.foldLeft(invArgs.head).
 triggers,known:=sourceLibraryQuantifierFields(p.forall);if !known{return nil,false}
 originalTriggers:=triggers.triggers
 conjunction,known:=sourceInverseArgsConjunction(invArgs,p.pos,p.info,p.errT);if !known{return nil,false}
 axiom1Body:=NewImplies(p.cond,conjunction,p.pos,p.info,p.errT)
 axiom1,known:=ScopedSourceNewMixedLibraryForall(p.qvars,originalTriggers,axiom1Body,p.pos,p.info,p.errT);if !known{return nil,false}
 // Original formalArgs then fresh Seq(Trigger(...)), retained inner
 // mapped inverse terms List, before a second independent toMap.
 terms,known:=sourcewriterlist.CovariantView[*DomainFuncApp,Exp](p.invsOfArgs.list);if !known{return nil,false}
 trigger,known:=ScopedSourceNewLibraryTrigger(terms,p.pos,p.info,p.errT);if !known{return nil,false}
 axiom2Triggers:=sourcewriterlist.Cons(trigger,sourcewriterlist.Nil[*Trigger]())
 substitution,known=sourceInverseLocalVarMap(p);if !known{return nil,false}
 cond,known:=sourceInverseReplaceLocalMap(p.cond,substitution);if !known{return nil,false}
 axiom2Body:=NewImplies(cond,invArgsConj,p.pos,p.info,p.errT)
 axiom2,known:=ScopedSourceNewLibraryForall(p.args.list,axiom2Triggers,axiom2Body,p.pos,p.info,p.errT);if !known{return nil,false}
 // Original separate cond1 recomputes complete qvars map/zip/toMap.
 substitution,known=sourceInverseLocalVarMap(p);if !known{return nil,false}
 cond1,known:=sourceInverseReplaceLocalMap(p.cond,substitution);if !known{return nil,false}
 return &sourceInversePredicateAxioms{axiom1,axiom2,cond1},true
}
