// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// InverseFunctions.scala85–96 selected actual MagicWand List continuation.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceInverseWandListResult(p *sourceInverseWandPrefix)(*sourceInverseFunctionsResult,bool){
 if p==nil||!p.qvars.list.Known()||!p.invs.list.Known()||!p.invsOfArgs.list.Known()||!p.args.Known(){return nil,false}
 invArgs,invArgsConj,known:=sourceInverseWandConjunction(p);if !known{return nil,false}
 original,known:=sourceLibraryQuantifierFields(p.forall);if !known{return nil,false}
 triggers:=original.triggers
 conjunction,known:=sourceInverseArgsConjunction(invArgs,p.pos,p.info,p.errT);if !known{return nil,false}
 body:=NewImplies(p.cond,conjunction,p.pos,p.info,p.errT)
 axiom1,known:=ScopedSourceNewMixedLibraryForall(p.qvars,triggers,body,p.pos,p.info,p.errT);if !known{return nil,false}
 terms,known:=sourcewriterlist.CovariantView[*DomainFuncApp,Exp](p.invsOfArgs.list);if !known{return nil,false}
 trigger,known:=ScopedSourceNewLibraryTrigger(terms,p.pos,p.info,p.errT);if !known{return nil,false}
 axiom2Triggers:=sourcewriterlist.Literal(trigger)
 // Original independent inline qvars map/zip/toMap after actual trigger.
 m,known:=sourceInverseLocalVarMapFrom(p.qvars,p.invsOfArgs);if !known{return nil,false}
 cond,known:=sourceInverseReplaceLocalMap(p.cond,m);if !known{return nil,false}
 body=NewImplies(cond,invArgsConj,p.pos,p.info,p.errT)
 axiom2,known:=ScopedSourceNewLibraryForall(p.args,axiom2Triggers,body,p.pos,p.info,p.errT);if !known{return nil,false}
 // Original cond1 independent map, then separate wand substitution.
 m,known=sourceInverseLocalVarMapFrom(p.qvars,p.invsOfArgs);if !known{return nil,false}
 cond1,known:=sourceInverseReplaceLocalMap(p.cond,m);if !known{return nil,false}
 acc1,known:=sourceInverseWandReplace(p);if !known{return nil,false}
 terms,known=sourcewriterlist.CovariantView[*DomainFuncApp,Exp](p.invsOfArgs.list);if !known{return nil,false}
 trigger,known=ScopedSourceNewLibraryTrigger(terms,p.pos,p.info,p.errT);if !known{return nil,false}
 forallTriggers:=sourcewriterlist.Literal(trigger)
 body=NewImplies(cond1,acc1,p.pos,p.info,p.errT)
 forall1,known:=ScopedSourceNewLibraryForall(p.args,forallTriggers,body,p.pos,p.info,p.errT);if !known{return nil,false}
 fields:=ScopedSourceDomainListFields{Functions:p.invs.list,Axioms:sourcewriterlist.Nil[DomainAxiom](),TypVars:sourcewriterlist.Nil[*TypeVar]()}
 domain,known:=NewScopedSourceListDomain(p.domain,fields,p.pos,p.info,p.errT);if !known{return nil,false}
 pair:=sourceoption.Some(&sourceInverseFunctionsPair{p.invs,domain})
 axioms:=sourceoption.Some(sourcewriterlist.Literal(axiom1,axiom2))
 return &sourceInverseFunctionsResult{pair,axioms,forall1},true
}
