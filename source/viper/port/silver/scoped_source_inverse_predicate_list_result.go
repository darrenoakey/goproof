// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// InverseFunctions.scala65–73 selected actual predicate List continuation.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceInversePredicateListResult(p *sourceInversePredicatePrefix)(*sourceInverseFunctionsResult,bool){
 if p==nil||!p.args.list.Known()||!p.invs.list.Known()||!p.invsOfArgs.list.Known(){return nil,false}
 axioms,known:=sourceInversePredicateListAxioms(p);if !known{return nil,false}
 // Original complete formalArgs.map(_.localVar), then pred.name,
 // then actual PredicateAccess before permission Option.map.
 args,known:=sourcewriterlist.MapQualified(p.args.list,func(v *LocalVarDecl)(Exp,bool){
    if v==nil||v.Self()!=v{return nil,false}
    return v.LocalVar(),true
 })
 if !known{return nil,false}
 name:=p.pred.Name()
 loc,known:=sourceNewPredicateAccessList(args,name,p.pos,p.info,p.errT);if !known{return nil,false}
 originalPerm,known:=ScopedSourceAccessPermissionOption(p.acc);if !known{return nil,false}
 perm,known:=sourceAccessOptionMap(originalPerm,func(e Exp)(Exp,bool){
    // Independent actual qvars map/zip/toMap only when Some.
    m,known:=sourceInverseLocalVarMap(p);if !known{return nil,false}
    return sourceInverseReplaceLocalMap(e,m)
 })
 if !known{return nil,false}
 acc1,known:=ScopedSourceNewPredicateAccessPredicateOption(loc,perm,p.pos,p.info,p.errT);if !known{return nil,false}
 terms,known:=sourcewriterlist.CovariantView[*DomainFuncApp,Exp](p.invsOfArgs.list);if !known{return nil,false}
 trigger,known:=ScopedSourceNewLibraryTrigger(terms,p.pos,p.info,p.errT);if !known{return nil,false}
 triggers:=sourcewriterlist.Cons(trigger,sourcewriterlist.Nil[*Trigger]())
 body:=NewImplies(axioms.condition,acc1,p.pos,p.info,p.errT)
 forall1,known:=ScopedSourceNewLibraryForall(p.args.list,triggers,body,p.pos,p.info,p.errT);if !known{return nil,false}
 fields:=ScopedSourceDomainListFields{Functions:p.invs.list,Axioms:sourcewriterlist.Nil[DomainAxiom](),TypVars:sourcewriterlist.Nil[*TypeVar]()}
 domain,known:=NewScopedSourceListDomain(p.domain,fields,p.pos,p.info,p.errT);if !known{return nil,false}
 pair:=sourceoption.Some(&sourceInverseFunctionsPair{p.invs,domain})
 axs:=sourceoption.Some(sourcewriterlist.Literal(axioms.first,axioms.second))
 return &sourceInverseFunctionsResult{pair,axs,forall1},true
}
