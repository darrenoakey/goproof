// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// ImpureAssumeRewriter.scala219–248 original three Slim passes.
// Selected source state retains exact source List resets; actual
// rewriteQPs and rewrite/rewriteInhale inner rules separately held.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceImpureAssumeState struct{
 owner *ImpureAssumeRewriterT
 funcs sourcewriterlist.List[*DomainFunc]
 axioms sourcewriterlist.List[DomainAxiom]
 inverses sourcewriterlist.List[*DomainFunc]
 domains sourcewriterlist.List[*Domain]
}
type sourceImpureAssumeRules struct{
 // Both actual original matched Assume rules, separately supplied
 // only after their source bodies are implemented and reviewed.
 qps func(*Assume,*Program,*sourceImpureAssumeState)(Node,bool)
 assume func(*Assume,*Program,*sourceImpureAssumeState)(Node,bool)
}
func(o *ImpureAssumeRewriterT)sourceRewriteAssumePasses(p *Program,rules sourceImpureAssumeRules)(*Program,bool){
 if o==nil{return nil,false}
 if _,known:=ScopedSourceProgramFieldsOf(p);!known{return nil,false}
 if o.sourceState==nil{o.sourceState=&sourceImpureAssumeState{owner:o}}
 state:=o.sourceState;if state.owner!=o{return nil,false}
 // Actual original independent object field assignments Seq.empty.
 state.funcs=sourcewriterlist.Nil[*DomainFunc]()
 state.axioms=sourcewriterlist.Nil[DomainAxiom]()
 state.inverses=sourcewriterlist.Nil[*DomainFunc]()
 state.domains=sourcewriterlist.Nil[*Domain]()
 matches:=func(n Node)bool{_,ok:=n.(*Assume);return ok}
 first:=newSourceParsedSlimStrategy(matches,func(n Node)(Node,bool){
    if rules.qps==nil{return nil,false}
    a,ok:=n.(*Assume);if !ok{return nil,false};return rules.qps(a,p,state)
 })
 inv,known:=first.execute(p);if !known{return nil,false}
 pInvs,ok:=inv.(*Program);if !ok{return nil,false}
 second:=newSourceParsedSlimStrategy(matches,func(n Node)(Node,bool){
    if rules.assume==nil{return nil,false}
    a,ok:=n.(*Assume);if !ok{return nil,false};return rules.assume(a,pInvs,state)
 })
 assumed,known:=second.execute(pInvs);if !known{return nil,false}
 pAssume,ok:=assumed.(*Program);if !ok{return nil,false}
 // Original direct source branch and short-circuit funcs.isEmpty
 // before domains.isEmpty (not inverses/axioms).
 if state.funcs.IsEmpty()&&state.domains.IsEmpty(){return pAssume,true}
 third:=newSourceParsedSlimStrategy(func(n Node)bool{_,ok:=n.(*Program);return ok},func(n Node)(Node,bool){
    root,ok:=n.(*Program);if !ok{return nil,false}
    f,known:=ScopedSourceProgramFieldsOf(root);if !known{return nil,false}
    // Actual fresh assume Domain first, then independent root domain
    // concat and :+; retained other primary source Lists.
    domain,known:=NewScopedSourceListDomain(o.domainName,ScopedSourceDomainListFields{Functions:state.funcs,Axioms:state.axioms,TypVars:sourcewriterlist.Nil[*TypeVar]()},NoPosition,Synthesized,NoTrafos)
    if !known{return nil,false}
    combined:=sourcewriterlist.Concat(f.Domains,state.domains)
    f.Domains=sourcewriterlist.AppendOne(combined,domain)
    return NewScopedSourceProgram(f,root.Pos(),root.Info(),root.ErrT())
 })
 result,known:=third.execute(pAssume);if !known{return nil,false}
 selected,ok:=result.(*Program);return selected,ok
}
