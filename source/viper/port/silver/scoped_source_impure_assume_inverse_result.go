// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// InverseFunctions.scala19–23/101–102 and ImpureAssumeRewriter.scala
// 198–210 original source tuple/Option case and state update.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceInverseFunctionsPair struct{
 functions SourceDomainSeq[*DomainFunc]
 domain *Domain
}
type sourceInverseFunctionsResult struct{
 domain sourceoption.Option[*sourceInverseFunctionsPair]
 axioms sourceoption.Option[sourcewriterlist.List[*Forall]]
 forall *Forall
}
type sourceInverseMatchedRule func(*scopedSourceQuantifiedPermissionMatch,*Program)(*sourceInverseFunctionsResult,bool)
func sourceGetFreshInverseSelected(f *Forall,p *Program,matched sourceInverseMatchedRule)(*sourceInverseFunctionsResult,bool){
 actual,known:=sourceQuantifiedPermissionMatch(f);if !known{return nil,false}
 if actual.IsEmpty(){
    // Actual fresh Tuple3, both fields canonical None, same forall.
    return &sourceInverseFunctionsResult{sourceoption.None[*sourceInverseFunctionsPair](),sourceoption.None[sourcewriterlist.List[*Forall]](),f},true
 }
 if matched==nil{return nil,false}
 return matched(actual.Get(),p)
}
func sourceImpureAssumeForall(f *Forall,p *Program,state *sourceImpureAssumeState,matched sourceInverseMatchedRule)(Exp,bool){
 if state==nil||!state.inverses.Known()||!state.domains.Known(){return nil,false}
 result,known:=sourceGetFreshInverseSelected(f,p,matched)
 if !known||result==nil||!result.domain.Known()||!result.axioms.Known(){return nil,false}
 // Original case (Some((invs,domain)), Some(axs), forall1).
 if result.domain.IsEmpty()||result.axioms.IsEmpty(){return f,true}
 pair:=result.domain.Get();if pair==nil||!pair.functions.known()||pair.domain==nil{return nil,false}
 axioms:=result.axioms.Get()
 if !axioms.Known(){return nil,false}
 // Original inverses ++= invs, then domains :+= domain.
 if pair.functions.list.Known(){state.inverses=sourcewriterlist.Concat(state.inverses,pair.functions.list)}else{state.inverses=sourcewriterlist.AppendVector(state.inverses,pair.functions.vector)}
 state.domains=sourcewriterlist.AppendOne(state.domains,pair.domain)
 // Original axs.tail.foldLeft[Exp](axs.head) then And(ax,forall1)().
 if axioms.IsEmpty(){return nil,false}
 tail:=sourcewriterlist.DropOne(axioms)
 var ax Exp=sourcewriterlist.Head(axioms)
 tail.Each(func(q *Forall){ax=NewAnd(ax,q,NoPosition,NoInfo,NoTrafos)})
 if result.forall==nil||!sourcePureFunctionNodeOwned(result.forall){return nil,false}
 return NewAnd(ax,result.forall,NoPosition,NoInfo,NoTrafos),true
}
