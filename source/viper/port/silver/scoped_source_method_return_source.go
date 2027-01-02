// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Program.scala444–452 original precondition return variable check.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceMethodPreLocalVars(e Exp)(sourcewriterlist.List[*LocalVar],bool){
 all,k:=sourceContractDeepCollect(e,func(n Node)bool{_,ok:=n.(*LocalVar);return ok});if !k{return sourcewriterlist.List[*LocalVar]{},false}
 return sourcewriterlist.NarrowView[Node,*LocalVar](all)
}
func sourceMethodReturnCheckFrom(pres SourceDomainSeq[Exp],returns SourceDomainSeq[*LocalVarDecl])(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 if !pres.known()||!returns.known(){return no,false}
 var vars SourceDomainSeq[*LocalVar]
 if pres.list.Known(){
    v,k:=sourcewriterlist.FlatMapSeq(pres.list,func(e Exp)(sourcewriterlist.List[*LocalVar],sourcewritervec.SourceWriterEffectVector[*LocalVar],bool){
       r,k:=sourceMethodPreLocalVars(e);return r,sourcewritervec.SourceWriterEffectVector[*LocalVar]{},k
    });if !k{return no,false};vars=SourceDomainSeqList(v)
 }else{
    var values []*LocalVar
    for i:=0;i<pres.vector.Len();i++{r,k:=sourceMethodPreLocalVars(pres.vector.At(i));if !k{return no,false};r.Each(func(v *LocalVar){values=append(values,v)})}
    v,k:=sourcewritervec.BuildFrom(pres.vector,values);if !k{return no,false};vars=SourceDomainSeqVector(v)
 }
 // Original var s = Seq.empty after full pres.flatMap; each return
 // independently completes filter before foreach of retained result.
 result:=sourcewriterlist.Nil[*ConsistencyError]()
 report:=func(v *LocalVar){result=sourcewriterlist.AppendOne(result,NewConsistencyError("Return variable "+v.Name()+" cannot be accessed in precondition.",v.Pos()))}
 visit:=func(r *LocalVarDecl)bool{
    pred:=func(v *LocalVar)(bool,bool){same,k:=SourceCauseStringEqual(v.Name(),r.Name());if !k||!same{return same,k};return SourceTypeEqual(v.Typ(),r.Typ())}
    if vars.list.Known(){
       selected,k:=sourcewriterlist.FilterQualified(vars.list,pred);if !k{return false};selected.Each(report);return true
    }
    // Selected fitting Vector0/1.filter law, all-pass same owner.
    if vars.vector.Len()>32{return false}
    var values []*LocalVar
    for i:=0;i<vars.vector.Len();i++{v:=vars.vector.At(i);same,k:=pred(v);if !k{return false};if same{values=append(values,v)}}
    selected:=vars.vector
    if len(values)!=selected.Len(){var k bool;selected,k=sourcewritervec.BuildFrom(selected,values);if !k{return false}}
    for i:=0;i<selected.Len();i++{report(selected.At(i))};return true
 }
 if returns.list.Known(){if !sourcewriterlist.Forall(returns.list,visit){return no,false}}else{for i:=0;i<returns.vector.Len();i++{if !visit(returns.vector.At(i)){return no,false}}}
 return result,true
}
