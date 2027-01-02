// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Statement.scala185–189 actual generated empty Label invariants.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceGeneratedLabelMarked(x *Label)bool{return x!=nil&&(x.sourceControlLabel!=nil||x.sourceMethodReturnLabel!=nil||x.sourceMethodReturnInvs!=nil)}
func sourceGeneratedLabelInvs(x *Label)(SourceDomainSeq[Exp],bool){
 if ScopedSourceMethodReturnLabelBound(x){return SourceDomainSeqVector(sourcewritervec.EmptySourceVector[Exp]()),true}
 if ScopedSourceControlLabelBound(x)&&x.sourceMethodReturnLabel==nil&&x.sourceMethodReturnInvs==nil{return SourceDomainSeqList(sourcewriterlist.Nil[Exp]()),true}
 return SourceDomainSeq[Exp]{},false
}
func sourceGeneratedLabelCheck(x *Label)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 invs,k:=sourceGeneratedLabelInvs(x);if !k{return no,false}
 _,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
    first,k:=sourceCheckNoResult(x);if !k{return nil,false}
    // Original empty invs.flatMap has no predicate callback, retained
    // canonical Nil or Vector0 from the actual marked receiver.
    var result sourcewriterlist.List[*ConsistencyError]
    if invs.list.Known(){result=sourcewriterlist.Concat(first,sourcewriterlist.Nil[*ConsistencyError]())}else{
       r,k:=sourcewritervec.BuildFrom(invs.vector,[]*ConsistencyError(nil));if !k{return nil,false}
       result=sourcewriterlist.AppendVector(first,r)
    }
    x.sourceNodeBase().sourceConcreteCheck=result;return result.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(x.sourceNodeBase().sourceConcreteCheck,v)})
 return x.sourceNodeBase().sourceConcreteCheck,known
}
