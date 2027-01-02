// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Consistency.scala76–94/156–177/195–211 actual source checks.
package silver
import("fmt";"reflect";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/rt")
func sourceContractNoMatch(n Node,match func(Node)(bool,bool))(bool,bool){
 found:=false
 completed:=sourceProgramPreorder(n,func(c Node)bool{v,k:=match(c);if !k{return false};if v{found=true;return false};return true},make(map[Node]bool))
 if found{return false,true};return completed,completed
}
func sourceContractNoLabelledOld(n Node)(bool,bool){
 return sourceContractNoMatch(n,func(n Node)(bool,bool){
    x,ok:=n.(*LabelledOld);if !ok{return false,true}
    same,k:=SourceCauseStringEqual(x.OldLabel(),LabelledOldObj.LhsOldLabel());return !same,k
 })
}
func sourceContractContains(root,target Node)(bool,bool){
 if !sourceProgramScopeProductAdmitted(target){return false,false}
 no,k:=sourceContractNoMatch(root,func(n Node)(bool,bool){
    // Stable pattern target is the equality receiver.
    if reflect.TypeOf(target)!=reflect.TypeOf(n){return false,true}
    return sourceProgramScopeNodeEqual(target,n,make(map[sourceParsedNodePair]bool))
 })
 return !no,k
}
func sourceContractNoPermForpermList(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 perms,k:=sourceContractDeepCollect(e,func(n Node)bool{switch n.(type){case *CurrentPerm,*ForPerm:return true};return false});if !k{return no,false}
 ies,k:=sourceContractDeepCollect(e,func(n Node)bool{_,ok:=n.(*InhaleExhaleExp);return ok});if !k{return no,false}
 return sourcewriterlist.FlatMapSeq(perms,func(p Node)(sourcewriterlist.List[*ConsistencyError],sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){
    var noV sourcewritervec.SourceWriterEffectVector[*ConsistencyError]
    selected:=sourceoption.None[Node]()
    // Original find of first inhale/exhale containing this concrete
    // perm node, with stable target equality, then Some/None match.
    known:=true
    sourcewriterlist.Forall(ies,func(ie Node)bool{
       found,k:=sourceContractContains(ie,p);known=k;if !k{return false}
       if found{selected=sourceoption.Some(ie);return false};return true
    })
    if !known{return no,noV,false}
    r:=sourcewriterlist.Nil[*ConsistencyError]()
    if selected.IsEmpty(){pos,k:=p.(Positioned);if !k{return no,noV,false};r=sourcewriterlist.Literal(NewConsistencyError("Perm and forperm in this context are only allowed if nested under inhale-exhale assertions.",pos.Pos()))}
    return r,noV,true
 })
}
func sourceContractError(ok bool,known bool,message func()string,pos func()Position)(sourcewriterlist.List[*ConsistencyError],bool){
 if !known{return sourcewriterlist.List[*ConsistencyError]{},false}
 if ok{return sourcewriterlist.Nil[*ConsistencyError](),true}
 return sourcewriterlist.Literal(NewConsistencyError(message(),pos())),true
}
func sourceContractNoResultList(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){
 ok,k:=sourceSelectedNoClass(e,func(n Node)bool{_,ok:=n.(*Result);return ok})
 return sourceContractError(ok,k,func()string{return "Result variables are only allowed in postconditions of functions."},e.Pos)
}
func sourceContractNonPostList(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 ok,k:=sourceQuantifiedBoolSubtype(e)
 first,k:=sourceContractError(ok,k,func()string{return fmt.Sprintf("Contract %s: %s must be boolean.",rt.Str(e),rt.Str(e.Typ()))},e.Pos);if !k{return no,false}
 second,k:=sourceContractNoResultList(e);if !k{return no,false};return sourcewriterlist.Concat(first,second),true
}
func sourceContractPostList(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 ok,k:=sourceQuantifiedBoolSubtype(e)
 first,k:=sourceContractError(ok,k,func()string{return fmt.Sprintf("Postcondition %s: %s must be boolean.",rt.Str(e),rt.Str(e.Typ()))},e.Pos);if !k{return no,false}
 ok,k=sourceContractNoLabelledOld(e)
 second,k:=sourceContractError(ok,k,func()string{return "Labelled-old expressions are not allowed in postconditions."},e.Pos);if !k{return no,false}
 return sourcewriterlist.Concat(first,second),true
}
func sourceContractPreList(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 ok,k:=sourceQuantifiedBoolSubtype(e)
 prefix,k:=sourceContractError(ok,k,func()string{return fmt.Sprintf("Precondition %s: %s must be boolean.",rt.Str(e),rt.Str(e.Typ()))},e.Pos);if !k{return no,false}
 ok,k=sourceSelectedNoClass(e,func(n Node)bool{_,ok:=n.(*Old);return ok})
 first,k:=sourceContractError(ok,k,func()string{return "Old expressions are not allowed in preconditions."},e.Pos);if !k{return no,false}
 prefix=sourcewriterlist.Concat(prefix,first)
 ok,k=sourceContractNoLabelledOld(e)
 second,k:=sourceContractError(ok,k,func()string{return "Labelled-old expressions are not allowed in preconditions."},e.Pos);if !k{return no,false}
 prefix=sourcewriterlist.Concat(prefix,second)
 third,k:=sourceContractNoResultList(e);if !k{return no,false};return sourcewriterlist.Concat(prefix,third),true
}
