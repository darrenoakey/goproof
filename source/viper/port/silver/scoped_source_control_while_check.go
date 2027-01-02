// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Statement.scala171–180 actual selected old ControlWhile source Check.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceControlWhileNodes(x *While)(sourcewriterlist.List[Node],bool){
 var no sourcewriterlist.List[Node]
 cond,invs,body,k:=ScopedSourceControlWhileFields(x);if !k{return no,false}
 // Original Seq(cond) ++ invs (actual older Vector) strict List
 // appendedAll, independent Seq(body) then List concat.
 first:=sourcewriterlist.Literal[Node](cond);index:=0
 prefix,k:=sourcewriterlist.FromIteratorQualified(func()(Node,bool,bool){
    if !first.IsEmpty(){v:=sourcewriterlist.Head(first);first=sourcewriterlist.DropOne(first);return v,true,true}
    if index>=len(invs.values){return nil,false,true}
    v:=invs.values[index];index++;return v,true,true
 });if !k{return no,false}
 return sourcewriterlist.Concat(prefix,sourcewriterlist.Literal[Node](body)),true
}
func sourceControlWhileFlatMap(v ScopedSourceControlWhileInvariants,f func(Exp)(sourcewriterlist.List[*ConsistencyError],bool))(sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){
 var no sourcewritervec.SourceWriterEffectVector[*ConsistencyError]
 if !v.known()||f==nil{return no,false}
 var values []*ConsistencyError
 for _,e:=range v.values{
    r,k:=f(e);if !k||!r.Known(){return no,false};r.Each(func(e *ConsistencyError){values=append(values,e)})
 }
 // Actual fresh strict result, not a conversion of the old input.
 return sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[*ConsistencyError](),values)
}
func sourceControlWhileCheck(x *While)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 cond,invs,_,k:=ScopedSourceControlWhileFields(x);if !k{return no,false}
 _,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
    result,k:=sourceCheckNoResult(x);if !k{return nil,false}
    pure,k:=sourceCheckPureList(cond);if !k{return nil,false}
    result=sourcewriterlist.Concat(result,pure)
    nonPost,k:=sourceControlWhileFlatMap(invs,sourceContractNonPostList);if !k{return nil,false}
    result=sourcewriterlist.AppendVector(result,nonPost)
    subtype,k:=sourceCheckBoolList(cond,"While loop condition must be of type Bool, but found ");if !k{return nil,false}
    result=sourcewriterlist.Concat(result,subtype)
    perms,k:=sourceControlWhileFlatMap(invs,sourceContractNoPermForpermList);if !k{return nil,false}
    result=sourcewriterlist.AppendVector(result,perms)
    x.sourceNodeBase().sourceConcreteCheck=result;return result.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(x.sourceNodeBase().sourceConcreteCheck,v)})
 return x.sourceNodeBase().sourceConcreteCheck,known
}
