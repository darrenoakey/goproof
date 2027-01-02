// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original Statement.scala171 and Nodes.scala primary parsed While List.
package silver
import(
 "fmt"
 "gobra-direct/viper/rt"
 "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceParsedWhileOwner struct{
 self *While
 cond Exp
 invs sourcewriterlist.List[Exp]
 body *Seqn
 check sourcewriterlist.List[*ConsistencyError]
}
func sourceParsedWhileMarked(x *While)bool{return x!=nil&&x.sourceParsedWhile!=nil}
func newSourceParsedWhile(cond Exp,invs sourcewriterlist.List[Exp],body *Seqn,pos Position,info Info,trafo ErrorTrafo)(*While,bool){
 if !sourcePureFunctionNodeOwnedExp(cond)||!invs.Known()||!sourcewriterlist.Forall(invs,sourcePureFunctionNodeOwnedExp){return nil,false}
 if _,known:=sourceTerminationSeqnAnyFields(body);!known{return nil,false}
 x:=NewWhile(cond,invs.Values(),body,pos,info,trafo)
 x.sourceParsedWhile=&sourceParsedWhileOwner{self:x,cond:cond,invs:invs,body:body}
 _,known:=sourceParsedWhileFields(x);return x,known
}
func sourceParsedWhileFields(x *While)(*sourceParsedWhileOwner,bool){
 if !sourceParsedWhileMarked(x)||x.Self()!=x||x.sourceOutlineWhile!=nil{return nil,false}
 o:=x.sourceParsedWhile
 if o.self!=x||!sourceParsedFixedSlotMatches(o.cond,x.cond)||o.body!=x.body||!sourceProgramListMatches(o.invs,x.invs)||!sourcewriterlist.Forall(o.invs,sourcePureFunctionNodeOwnedExp){return nil,false}
 if _,known:=sourceTerminationSeqnAnyFields(o.body);!known{return nil,false}
 return o,true
}
func sourceParsedWhileNodes(x *While)(sourcewriterlist.List[Node],bool){
 var no sourcewriterlist.List[Node]
 o,known:=sourceParsedWhileFields(x);if !known{return no,false}
 cond:=sourcewriterlist.Literal[Node](o.cond)
 invs,known:=sourcewriterlist.CovariantView[Exp,Node](o.invs);if !known{return no,false}
 prefix:=sourcewriterlist.Concat(cond,invs)
 return sourcewriterlist.Concat(prefix,sourcewriterlist.Literal[Node](o.body)),true
}
func sourceParsedWhileWithMeta(x *While,second []any)(*While,bool){
 o,known:=sourceParsedWhileFields(x);if !known||len(second)!=3{return nil,false}
 c:=x.Children();if len(c)!=3||!sourceParsedFixedSlotMatches(c[0],o.cond)||!sourceProgramMetadataSlot(c[1],x.invs,o.invs)||!sourceParsedFixedSlotMatches(c[2],o.body){return nil,false}
 pos,ok:=second[0].(Position);if !ok{return nil,false}
 info,ok:=second[1].(Info);if !ok{return nil,false}
 trafo,ok:=second[2].(ErrorTrafo);if !ok{return nil,false}
 return newSourceParsedWhile(o.cond,o.invs,o.body,pos,info,trafo)
}

// Original five Check regions, retaining the result in the same
// lazy cell. Native inner Consistency diagnostic projections/format
// and visitor backing are not newly source-qualified here.
func sourceParsedWhileCheck(x *While)[]*ConsistencyError{
 o,known:=sourceParsedWhileFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed While Check owner"})}
 result,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
    first:=sourcewriterlist.Nil[*ConsistencyError]()
    if !Consistency.NoResult(x){first=sourcewriterlist.Literal(NewConsistencyError("Result variables are only allowed in postconditions of functions.",x.Pos()))}
    pure,known:=sourceQuantifiedPure(o.cond);if !known{return nil,false}
    pureErrors:=sourcewriterlist.Nil[*ConsistencyError]()
    if !pure{message:=fmt.Sprintf("%s is non pure and appears where only pure expressions are allowed.",rt.Str(o.cond));pureErrors=sourcewriterlist.Literal(NewConsistencyError(message,o.cond.Pos()))}
    prefix:=sourcewriterlist.Concat(first,pureErrors)
    nonPost,k:=sourceContractErrorsList(o.invs,sourceContractNonPostList);if !k{return nil,false}
    prefix=sourcewriterlist.Concat(prefix,nonPost)
    subtype,known:=sourceQuantifiedBoolSubtype(o.cond);if !known{return nil,false}
    subtypeErrors:=sourcewriterlist.Nil[*ConsistencyError]()
    if !subtype{message:=fmt.Sprintf("While loop condition must be of type Bool, but found %s",rt.Str(o.cond.Typ()));subtypeErrors=sourcewriterlist.Literal(NewConsistencyError(message,o.cond.Pos()))}
    prefix=sourcewriterlist.Concat(prefix,subtypeErrors)
    perms,k:=sourceContractErrorsList(o.invs,sourceContractNoPermForpermList);if !k{return nil,false}
    o.check=sourcewriterlist.Concat(prefix,perms);return o.check.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.check,v)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed While Check"})};return result
}
