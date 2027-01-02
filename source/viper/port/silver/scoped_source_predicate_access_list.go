// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Expression.scala478–496 actual selected PredicateAccess List first list,
// independent body/check/typ attributes and immutable source owner.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourcePredicateAccessListOwner struct{
 self *PredicateAccess
 name string
 args sourcewriterlist.List[Exp]
 check sourcewriterlist.List[*ConsistencyError]
}
func sourcePredicateAccessListMarked(x *PredicateAccess)bool{return x!=nil&&x.sourcePredicateList!=nil}
func sourceNewPredicateAccessList(args sourcewriterlist.List[Exp],name string,pos Position,info Info,errT ErrorTrafo)(*PredicateAccess,bool){
 if !args.Known()||!sourcewriterlist.Forall(args,sourcePureFunctionNodeOwnedExp){return nil,false}
 x:=NewPredicateAccess(args.Values(),name,pos,info,errT)
 x.sourcePredicateList=&sourcePredicateAccessListOwner{self:x,name:name,args:args}
 _,known:=sourcePredicateAccessListArgs(x);return x,known
}
func sourcePredicateAccessListArgs(x *PredicateAccess)(sourcewriterlist.List[Exp],bool){
 var no sourcewriterlist.List[Exp]
 if !sourcePredicateAccessListMarked(x)||x.Self()!=x||ScopedSourcePredicateAccessVectorMarked(x){return no,false}
 o:=x.sourcePredicateList
 if o.self!=x||o.name!=x.predicateName||!sourceProgramListMatches(o.args,x.args2)||!sourcewriterlist.Forall(o.args,sourcePureFunctionNodeOwnedExp){return no,false}
 return o.args,true
}
func sourcePredicateAccessListNodes(x *PredicateAccess)(sourcewriterlist.List[Node],bool){
 var no sourcewriterlist.List[Node]
 args,known:=sourcePredicateAccessListArgs(x);if !known{return no,false}
 nodes,known:=sourcewriterlist.CovariantView[Exp,Node](args);if !known{return no,false}
 return sourcewriterlist.Concat(nodes,sourcewriterlist.Literal[Node](x.Typ())),true
}
func sourcePredicateAccessListCheck(x *PredicateAccess)[]*ConsistencyError{
 args,known:=sourcePredicateAccessListArgs(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source List PredicateAccess check"})}
 o:=x.sourcePredicateList
 result,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
    result,k:=sourceApplicationPureList(args);if !k{return nil,false};o.check=result
    return o.check.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.check,v)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source List PredicateAccess Check cache"})};return result
}
func sourcePredicateAccessListWithMeta(x *PredicateAccess,second []any)(*PredicateAccess,bool){
 args,known:=sourcePredicateAccessListArgs(x);if !known||len(second)!=3{return nil,false}
 c:=x.Children();if len(c)!=2||!sourceProgramMetadataSlot(c[0],x.args2,args){return nil,false}
 name,ok:=c[1].(string);if !ok||name!=x.predicateName{return nil,false}
 pos,ok:=second[0].(Position);if !ok{return nil,false}
 info,ok:=second[1].(Info);if !ok{return nil,false}
 errT,ok:=second[2].(ErrorTrafo);if !ok{return nil,false}
 return sourceNewPredicateAccessList(args,name,pos,info,errT)
}
