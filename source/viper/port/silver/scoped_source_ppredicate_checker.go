// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original PredicateInstancePASTExtension.scala27–47 actual internal
// checker, retained ArrayDeque alias and forceSubstitution.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceTypeCheckerPredicateInstance(t *TypeChecker,x *PPredicateInstance)(sourceoption.Option[sourcewriterlist.List[string]],bool){
 var no sourceoption.Option[sourcewriterlist.List[string]]
 if _,known:=sourceTypeCheckerFields(t);!known{return no,false}
 o,known:=sourcePPredicateInstanceFields(x);if !known{return no,false}
 decls,known:=sourceIdnUseDecls(o.id);if !known{return no,false}
 if decls.IsEmpty(){
  // Original first if yields an ignored Some, then independently
  // evaluates the next if. Do not turn it into an early return.
  _=sourceoption.Some(sourcewriterlist.Literal("undefined predicate instance `"+o.id.Name()+"`"))
 }
 decls,known=sourceIdnUseDecls(o.id);if !known{return no,false}
 if decls.Len()>1{return sourceoption.Some(sourcewriterlist.Literal("ambiguous predicate instance `"+o.id.Name()+"`")),true}
 // Original independent retype, same args, canonical None, current pos.
 id:=PIdnRef_Retype[*PPredicate](o.id)
 args:=o.args
 annotation:=sourceoption.None[*sourcePCallAnnotation]()
 temp:=newSourcePCall(id,args,annotation,x.Pos())
 if !sourceTypeCheckerCheckSimpleInternal(t,temp){return no,false}
 // Read actual predicateAccess.typeSubstitutions once. Retain exact
 // original ArrayDeque, not a List or native slice copy.
 state,known:=sourceParserOpDequeFields(temp);if !known{return no,false}
 o.deque=state.deque
 o.alias=temp
 return sourceoption.None[sourcewriterlist.List[string]](),true
}
func sourcePredicateInstanceForce(x *PPredicateInstance,ts PTypeSubstitution)bool{
 o,known:=sourcePPredicateInstanceFields(x);if !known{return false}
 args,known:=sourcePDelimitedToSeq(o.args.Inner());if !known{return false}
 return sourcewriterlist.Forall(args,func(e PExp)bool{return sourceSimpleExpressionForce(e,ts)})
}
