// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationPlugin.scala79–86 predicate instance rule.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceTerminationPredicateNameExists(input *PProgram,id *PIdnRef)(bool,bool){
 o,known:=sourcePProgramFields(input);if !known{return false,false}
 // Original input.predicates.exists(_.idndef.name == idnUse.name)
 // ordered short-circuit and repeated right getter per actual callback.
 for rest:=o.predicates;!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){
  p:=sourcewriterlist.Head(rest);if _,known:=sourcePPredicateFields(p);!known{return false,false}
  if p.Idndef().Name()==id.Name(){return true,true}
 }
 return false,true
}
func sourceTerminationPredicateRewriteCall(input *PProgram,call *PCall)(PNode,bool,bool){
 o,known:=sourcePCallFields(call);if !known{return nil,false,false}
 if o.annotation.IsDefined(){return nil,false,true}
 exists,known:=sourceTerminationPredicateNameExists(input,o.id);if !known||!exists{return nil,false,known}
 // Actual fresh implied marker, then typed retype, retained args and
 // original matched PCall pos in constructor second list.
 marker:=PReservedObj.Implied(PMarkerSymbol)
 id:=PIdnRef_Retype[*PPredicate](o.id)
 args:=o.args
 pos:=call.Pos()
 next,known:=sourceNewPPredicateInstance(marker,id,args,pos)
 return next,known,known
}
func sourceTerminationPredicateRule(input *PProgram,n PNode)(PNode,bool){
 if !sourcePNodeOwned(n){return nil,false}
 switch x:=n.(type){
 case *PCall:
  next,matched,known:=sourceTerminationPredicateRewriteCall(input,x);if !known{return nil,false};if matched{return next,true}
 case *PAccPred:
  o,known:=sourceParserOpFields(x);if !known||o.kind!=11{return nil,false}
  pair,known:=sourceMaybePairFields(o.accAmount.Inner());if !known{return nil,false}
  // Original primary PGrouped/PMaybePairArgument first field,
  // not derived acc predicate permission or loc accessor.
  if pc,ok:=pair.first.(*PCall);ok{
   next,matched,known:=sourceTerminationPredicateRewriteCall(input,pc);if !known{return nil,false};if matched{return next,true}
  }
 }
 return n,true // original catchall matched case d => d
}
