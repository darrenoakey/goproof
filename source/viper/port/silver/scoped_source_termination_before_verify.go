// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationPlugin.scala243–290 selected source outer method.
package silver
func sourceTerminationBeforeVerify(x *TerminationPlugin,input *Program,format sourceDecreasesCommentString)(*Program,bool){
 owner,k:=sourceDefaultPluginFields(x);if !k||format==nil{return nil,false}
 // Original first deactivated guard inside actual posts helper, then
 // independent extractDecreasesClauses.execute on input.
 if !sourceTerminationCheckFunctionPosts(x,input){return nil,false}
 extracted,k:=sourceTerminationExtractProgram(x,input,format);if !k{return nil,false}
 // Independent original second deactivated call, no reuse.
 if x.deactivated(){return extracted,true}
 report:=func(e AbstractError)bool{
   err,ok:=e.(*ConsistencyError);return ok&&sourceTerminationReportConsistency(x,err)
 }
 // Original config != null && respectFunctionPrePermAmounts() short-
 // circuits for selected marked null-config plugin, no invented flag.
 if x.config!=nil{return nil,false}
 respect:=false
 trafo,k:=sourceNewTerminationTrafo(extracted,report,respect);if !k{return nil,false}
 // Technical source graph binding, no constructor/supplier invocation
 // before original independent graph lazy demands. Absence retains
 // earlier no-tuple/no-body admission, positive paths fail closed.
 if owner.terminationGraph!=nil&&!sourceBindTerminationGraphTrafo(trafo,x,owner.terminationGraph){return nil,false}
 return sourceTrafoGetTransformedProgram(trafo)
}
