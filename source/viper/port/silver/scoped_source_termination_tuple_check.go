// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original DecreasesCheck.scala76–97/172–178 actual tuple check.
package silver
import "gobra-direct/viper/deps/sourceoption"
func sourceTerminationMissingDomainFunction(base *DecreasesCheckBase,factory *ReasonTrafoFactory,decreasing bool)bool{
 o,k:=sourceDecreasesCheckFields(base);if !k{return false}
 self,k:=o.self.(*Trafo);if !k{return false}
 // Original offendingNode.pos first, then reportError callback
 // receiver, then fresh ConsistencyError exact message.
 pos:=factory.OffendingNode().Pos()
 owner,k:=sourceTrafoFields(self);if !k{return false}
 report:=owner.report
 message:=`function "bounded" is required but not defined.`
 if decreasing{message=`function "decreasing" is required but not declared.`}
 err,k:=sourceNewConsistencyError(message,pos);return k&&report(err)
}
func sourceTerminationCreateTupleCheck(base *DecreasesCheckBase,condition sourceoption.Option[Exp],bigger,smaller SourceDomainSeq[Exp],errT *ErrTrafo,factory *ReasonTrafoFactory)(Stmt,bool){
 if !condition.Known()||!bigger.known()||!smaller.known(){return nil,false}
 if _,k:=sourceErrTrafoFields(errT);!k{return nil,false}
 if _,k:=sourceReasonFactoryFields(factory);!k{return nil,false}
 o,k:=sourceDecreasesCheckFields(base);if !k{return nil,false}
 missing:=o.decreasingFunc.IsEmpty()
 if !missing{o,k=sourceDecreasesCheckFields(base);if !k{return nil,false};missing=o.boundedFunc.IsEmpty()}
 if missing{
   o,k=sourceDecreasesCheckFields(base);if !k{return nil,false}
   if o.decreasingFunc.IsEmpty(){if !sourceTerminationMissingDomainFunction(base,factory,true){return nil,false}}
   o,k=sourceDecreasesCheckFields(base);if !k{return nil,false}
   if o.boundedFunc.IsEmpty(){if !sourceTerminationMissingDomainFunction(base,factory,false){return nil,false}}
   return actualSourceParsedEmptyStmt(),true
 }
 lex,k:=sourceTerminationLexExpression(base,bigger,smaller,factory);if !k{return nil,false}
 reason,k:=sourceReasonFactoryGenerate(factory,factory.OffendingNode(),3);if !k{return nil,false}
 var exp Exp
 if condition.IsDefined(){c:=condition.Get();if !sourcePureFunctionNodeOwned(c){return nil,false};exp=NewImplies(c,lex,lex.Pos(),lex.Info(),reason)}else{exp=lex}
 return NewAssert(exp,lex.Pos(),lex.Info(),errT),true
}
