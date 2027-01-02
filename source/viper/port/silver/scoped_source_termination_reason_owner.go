// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationErrors.scala66–108 eager reason values.
package silver
type sourceTerminationReasonOwner struct{self TerminationErrorReason;offending ErrorNode;id,message string;kind uint8}
func sourceTerminationReasonOwnerOf(x TerminationErrorReason)(*sourceTerminationReasonOwner,bool){
 var o *sourceTerminationReasonOwner;var n ErrorNode;var kind uint8;var id,message string
 switch r:=x.(type){
 case *TerminationConditionFalse:if r==nil||r.Self()!=r{return nil,false};o=r.sourceReason;n=r.offendingNode;kind=1;id="termination.condition.false";message="Required termination condition might not hold."
 case *TupleConditionFalse:if r==nil||r.Self()!=r{return nil,false};o=r.sourceReason;n=r.offendingNode;kind=2;id="tuple.condition.false";message="Required tuple condition might not hold."
 case *TupleSimpleFalse:if r==nil||r.Self()!=r{return nil,false};o=r.sourceReason;n=r.offendingNode;kind=3;id="tuple.false";message="Termination measure might not decrease or might not be bounded."
 case *TupleDecreasesFalse:if r==nil||r.Self()!=r{return nil,false};o=r.sourceReason;n=r.offendingNode;kind=4;id="tuple.false";message="Termination measure might not decrease."
 case *TupleBoundedFalse:if r==nil||r.Self()!=r{return nil,false};o=r.sourceReason;n=r.offendingNode;kind=5;id="tuple.false";message="Termination measure might not bounded."
 default:return nil,false
 }
 if o==nil||o.self!=x||o.offending!=n||o.kind!=kind||o.id!=id||o.message!=message||!sourcePureFunctionNodeOwned(n){return nil,false}
 return o,true
}
func sourceNewTerminationReason(kind uint8,offending ErrorNode)(TerminationErrorReason,bool){
 if !sourcePureFunctionNodeOwned(offending){return nil,false}
 switch kind{
 case 1:x:=NewTerminationConditionFalse(offending);x.sourceReason=&sourceTerminationReasonOwner{x,offending,"termination.condition.false","Required termination condition might not hold.",1};return x,true
 case 2:x:=NewTupleConditionFalse(offending);x.sourceReason=&sourceTerminationReasonOwner{x,offending,"tuple.condition.false","Required tuple condition might not hold.",2};return x,true
 case 3:x:=NewTupleSimpleFalse(offending);x.sourceReason=&sourceTerminationReasonOwner{x,offending,"tuple.false","Termination measure might not decrease or might not be bounded.",3};return x,true
 case 4:x:=NewTupleDecreasesFalse(offending);x.sourceReason=&sourceTerminationReasonOwner{x,offending,"tuple.false","Termination measure might not decrease.",4};return x,true
 case 5:x:=NewTupleBoundedFalse(offending);x.sourceReason=&sourceTerminationReasonOwner{x,offending,"tuple.false","Termination measure might not bounded.",5};return x,true
 }
 return nil,false
}
