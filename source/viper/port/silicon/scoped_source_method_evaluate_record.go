// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original EvaluateRecord inherited id/defaults and actual expression,
// State and retained path-condition set. Selected Boolean AST literal.
package silicon
import "gobra-direct/viper/silver"
type sourceMethodEvaluateRecordOwner struct{self *EvaluateRecord;exp silver.Exp;state *State;assumptions *sourceBuiltinOrderedSet[Term]}
func sourceMethodBooleanExpressionKnown(e silver.Exp)bool{
 if !silver.ScopedSourceSiliconTranslationLeafKnown(e){return false}
 switch e.(type){case *silver.TrueLit,*silver.FalseLit:return true};return false
}
func sourceMethodBooleanContractKnown(e silver.Exp)bool{
 if sourceMethodBooleanExpressionKnown(e)||silver.ScopedSourceSiliconBooleanLocalKnown(e){return true}
 x,k:=e.(*silver.EqCmp);return k&&silver.ScopedSourceSiliconLocalEqCmpKnown(x)
}
func sourceEvaluatorSimpleExpressionKnown(e silver.Exp)bool{
 if sourceMethodBooleanExpressionKnown(e){return true}
 x,k:=e.(*silver.LocalVar);return k&&silver.SourceLocalVarAdmitted(x)&&silver.ScopedSourceSiliconTranslationLeafKnown(e)
}
func sourceEvaluatorExpressionKnown(e silver.Exp)bool{
 if sourceEvaluatorSimpleExpressionKnown(e){return true}
 x,k:=e.(*silver.EqCmp);return k&&silver.ScopedSourceSiliconLocalEqCmpKnown(x)
}
func sourceMethodEvaluateRecordKnown(x *EvaluateRecord)bool{
 if x==nil||x.Self()!=x||x.sourceEvaluate==nil{return false};o:=x.sourceEvaluate
 return o.self==x&&sourceEvaluateRecordExpressionKnown(o.exp,o.state)&&o.assumptions.known()&&x.value==o.exp&&x.state==o.state&&x.pcs==nil
}
func(x *EvaluateRecord)requireOrdinaryEvaluateRecord(){if x.sourceEvaluate!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected EvaluateRecord raw data held"})}}
func sourceMethodNewEvaluateRecord(e silver.Exp,s *State,p *LayeredPathConditionStack)(*EvaluateRecord,bool){
 if !sourceEvaluateRecordExpressionKnown(e,s)||!sourcePathStackKnown(p){return nil,false}
 x:=&EvaluateRecord{};x.InitSymbolicRecordBase(x)
 x.value=e;x.state=s;a:=p.sourceStack.allAssumptions;if !a.known(){return nil,false}
 x.sourceEvaluate=&sourceMethodEvaluateRecordOwner{self:x,exp:e,state:s,assumptions:a}
 return x,sourceMethodEvaluateRecordKnown(x)
}

func sourceEvaluateRecordExpressionKnown(e silver.Exp,s *State)bool{
 if sourceSpecificationStateKnown(s){cmp,k:=e.(*silver.EqCmp);return sourceEvaluatorExpressionKnown(e)||sourceFunctionEvalLeafKnown(e)||(k&&silver.ScopedSourceSiliconFunctionEqCmpKnown(cmp))}
 return sourceMethodExecutionStateKnown(s)&&sourceEvaluatorExpressionKnown(e)
}
