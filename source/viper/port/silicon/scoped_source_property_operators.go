// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original PropertyExpressions selected operator case classes for delayed
// resource properties. Each actual companion is demanded before arguments,
// each original primary retains separate typed operands; no interpretation.
package silicon
import "gobra-direct/viper/silver"
type sourcePropertyOperatorWitness struct{
 self *sourcePropertyOperatorWitness
 cases *sourcePropertyPlaceholderWitness
 perm *sourcePropertyPermissionLiteralWitness
}
func(w *sourcePropertyOperatorWitness)known()bool{return w!=nil&&w.self==w&&w.cases.known()&&w.perm.known()&&w.perm.cases==w.cases}
type sourcePropertyOperatorOwner struct{self any;w *sourcePropertyOperatorWitness;kind string;operands [3]any;arity int}
func sourcePropertyOperatorNative(o *sourcePropertyOperatorOwner){if o!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Property operator native product held"})}}
func sourcePropertyNativeExpression(x any){
 switch a:=x.(type){
 case *ForEach:sourcePropertyForEachNative(a)
 case *True:if a!=nil{sourcePropertyPlaceholderNative(a.sourcePlaceholder)}
 case *This:if a!=nil{sourcePropertyPlaceholderNative(a.sourcePlaceholder)}
 case *ChunkVariable:if a!=nil{sourcePropertyPlaceholderNative(a.sourcePlaceholder)}
 case *PermissionLiteral:sourcePropertyPermissionLiteralNative(a)
 case *ArgumentAccess:if a!=nil{sourcePropertyAccessNative(a.sourceAccess)}
 case *PermissionAccess:if a!=nil{sourcePropertyAccessNative(a.sourceAccess)}
 case *ValueAccess:if a!=nil{sourcePropertyAccessNative(a.sourceAccess)}
 case *PropertyEquals[Argument]:if a!=nil{sourcePropertyOperatorNative(a.sourceOperator)}
 case *PropertyEquals[Value]:if a!=nil{sourcePropertyOperatorNative(a.sourceOperator)}
 case *GreaterThan:if a!=nil{sourcePropertyOperatorNative(a.sourceOperator)}
 case *PropertyPlus:if a!=nil{sourcePropertyOperatorNative(a.sourceOperator)}
 case *PropertyNot:if a!=nil{sourcePropertyOperatorNative(a.sourceOperator)}
 case *PropertyAnd:if a!=nil{sourcePropertyOperatorNative(a.sourceOperator)}
 case *Check[Boolean]:if a!=nil{sourcePropertyOperatorNative(a.sourceOperator)}
 }
}
func sourcePropertyOperatorPrimaryKnown(x any,o *sourcePropertyOperatorOwner,w *sourcePropertyOperatorWitness,kind string,operands ...any)bool{
 if !w.known()||o==nil||o.self!=x||o.w!=w||o.kind!=kind||o.arity!=len(operands){return false}
 for i,a:=range operands{if o.operands[i]!=a{return false}}
 return true
}
func sourcePropertyArgumentKnown(a PropertyExpression[Argument],w *sourcePropertyOperatorWitness)bool{if !w.known(){return false};x,k:=a.(*ArgumentAccess);return k&&sourcePropertyAccessKnown(x,w.cases)}
func sourcePropertyValueKnown(a PropertyExpression[Value],w *sourcePropertyOperatorWitness)bool{if !w.known(){return false};x,k:=a.(*ValueAccess);return k&&sourcePropertyAccessKnown(x,w.cases)}
func sourcePropertyPermissionKnown(a PropertyExpression[Permission],w *sourcePropertyOperatorWitness)bool{
 if !w.known(){return false}
 switch x:=a.(type){
 case *PermissionAccess:return sourcePropertyAccessKnown(x,w.cases)
 case *PermissionLiteral:return sourcePropertyPermissionLiteralKnown(x,w.perm)
 case *PropertyPlus:return x!=nil&&sourcePropertyOperatorPrimaryKnown(x,x.sourceOperator,w,"Plus",x.left,x.right)&&sourcePropertyPermissionKnown(x.left,w)&&sourcePropertyPermissionKnown(x.right,w)
 }
 return false
}
func sourcePropertyBooleanKnown(a PropertyExpression[Boolean],w *sourcePropertyOperatorWitness)bool{
 if !w.known(){return false}
 switch x:=a.(type){
 case *ForEach:return x!=nil&&x.sourceForEach!=nil&&x.sourceForEach.w.operators==w&&sourcePropertyForEachKnown(x,x.sourceForEach.w)
 case *True:return sourcePropertyPlaceholderKnown(x,w.cases)
 case *PropertyEquals[Argument]:return x!=nil&&sourcePropertyOperatorPrimaryKnown(x,x.sourceOperator,w,"Equals",x.left,x.right)&&sourcePropertyArgumentKnown(x.left,w)&&sourcePropertyArgumentKnown(x.right,w)
 case *PropertyEquals[Value]:return x!=nil&&sourcePropertyOperatorPrimaryKnown(x,x.sourceOperator,w,"Equals",x.left,x.right)&&sourcePropertyValueKnown(x.left,w)&&sourcePropertyValueKnown(x.right,w)
 case *GreaterThan:return x!=nil&&sourcePropertyOperatorPrimaryKnown(x,x.sourceOperator,w,"GreaterThan",x.left,x.right)&&sourcePropertyPermissionKnown(x.left,w)&&sourcePropertyPermissionKnown(x.right,w)
 case *PropertyNot:return x!=nil&&sourcePropertyOperatorPrimaryKnown(x,x.sourceOperator,w,"Not",x.argument)&&sourcePropertyBooleanKnown(x.argument,w)
 case *PropertyAnd:return x!=nil&&sourcePropertyOperatorPrimaryKnown(x,x.sourceOperator,w,"And",x.left,x.right)&&sourcePropertyBooleanKnown(x.left,w)&&sourcePropertyBooleanKnown(x.right,w)
 case *Check[Boolean]:return x!=nil&&sourcePropertyOperatorPrimaryKnown(x,x.sourceOperator,w,"Check",x.condition,x.thenDo,x.otherwise)&&sourcePropertyBooleanKnown(x.condition,w)&&sourcePropertyBooleanKnown(x.thenDo,w)&&sourcePropertyBooleanKnown(x.otherwise,w)
 }
 return false
}
func sourcePropertyEqualsArgument(w *sourcePropertyOperatorWitness,left func()(PropertyExpression[Argument],bool),right func()(PropertyExpression[Argument],bool))(*PropertyEquals[Argument],bool){
 if !w.known()||left==nil||right==nil||!w.cases.module("Equals"){return nil,false}
 leftValue,k:=left();if !k||!sourcePropertyArgumentKnown(leftValue,w){return nil,false}
 rightValue,k:=right();if !k||!sourcePropertyArgumentKnown(rightValue,w){return nil,false}
 if !w.cases.class("Equals"){return nil,false}
 x:=&PropertyEquals[Argument]{left:leftValue,right:rightValue};x.sourceOperator=&sourcePropertyOperatorOwner{self:x,w:w,kind:"Equals",operands:[3]any{leftValue,rightValue},arity:2}
 return x,sourcePropertyBooleanKnown(x,w)
}
func sourcePropertyEqualsValue(w *sourcePropertyOperatorWitness,left func()(PropertyExpression[Value],bool),right func()(PropertyExpression[Value],bool))(*PropertyEquals[Value],bool){
 if !w.known()||left==nil||right==nil||!w.cases.module("Equals"){return nil,false}
 leftValue,k:=left();if !k||!sourcePropertyValueKnown(leftValue,w){return nil,false}
 rightValue,k:=right();if !k||!sourcePropertyValueKnown(rightValue,w){return nil,false}
 if !w.cases.class("Equals"){return nil,false}
 x:=&PropertyEquals[Value]{left:leftValue,right:rightValue};x.sourceOperator=&sourcePropertyOperatorOwner{self:x,w:w,kind:"Equals",operands:[3]any{leftValue,rightValue},arity:2}
 return x,sourcePropertyBooleanKnown(x,w)
}
func sourcePropertyGreaterThan(w *sourcePropertyOperatorWitness,left func()(PropertyExpression[Permission],bool),right func()(PropertyExpression[Permission],bool))(*GreaterThan,bool){
 if !w.known()||left==nil||right==nil||!w.cases.module("GreaterThan"){return nil,false}
 leftValue,k:=left();if !k||!sourcePropertyPermissionKnown(leftValue,w){return nil,false}
 rightValue,k:=right();if !k||!sourcePropertyPermissionKnown(rightValue,w){return nil,false}
 if !w.cases.class("GreaterThan"){return nil,false}
 x:=&GreaterThan{left:leftValue,right:rightValue};x.sourceOperator=&sourcePropertyOperatorOwner{self:x,w:w,kind:"GreaterThan",operands:[3]any{leftValue,rightValue},arity:2}
 return x,sourcePropertyBooleanKnown(x,w)
}
func sourcePropertyPlus(w *sourcePropertyOperatorWitness,left func()(PropertyExpression[Permission],bool),right func()(PropertyExpression[Permission],bool))(*PropertyPlus,bool){
 if !w.known()||left==nil||right==nil||!w.cases.module("Plus"){return nil,false}
 leftValue,k:=left();if !k||!sourcePropertyPermissionKnown(leftValue,w){return nil,false}
 rightValue,k:=right();if !k||!sourcePropertyPermissionKnown(rightValue,w){return nil,false}
 if !w.cases.class("Plus"){return nil,false}
 x:=&PropertyPlus{left:leftValue,right:rightValue};x.sourceOperator=&sourcePropertyOperatorOwner{self:x,w:w,kind:"Plus",operands:[3]any{leftValue,rightValue},arity:2}
 return x,sourcePropertyPermissionKnown(x,w)
}
func sourcePropertyNot(w *sourcePropertyOperatorWitness,argument func()(PropertyExpression[Boolean],bool))(*PropertyNot,bool){
 if !w.known()||argument==nil||!w.cases.module("Not"){return nil,false}
 argumentValue,k:=argument();if !k||!sourcePropertyBooleanKnown(argumentValue,w){return nil,false}
 if !w.cases.class("Not"){return nil,false}
 x:=&PropertyNot{argument:argumentValue};x.sourceOperator=&sourcePropertyOperatorOwner{self:x,w:w,kind:"Not",operands:[3]any{argumentValue},arity:1}
 return x,sourcePropertyBooleanKnown(x,w)
}
func sourcePropertyAnd(w *sourcePropertyOperatorWitness,left func()(PropertyExpression[Boolean],bool),right func()(PropertyExpression[Boolean],bool))(*PropertyAnd,bool){
 if !w.known()||left==nil||right==nil||!w.cases.module("And"){return nil,false}
 leftValue,k:=left();if !k||!sourcePropertyBooleanKnown(leftValue,w){return nil,false}
 rightValue,k:=right();if !k||!sourcePropertyBooleanKnown(rightValue,w){return nil,false}
 if !w.cases.class("And"){return nil,false}
 x:=&PropertyAnd{left:leftValue,right:rightValue};x.sourceOperator=&sourcePropertyOperatorOwner{self:x,w:w,kind:"And",operands:[3]any{leftValue,rightValue},arity:2}
 return x,sourcePropertyBooleanKnown(x,w)
}
func sourcePropertyCheck(w *sourcePropertyOperatorWitness,condition func()(PropertyExpression[Boolean],bool),thenDo func()(PropertyExpression[Boolean],bool),otherwise func()(PropertyExpression[Boolean],bool))(*Check[Boolean],bool){
 if !w.known()||condition==nil||thenDo==nil||otherwise==nil||!w.cases.module("Check"){return nil,false}
 conditionValue,k:=condition();if !k||!sourcePropertyBooleanKnown(conditionValue,w){return nil,false}
 thenDoValue,k:=thenDo();if !k||!sourcePropertyBooleanKnown(thenDoValue,w){return nil,false}
 otherwiseValue,k:=otherwise();if !k||!sourcePropertyBooleanKnown(otherwiseValue,w){return nil,false}
 if !w.cases.class("Check"){return nil,false}
 x:=&Check[Boolean]{condition:conditionValue,thenDo:thenDoValue,otherwise:otherwiseValue};x.sourceOperator=&sourcePropertyOperatorOwner{self:x,w:w,kind:"Check",operands:[3]any{conditionValue,thenDoValue,otherwiseValue},arity:3}
 return x,sourcePropertyBooleanKnown(x,w)
}
