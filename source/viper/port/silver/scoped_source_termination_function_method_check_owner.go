// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original FunctionCheck21–43 and MethodCheck20–43,251 initial
// source trait owners and selected original no-tuple / no-body paths.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scalachamp")
type sourceFunctionCheckOwner struct{self FunctionCheck;base *FunctionCheckBase;resultName,conditionName string;resultKnown,conditionKnown bool; graph *sourceFunctionCallGraphOwner; recursive sourcewriterlist.List[scalachamp.Set[*Function]]; recursiveKnown bool; graphFactory *sourceFunctionGraphFactory}
type sourceMethodCheckOwner struct{self MethodCheck;base *MethodCheckBase; graph *sourceMethodCallGraphOwner; recursive sourcewriterlist.List[scalachamp.Set[*Method]]; recursiveKnown bool; graphFactory *sourceMethodGraphFactory}
func sourceInitFunctionCheck(b *FunctionCheckBase,self FunctionCheck)bool{
 if b==nil||self==nil||b.functionCheckSelf!=nil||b.sourceFunctionCheck!=nil{return false}
 t,k:=self.(*Trafo);if !k||&t.FunctionCheckBase!=b{return false}
 if _,k:=sourceProgramManagerFields(&t.ProgramManagerBase);!k{return false}
 // Original trait fields are lazy, no eager name/call graph demand.
 b.functionCheckSelf=self;b.sourceFunctionCheck=&sourceFunctionCheckOwner{self:self,base:b};return true
}
func sourceFunctionCheckFields(b *FunctionCheckBase)(*sourceFunctionCheckOwner,bool){
 if b==nil||b.sourceFunctionCheck==nil{return nil,false}
 o:=b.sourceFunctionCheck;t,k:=o.self.(*Trafo)
 if !k||&t.FunctionCheckBase!=b||o.base!=b||o.self!=b.functionCheckSelf{return nil,false}
 _,k=sourceProgramManagerFields(&t.ProgramManagerBase);return o,k
}
func sourceFunctionCheckVariableName(b *FunctionCheckBase,condition bool)(string,bool){
 o,k:=sourceFunctionCheckFields(b);if !k{return "",false}
 t:=o.self.(*Trafo)
 if condition{
   return b.condInExVariableName_.GetQualified(func()(string,bool){
      v,k:=sourceProgramManagerUniqueName(&t.ProgramManagerBase,"$condInEx");if k{o.conditionName=v;o.conditionKnown=true};return v,k
   },func(s string)bool{return o.conditionKnown&&s==o.conditionName})
 }
 return b.resultVariableName_.GetQualified(func()(string,bool){
   v,k:=sourceProgramManagerUniqueName(&t.ProgramManagerBase,"$result");if k{o.resultName=v;o.resultKnown=true};return v,k
 },func(s string)bool{return o.resultKnown&&s==o.resultName})
}
func sourceFunctionSpecByName(b *FunctionCheckBase,name string)(*DecreasesSpecification,bool){
 o,k:=sourceFunctionCheckFields(b);if !k{return nil,false}
 p:=o.self.Program();p.FunctionsByName()
 f:=sourceProgramNameGet(&p.sourceProgram.functionsNames,name)
 if f.IsDefined(){return sourceDecreasesSpecificationFromNode(f.Get())}
 return sourceEmptyDecreasesSpecification()
}
func sourceFunctionProofMethods(b *FunctionCheckBase,f *Function,respect bool)(sourcewriterlist.List[*Method],bool){
 var no sourcewriterlist.List[*Method]
 o,k:=sourceFunctionCheckFields(b);if !k{return no,false}
 t,k:=o.self.(*Trafo);if !k{return no,false}
 tr,k:=sourceTrafoFields(t);if !k{return no,false}
 // Actual source proof path preserves the single original decreases
 // spec demand. Concrete supplier/identity and plugin callbacks only
 // when actual positive proof branches reach their own functions.
 return sourceFunctionProofMethodsPositive(b,f,respect,tr.proof)
}
func sourceInitMethodCheck(b *MethodCheckBase,self MethodCheck)bool{
 if b==nil||self==nil||b.methodCheckSelf!=nil||b.sourceMethodCheck!=nil{return false}
 t,k:=self.(*Trafo);if !k||&t.MethodCheckBase!=b{return false}
 if _,k:=sourceProgramManagerFields(&t.ProgramManagerBase);!k{return false}
 b.methodCheckSelf=self;b.whileCounter=1
 b.sourceMethodCheck=&sourceMethodCheckOwner{self:self,base:b};return true
}
func sourceMethodCheckFields(b *MethodCheckBase)(*sourceMethodCheckOwner,bool){
 if b==nil||b.sourceMethodCheck==nil{return nil,false}
 o:=b.sourceMethodCheck;t,k:=o.self.(*Trafo)
 if !k||&t.MethodCheckBase!=b||o.base!=b||o.self!=b.methodCheckSelf{return nil,false}
 _,k=sourceProgramManagerFields(&t.ProgramManagerBase);return o,k
}
func sourceMethodSpecByName(b *MethodCheckBase,name string)(*DecreasesSpecification,bool){
 o,k:=sourceMethodCheckFields(b);if !k{return nil,false}
 p:=o.self.Program();p.MethodsByName()
 m:=sourceProgramNameGet(&p.sourceProgram.methodsNames,name)
 if m.IsDefined(){return sourceDecreasesSpecificationFromNode(m.Get())}
 return sourceEmptyDecreasesSpecification()
}
func sourceMethodTransformMethod(b *MethodCheckBase,m *Method)(*Method,bool){
 if _,k:=sourceMethodCheckFields(b);!k{return nil,false}
 fields,k:=sourceProgramMethodCallFields(m);if !k{return nil,false}
 // Original Method body None returns exact original object, before
 // graph witness or strategy demand. Some captures actual body.
 if fields.body.IsEmpty(){return m,true}
 return sourceMethodTransformPositive(b,m,fields.body.Get())
}
