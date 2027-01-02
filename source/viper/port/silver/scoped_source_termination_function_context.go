// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original FunctionCheck.scala288–303 FContext actual eager fields,
// source SCC provider must retain actual original lazy result.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceFunctionSCCs func(*FunctionCheckBase)(sourcewriterlist.List[scalachamp.Set[*Function]],bool)
type sourceFunctionContextOwner struct{
 self *FContext;outer *FunctionCheckBase;function *Function
 condition sourceoption.Option[*LocalVarDecl];name string
 recursive scalachamp.Set[*Function]
}
func sourceNewFunctionContext(b *FunctionCheckBase,function *Function,sccs sourceFunctionSCCs)(*FContext,bool){
 if _,k:=sourceFunctionCheckFields(b);!k||!sourcePureFunctionNodeOwned(function)||sccs==nil{return nil,false}
 x:=&FContext{function:function}
 name,k:=sourceFunctionCheckVariableName(b,true);if !k{return nil,false}
 decl:=NewLocalVarDecl(name,Bool,NoPosition,NoInfo,NoTrafos)
 condition:=sourceoption.Some(decl)
 x.conditionInEx=sourceFrontendNativeOption(condition)
 x.functionName=function.Name()
 all,k:=sccs(b);if !k||!all.Known(){return nil,false}
 found,k:=sourcewriterlist.FindQualified(all,func(set scalachamp.Set[*Function])(bool,bool){
   if !set.Valid(){return false,false};return set.Contains(function)
 });if !k||found.IsEmpty(){return nil,false}
 recursive:=found.Get()
 x.sourceFunctionContext=&sourceFunctionContextOwner{x,b,function,condition,x.functionName,recursive}
 _,k=sourceFunctionContextFields(x);return x,k
}
func sourceFunctionContextFields(x *FContext)(*sourceFunctionContextOwner,bool){
 if x==nil||x.sourceFunctionContext==nil{return nil,false};o:=x.sourceFunctionContext
 if o.self!=x||o.function!=x.function||o.name!=x.functionName||!sourcePureFunctionNodeOwned(o.function)||!o.recursive.Valid()||!sourceFrontendOptionMatches(o.condition,x.conditionInEx)||o.condition.IsEmpty(){return nil,false}
 if _,k:=sourceFunctionCheckFields(o.outer);!k{return nil,false};return o,true
}
func(x *FContext)sourceConditionInEx()(sourceoption.Option[*LocalVarDecl],bool){
 o,k:=sourceFunctionContextFields(x);if !k{return sourceoption.Option[*LocalVarDecl]{},false};return o.condition,true
}
