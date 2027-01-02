// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original PredicateInstancePlugin.scala55–88 actual selected List
// formalArgs and nullary PredicateInstance Domain source builder.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourcePIFunctionState struct{
 plugin *PredicateInstancePlugin
 input *Program
 domain sourceoption.Option[*Domain]
 created *sourcePredicateInstanceFunctionMap
}
func sourceNewPIFunctionState(x *PredicateInstancePlugin,input *Program)(*sourcePIFunctionState,bool){
 if _,k:=sourceDefaultPluginFields(x);!k{return nil,false}
 if _,k:=ScopedSourceProgramFieldsOf(input);!k{return nil,false}
 // Original independent domain lookup before ListMap.empty.
 input.DomainsByName()
 domain:=sourceProgramNameGet(&input.sourceProgram.domainsNames,"PredicateInstance")
 return &sourcePIFunctionState{x,input,domain,sourceEmptyPIFunctionMap},true
}
func sourcePITypeFromDomain(d *Domain,partial ScopedSourceDomainTypeMap0)(*DomainType,bool){
 // Actual companion d.name then retained original List type parameters.
 return NewScopedSourceEmptyDomainTypeOf(d,partial)
}
func sourcePIApplyFunction(f *Function,args sourcewriterlist.List[Exp],pos Position,info Info,errT ErrorTrafo)(*FuncApp,bool){
 if f!=nil&&f.sourcePIMixedFunction!=nil{
   if _,k:=sourcePIMixedFunctionFields(f);!k{return nil,false}
   // Original FuncApp companion independent name and typ, source
   // PredicateInstance args remain List regardless of formal family.
   return ScopedSourceNewFuncAppList(f.Name(),args,pos,info,f.Typ(),errT)
 }
 return ScopedSourceFuncAppListApply(f,args,pos,info,errT)
}
func sourcePIFunctionGet(s *sourcePIFunctionState,pi *PredicateInstance)(*FuncApp,bool){
 if s==nil||s.plugin==nil||s.input==nil||!s.domain.Known()||s.domain.IsEmpty(){return nil,false}
 o,k:=sourcePredicateInstanceFields(pi);if !k{return nil,false}
 owner,k:=sourceDefaultPluginFields(s.plugin);if !k{return nil,false}
 found,k:=sourcePIFunctionMapGet(s.created,pi.P());if !k{return nil,false}
 if found.IsDefined(){return sourcePIApplyFunction(found.Get(),o.args,pi.Pos(),pi.Info(),owner.predicateErrT)}
 name:="PI_"+pi.P()
 pred:=s.input.FindPredicate(pi.P())
 formals,_,k:=sourceProgramPredicateCallFields(pred);if !k{return nil,false}
 args,k:=sourceLibrarySeqMap(formals,func(d *LocalVarDecl)(Exp,bool){
   if !sourcePureFunctionNodeOwned(d){return nil,false};v:=d.LocalVar();return v,sourcePureFunctionNodeOwned(v)
 });if !k{return nil,false}
 var loc *PredicateAccess
 if args.list.Known(){loc,k=sourceNewPredicateAccessList(args.list,pred.Name(),pi.Pos(),pi.Info(),pi.ErrT())}else{
   actual,known:=ScopedSourceFuncAppFromWriterVector(args.vector);if !known{return nil,false}
   loc,k=ScopedSourceNewPredicateAccessVector(actual,pred.Name(),pi.Pos(),pi.Info(),pi.ErrT())
 };if !k{return nil,false}
 perm:=sourceoption.Some[Exp](NewWildcardPerm(NoPosition,NoInfo,NoTrafos))
 access,k:=ScopedSourceNewPredicateAccessPredicateOption(loc,perm,pi.Pos(),pi.Info(),pi.ErrT());if !k{return nil,false}
 // New Function primary fields evaluated independently in original
 // order, including repeated pred.formalArgs and domain Option get.
 formalAgain,_,k:=sourceProgramPredicateCallFields(pred);if !k{return nil,false}
 d:=s.domain.Get()
 typ,k:=sourcePITypeFromDomain(d,ScopedSourceDomainEmptyTypeMap());if !k{return nil,false}
 pres:=sourcewriterlist.Literal[Exp](access)
 posts:=sourcewriterlist.Nil[Exp]()
 body:=sourceoption.None[Exp]()
 var f *Function
 if formalAgain.list.Known(){
   f,k=NewScopedSourceLibraryFunction(name,typ,ScopedSourceLibraryFunctionFields{Args:formalAgain.list,Pres:pres,Posts:posts,Body:body},s.domain.Get().Pos(),s.domain.Get().Info(),NoTrafos)
 }else{f,k=sourceNewPIMixedFunction(name,typ,formalAgain.vector,pres,posts,body,s.domain.Get().Pos(),s.domain.Get().Info(),NoTrafos)}
 if !k{return nil,false}
 updated,k:=sourcePIFunctionMapUpdatedMissing(s.created,pi.P(),f);if !k{return nil,false}
 s.created=updated
 return sourcePIApplyFunction(f,o.args,pi.Pos(),pi.Info(),owner.predicateErrT)
}
func sourcePIFunctionRule(s *sourcePIFunctionState,pi *PredicateInstance)(Node,bool){
 if _,k:=sourcePredicateInstanceFields(pi);!k||s==nil||!s.domain.Known(){return nil,false}
 if s.domain.IsEmpty(){
   err,k:=sourceNewConsistencyError("PredicateInstance domain is needed but not declared.",pi.Pos())
   if !k||!sourcePluginReportError(s.plugin,err,sourceConsistencyErrorEqual,sourceConsistencyPositionEqual){return nil,false}
   return pi,true
 }
 return sourcePIFunctionGet(s,pi)
}
