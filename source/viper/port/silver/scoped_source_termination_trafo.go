// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original Trafo.scala20–42. Scala2.13.18 classes/objects spec
// mixin evaluation reverse linearization, actual trait inheritance:
// ProgramManager, DecreasesCheck, ExpTransformer, NestedPredicates,
// FunctionCheck, MethodCheck, then concrete transformedProgram None.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceTerminationTrafoReporter func(AbstractError)bool
type sourceTerminationTrafoOwner struct{
 self *Trafo;program *Program;report sourceTerminationTrafoReporter
 respect bool;transformed sourceoption.Option[*Program]
 proof *sourceFunctionProofWitness
 methodGraph *sourceMethodGraphFactory
}
func sourceNewTerminationTrafo(program *Program,report sourceTerminationTrafoReporter,respect bool)(*Trafo,bool){
 if _,k:=ScopedSourceProgramFieldsOf(program);!k||report==nil{return nil,false}
 // Original primary constructor list available for trait code.
 x:=&Trafo{program:program,respectFuncPermAmounts:respect,reportError:func(e AbstractError){if !report(e){panic(SourceAnnotationInfoUnavailable{Stage:"source Termination Trafo report callback"})}}}
 if !sourceInitProgramManager(&x.ProgramManagerBase,x){return nil,false}
 if !sourceInitDecreasesCheck(&x.DecreasesCheckBase,x){return nil,false}
 // Original FunctionCheck mixin order (not native projection order):
 // ExpTransformer occurs before NestedPredicates in source linearization.
 if !sourceInitExpTransformer(&x.ExpTransformerBase,x){return nil,false}
 if !sourceInitNestedPredicates(&x.NestedPredicatesBase,x){return nil,false}
 if !sourceInitFunctionCheck(&x.FunctionCheckBase,x){return nil,false}
 if !sourceInitMethodCheck(&x.MethodCheckBase,x){return nil,false}
 transformed:=sourceoption.None[*Program]()
 x.transformedProgram_=sourceFrontendNativeOption(transformed)
 x.sourceTrafo=&sourceTerminationTrafoOwner{self:x,program:program,report:report,respect:respect,transformed:transformed}
 return x,true
}
func sourceTrafoFields(x *Trafo)(*sourceTerminationTrafoOwner,bool){
 if x==nil||x.sourceTrafo==nil{return nil,false}
 o:=x.sourceTrafo
 if o.self!=x||o.program!=x.program||o.report==nil||x.reportError==nil||o.respect!=x.respectFuncPermAmounts||!sourceFrontendOptionMatches(o.transformed,x.transformedProgram_){return nil,false}
 if _,k:=sourceProgramManagerFields(&x.ProgramManagerBase);!k{return nil,false}
 if _,k:=sourceDecreasesCheckFields(&x.DecreasesCheckBase);!k{return nil,false}
 if _,k:=sourceExpTransformerFields(&x.ExpTransformerBase);!k{return nil,false}
 if _,k:=sourceNestedPredicatesFields(&x.NestedPredicatesBase);!k{return nil,false}
 if _,k:=sourceFunctionCheckFields(&x.FunctionCheckBase);!k{return nil,false}
 if _,k:=sourceMethodCheckFields(&x.MethodCheckBase);!k{return nil,false}
 return o,true
}
func sourceTrafoGetTransformedProgram(x *Trafo)(*Program,bool){
 o,k:=sourceTrafoFields(x);if !k{return nil,false}
 // Original transformedProgram.getOrElse by-name whole body.
 if o.transformed.IsDefined(){v:=o.transformed.Get();_,k:=ScopedSourceProgramFieldsOf(v);return v,k}
 fields,k:=ScopedSourceProgramFieldsOf(o.program);if !k{return nil,false}
 proofMethods,k:=sourcewriterlist.FlatMapSeq(fields.Functions,func(f *Function)(sourcewriterlist.List[*Method],sourcewritervec.SourceWriterEffectVector[*Method],bool){
    methods,k:=sourceFunctionProofMethods(&x.FunctionCheckBase,f,x.RespectFuncPermAmounts());return methods,sourcewritervec.SourceWriterEffectVector[*Method]{},k
 });if !k{return nil,false}
 fields,k=ScopedSourceProgramFieldsOf(o.program);if !k{return nil,false}
 newMethods,k:=sourcewriterlist.MapQualified(fields.Methods,func(m *Method)(*Method,bool){return sourceMethodTransformMethod(&x.MethodCheckBase,m)});if !k{return nil,false}
 // Original named methods expression newMethods ++ proofMethods
 // completed before default primary field getters and metadata copy.
 methods:=sourcewriterlist.Concat(newMethods,proofMethods)
 fields,k=ScopedSourceProgramFieldsOf(o.program);if !k{return nil,false}
 fields.Methods=methods
 result,k:=NewScopedSourceProgram(fields,o.program.Pos(),o.program.Info(),o.program.ErrT());if !k{return nil,false}
 o.transformed=sourceoption.Some(result);x.transformedProgram_=sourceFrontendNativeOption(o.transformed)
 return result,true
}
