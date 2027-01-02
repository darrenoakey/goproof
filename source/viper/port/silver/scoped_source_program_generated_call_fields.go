// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Program.scala55–145 actual marked call/def primary fields.
package silver
import "gobra-direct/viper/deps/sourceoption"
func sourceProgramFunctionAppArgs(x *FuncApp)(SourceDomainSeq[Exp],bool){
 if ScopedSourceFuncAppVectorMarked(x){a,k:=ScopedSourceFuncAppArgs(x);return SourceDomainSeqVector(a.lower),k&&a.lowerMarked}
 a,k:=ScopedSourceFuncAppListArgs(x);return SourceDomainSeqList(a),k
}
func sourceProgramPredicateAppArgs(x *PredicateAccess)(SourceDomainSeq[Exp],bool){
 if ScopedSourcePredicateAccessVectorMarked(x){a,k:=ScopedSourcePredicateAccessArgs(x);return SourceDomainSeqVector(a.lower),k&&a.lowerMarked}
 a,k:=sourcePredicateAccessListArgs(x);return SourceDomainSeqList(a),k
}
func sourceProgramFunctionFormalArgs(x *Function)(SourceDomainSeq[*LocalVarDecl],bool){
 if x!=nil&&x.sourcePIMixedFunction!=nil{o,k:=sourcePIMixedFunctionFields(x);if !k{return SourceDomainSeq[*LocalVarDecl]{},false};return SourceDomainSeqVector(o.args),true}
 if ScopedSourceGlobalFunctionMarked(x){o,k:=scopedSourceGlobalFunctionFields(x);if !k{return SourceDomainSeq[*LocalVarDecl]{},false};return SourceDomainSeqList(o.args),true}
 if ScopedSourcePureFunctionMarked(x){f,k:=ScopedSourcePureFunctionFieldsOf(x);return SourceDomainSeqVector(f.Args),k}
 f,k:=ScopedSourceLibraryFunctionFieldsOf(x);return SourceDomainSeqList(f.Args),k
}
func sourceProgramPredicateCallFields(x *Predicate)(SourceDomainSeq[*LocalVarDecl],sourceoption.Option[Exp],bool){
 if ScopedSourcePredicateMarked(x){f,k:=ScopedSourcePredicateFieldsOf(x);return SourceDomainSeqVector(f.Args),f.Body,k}
 f,k:=sourceParsedPredicateFields(x);if !k||f.partial{return SourceDomainSeq[*LocalVarDecl]{},sourceoption.Option[Exp]{},false}
 return SourceDomainSeqList(f.args),f.body,true
}
type sourceProgramMethodFields struct{
 args,returns SourceDomainSeq[*LocalVarDecl]
 body sourceoption.Option[*Seqn]
}
func sourceProgramMethodCallFields(x *Method)(sourceProgramMethodFields,bool){
 if x!=nil&&x.sourceTerminationMethod!=nil{o,k:=sourceTerminationMethodFields(x);if !k{return sourceProgramMethodFields{},false};f:=o.fields;return sourceProgramMethodFields{f.args,f.returns,f.body},true}
 if ScopedSourceDefaultMethodMarked(x){f,k:=ScopedSourceDefaultMethodFieldsOf(x);return sourceProgramMethodFields{SourceDomainSeqVector(f.Args),SourceDomainSeqVector(f.Returns),f.Body},k}
 if ScopedSourceLibraryMethodMarked(x){f,k:=ScopedSourceLibraryMethodFieldsOf(x);return sourceProgramMethodFields{SourceDomainSeqList(f.Args),SourceDomainSeqList(f.Returns),f.Body},k}
 f,k:=sourceParsedMethodFields(x);if !k||f.partial{return sourceProgramMethodFields{},false}
 return sourceProgramMethodFields{SourceDomainSeqList(f.fields.Args),SourceDomainSeqList(f.fields.Returns),f.fields.Body},true
}
func sourceProgramMethodActualFields(x *MethodCall)(SourceDomainSeq[Exp],SourceDomainSeq[*LocalVar],bool){
 if ScopedSourceMethodCallVectorsMarked(x){a,t,k:=ScopedSourceMethodCallVectors(x);return SourceDomainSeqVector(a),SourceDomainSeqVector(t),k}
 f,k:=sourceMethodCallListFields(x);if !k{return SourceDomainSeq[Exp]{},SourceDomainSeq[*LocalVar]{},false}
 return SourceDomainSeqList(f.args),SourceDomainSeqList(f.targets),true
}
