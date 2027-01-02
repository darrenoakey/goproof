// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silver
func ScopedSourceSiliconFunctionFormals(x *Function)(SourceDomainSeq[*LocalVarDecl],bool){
 var no SourceDomainSeq[*LocalVarDecl]
 if x==nil{return no,false}
 if x.sourcePIMixedFunction!=nil{o,k:=sourcePIMixedFunctionFields(x);if !k{return no,false};return SourceDomainSeqVector(o.args),true}
 if ScopedSourceGlobalFunctionMarked(x){o,k:=scopedSourceGlobalFunctionFields(x);if !k{return no,false};return SourceDomainSeqList(o.args),true}
 if ScopedSourcePureFunctionMarked(x){o,k:=ScopedSourcePureFunctionFieldsOf(x);if !k{return no,false};return SourceDomainSeqVector(o.Args),true}
 o,k:=ScopedSourceLibraryFunctionFieldsOf(x);if !k{return no,false};return SourceDomainSeqList(o.Args),true
}
func ScopedSourceSiliconMapSeq[A,B any](v SourceDomainSeq[A],f func(A)(B,bool))(SourceDomainSeq[B],bool){return sourceLibrarySeqMap(v,f)}
