// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Selected original VerificationError failureContexts setter and
// actual Silicon concrete empty context identity. No lookalike type.
package silver
import("reflect";"gobra-direct/viper/deps/sourcewriterlist")
func sourceSiliconEmptyFailureContextKnown(x FailureContext)bool{
 if x==nil{return false};v:=reflect.TypeOf(x)
 if v.Kind()!=reflect.Pointer||v.Elem().PkgPath()!="gobra-direct/viper/silicon"||v.Elem().Name()!="SiliconFailureContext"{return false}
 owner,k:=x.(interface{ScopedSourceEmptyFailureContextKnown()bool});return k&&owner.ScopedSourceEmptyFailureContextKnown()
}
func sourceSiliconFailureContextsKnown(xs sourcewriterlist.List[FailureContext])bool{
 return xs.Known()&&!xs.IsEmpty()&&xs.Len()==1&&sourceSiliconEmptyFailureContextKnown(sourcewriterlist.Head(xs))
}
// Original actual mutable failureContexts assignment on source
// AssertFailed, same retained Seq/List; no native inferred context.
func ScopedSourceSiliconSetAssertFailureContexts(x *AssertFailed,contexts sourcewriterlist.List[FailureContext])bool{
 if !sourceAssertFailedKnown(x)||!sourceSiliconFailureContextsKnown(contexts){return false}
 x.failureContexts=contexts.Values();x.sourceAssertFailed.contexts=contexts
 return sourceAssertFailedKnown(x)
}
