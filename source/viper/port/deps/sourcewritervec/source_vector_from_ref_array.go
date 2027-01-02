// Scala2.13.18 Vector.scala38–60 selected Vector.from ref ArraySeq.
// EPFL and Lightbend Apache License 2.0. Actual physical arrays held
// by mandatory witnesses; logical retained element only.
package sourcewritervec
import "gobra-direct/viper/deps/sourcearrayseq"
func SourceVectorFromRefArrayOne[A any](as sourcearrayseq.ArraySeq[A],elemTagAnyRef func(sourcearrayseq.ArraySeq[A])(bool,bool),unsafeArray func(sourcearrayseq.ArraySeq[A])bool,newArr1 func(int)bool,copyToArray func(sourcearrayseq.ArraySeq[A],int)bool,vector1Class func()bool)(SourceWriterEffectVector[A],bool){
 var no SourceWriterEffectVector[A]
 if !as.Known()||as.Len()!=1||elemTagAnyRef==nil||unsafeArray==nil||newArr1==nil||copyToArray==nil||vector1Class==nil{return no,false}
 // Original knownSize1 then ArraySeq.ofRef elemTag.runtimeClass
 // guard, actual unsafeArray or independent Arr1 + copyToArray.
 exact,k:=elemTagAnyRef(as);if !k{return no,false}
 if exact{if !unsafeArray(as){return no,false}}else{if !newArr1(1)||!copyToArray(as,1){return no,false}}
 if !vector1Class(){return no,false}
 // Logical view of same source element, not an original At demand,
 // and no physical array identity or alias assertion.
 return FromMappedResult(sourceCanonicalEmptyVector,as.Values()),true
}
