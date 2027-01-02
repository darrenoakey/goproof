// Scala 2.13.18 StrictOptimizedIterableOps.scala32–37,136–153,
// immutable Vector.scala builder result. Copyright EPFL and Lightbend,
// Inc. dba Akka; Apache License 2.0.
package sourcewritervec
// Original strict Vector.partition (not List special-case), with
// fresh pair and independent canonical empty / fresh positive results.
type SourceVectorPartition[A any] struct{left,right SourceWriterEffectVector[A]}
func(p *SourceVectorPartition[A])Left()SourceWriterEffectVector[A]{return p.left}
func(p *SourceVectorPartition[A])Right()SourceWriterEffectVector[A]{return p.right}
func PartitionQualified[A any](v SourceWriterEffectVector[A],predicate func(A)(bool,bool))(*SourceVectorPartition[A],bool){
 if !v.Known()||predicate==nil{return nil,false}
 var left,right []A
 for i:=0;i<v.Len();i++{
  a:=v.At(i);yes,k:=predicate(a);if !k{return nil,false}
  if yes{left=append(left,a)}else{right=append(right,a)}
 }
 l:=FromMappedResult(v.canonical,left);r:=FromMappedResult(v.canonical,right)
 return &SourceVectorPartition[A]{l,r},true
}
// Original strictOptimizedCollect: actual applyOrElse once, add only
// if not marker. Physical Scala marker/closures and radix backing held.
func CollectQualified[A,B any](v SourceWriterEffectVector[A],applyOrElse func(A)(B,bool,bool))(SourceWriterEffectVector[B],bool){
 if !v.Known()||applyOrElse==nil{return SourceWriterEffectVector[B]{},false}
 var values []B
 for i:=0;i<v.Len();i++{b,matched,known:=applyOrElse(v.At(i));if !known{return SourceWriterEffectVector[B]{},false};if matched{values=append(values,b)}}
 return FromMappedResult(v.canonical,values),true
}
