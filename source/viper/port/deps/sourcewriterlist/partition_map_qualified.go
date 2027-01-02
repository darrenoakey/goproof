// Scala 2.13.18 StrictOptimizedIterableOps.scala235–247.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
package sourcewriterlist
// Actual selected Either products, independently constructed by the
// original callback. No Option/copy projection of Either.
type SourcePartitionEither[L,R any] struct{left L;right R;isLeft bool}
func PartitionLeft[L,R any](v L)*SourcePartitionEither[L,R]{return &SourcePartitionEither[L,R]{left:v,isLeft:true}}
func PartitionRight[L,R any](v R)*SourcePartitionEither[L,R]{return &SourcePartitionEither[L,R]{right:v}}
type SourcePartitionMapPair[L,R any]struct{left List[L];right List[R]}
func(p *SourcePartitionMapPair[L,R])Left()List[L]{return p.left}
func(p *SourcePartitionMapPair[L,R])Right()List[R]{return p.right}
func PartitionMapQualified[A,L,R any](v List[A],f func(A)(*SourcePartitionEither[L,R],bool))(*SourcePartitionMapPair[L,R],bool){
 if !v.known||f==nil{return nil,false}
 var left listBuilder[L];var right listBuilder[R]
 for c:=v.head;c!=nil;c=c.tail{
   a,ok:=c.head.(A);if !ok{return nil,false}
   either,k:=f(a);if !k||either==nil{return nil,false}
   if either.isLeft{left.add(either.left)}else{right.add(either.right)}
 }
 // Original pair always fresh, including two canonical Nils.
 l,r:=left.finish(),right.finish()
 return &SourcePartitionMapPair[L,R]{l,r},true
}
