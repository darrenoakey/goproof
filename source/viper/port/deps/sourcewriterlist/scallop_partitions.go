// Scala 2.13.18 immutable List.scala173–217,308–336.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
package sourcewriterlist
func Reverse[A any](v List[A])List[A]{
 if !v.known{panic(Unavailable{})}
 out:=Nil[A]()
 for c:=v.head;c!=nil;c=c.tail{a,ok:=c.head.(A);if !ok{panic(Unavailable{})};out=Cons(a,out)}
 return out
}
func Take[A any](v List[A],n int)List[A]{
 if !v.known{panic(Unavailable{})}
 if v.IsEmpty()||n<=0{return Nil[A]()}
 var b listBuilder[A]
 first,ok:=v.head.head.(A);if !ok{panic(Unavailable{})};b.add(first)
 rest:=v.head.tail;i:=1
 for {
  if rest==nil{return v}
  if i>=n{return b.finish()}
  i++;a,ok:=rest.head.(A);if !ok{panic(Unavailable{})};b.add(a);rest=rest.tail
 }
}
type ListPartition[A any]struct{prefix,suffix List[A]}
func(p *ListPartition[A])Prefix()List[A]{return p.prefix}
func(p *ListPartition[A])Suffix()List[A]{return p.suffix}
func SplitAt[A any](v List[A],n int)(*ListPartition[A],bool){
 if !v.known{return nil,false}
 var b listBuilder[A]
 c:=v.head;i:=0
 for c!=nil&&i<n{
  i++;a,ok:=c.head.(A);if !ok{return nil,false};b.add(a);c=c.tail
 }
 return &ListPartition[A]{b.finish(),List[A]{head:c,known:true}},true
}
func SpanQualified[A any](v List[A],predicate func(A)(bool,bool))(*ListPartition[A],bool){
 if !v.known||predicate==nil{return nil,false}
 var b listBuilder[A]
 c:=v.head
 for c!=nil{
  a,ok:=c.head.(A);if !ok{return nil,false}
  take,known:=predicate(a);if !known{return nil,false};if !take{break}
  b.add(a);c=c.tail
 }
 return &ListPartition[A]{b.finish(),List[A]{head:c,known:true}},true
}
