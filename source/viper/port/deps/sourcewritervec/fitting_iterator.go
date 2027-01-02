// Scala 2.13.18 Vector.scala130–132,2239–2269 selected Vector1.
// Apache License 2.0. Original physical array/radix backing held.
package sourcewritervec
type SourceFittingVectorIterator[A any] struct{
 v SourceWriterEffectVector[A]
 totalLength,sliceCount int
 a1 *sourceWriterEffectCell
 a1len,i1,oldPos,len1 int
 sliceIdx,sliceDim,sliceStart,sliceEnd int
}
func NewSourceFittingVectorIterator[A any](v SourceWriterEffectVector[A])(*SourceFittingVectorIterator[A],bool){
 if !v.Known()||v.Len()==0||v.Len()>32{return nil,false}
 length:=v.Len()
 // Vector1 has one slice. Original positive iterator retains prefix1.
 it:=&SourceFittingVectorIterator[A]{v:v,totalLength:length,sliceCount:1,a1:v.cell,a1len:length,len1:length,sliceDim:1,sliceEnd:length}
 return it,true
}
func(it *SourceFittingVectorIterator[A])HasNext()(bool,bool){
 if it==nil||!it.v.Known()||it.a1!=it.v.cell||it.a1len!=it.totalLength||it.sliceCount!=1||it.len1!=it.totalLength||it.i1<0||it.i1>it.a1len{return false,false}
 return it.len1>it.i1,true
}
func(it *SourceFittingVectorIterator[A])Next()(A,bool){
 var zero A;if it==nil||!it.v.Known()||it.a1!=it.v.cell||it.i1<0||it.i1>=it.a1len{return zero,false}
 // Fitting Vector1 positive next never enters advance until exhausted
 // (original exception path held), exact prefix index then increment.
 value:=it.v.At(it.i1);it.i1++;return value,true
}
