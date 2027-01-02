// Scala 2.13.18 Vector.scala Vector0 and fitting Vector1 prepended.
package sourcewritervec
func PrependOne[A any](v SourceWriterEffectVector[A],value A)(SourceWriterEffectVector[A],bool){
 if !v.Known()||v.Len()>=32{return SourceWriterEffectVector[A]{},false}
 // Original wrap1 for Vector0, or copyPrepend1 for fitting Vector1;
 // logical fresh Vector with same retained canonical empty authority.
 out:=make([]A,v.Len()+1);out[0]=value;copy(out[1:],v.Values())
 return FromMappedResult(v.canonical,out),true
}
