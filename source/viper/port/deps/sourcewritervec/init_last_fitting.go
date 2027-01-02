// Scala 2.13.18 Vector1.init, Vector.last. EPFL/Lightbend Apache 2.0.
package sourcewritervec
func InitPositiveFitting[A any](v SourceWriterEffectVector[A])(SourceWriterEffectVector[A],bool){
    if !v.Known()||v.Len()==0||v.Len()>32{return SourceWriterEffectVector[A]{},false}
    // Vector1 of one returns Vector0; otherwise actual copyInit.
    if v.Len()==1{return FromMappedResult[A](v.canonical,nil),true}
    out:=make([]A,v.Len()-1)
    for i:=range out{out[i]=v.At(i)}
    return FromMappedResult(v.canonical,out),true
}
func LastPositiveFitting[A any](v SourceWriterEffectVector[A])(A,bool){
    var zero A;if !v.Known()||v.Len()==0||v.Len()>32{return zero,false};return v.At(v.Len()-1),true
}
