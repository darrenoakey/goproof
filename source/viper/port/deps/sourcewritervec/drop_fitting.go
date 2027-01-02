// Scala 2.13.18 Vector.drop/slice selected fitting Vector0/1.
package sourcewritervec
func DropFitting[A any](v SourceWriterEffectVector[A],n int32)(SourceWriterEffectVector[A],bool){
 if !v.Known()||v.Len()>32{return SourceWriterEffectVector[A]{},false}
 lo:=int(n);if lo<0{lo=0};hi:=v.Len()
 if hi<=lo{return SourceWriterEffectVector[A]{canonical:v.canonical},true}
 if hi-lo==v.Len(){return v,true}
 return FromMappedResult(v.canonical,v.Values()[lo:hi]),true
}
