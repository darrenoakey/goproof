// Scala 2.13.18 Vector.scala394–398,2038–2042.
// Original selected Vector1.updated: fresh copyUpdate clone then store,
// fresh outer Vector1. Actual physical JVM array backing held.
package sourcewritervec
func UpdatedOneFitting[A any](v SourceWriterEffectVector[A],index int,value A)(SourceWriterEffectVector[A],bool){
 if !v.Known()||v.Len()>32||index<0||index>=v.Len(){return SourceWriterEffectVector[A]{},false}
 values:=v.Values();values[index]=value
 return FromMappedResult(v.canonical,values),true
}
