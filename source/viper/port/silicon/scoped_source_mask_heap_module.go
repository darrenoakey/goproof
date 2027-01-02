// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original maskHeapSupporter module, selected non-mask lifecycle.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
type sourceMaskHeapWitness struct{
 self *sourceMaskHeapWitness
 access func()(first,known bool)
 mapModule,emptyVarargs func()bool
 emptyIterator func()(bool,bool)
 keys *scalachamp.Ops[silver.SourceDomainSeq[silver.Exp]]
}
func(w *sourceMaskHeapWitness)known()bool{return w!=nil&&w.self==w&&w.access!=nil&&w.mapModule!=nil&&w.emptyVarargs!=nil&&w.emptyIterator!=nil&&w.keys!=nil}
type sourceMaskHeapOwner struct{
 self *MaskHeapSupporterT;w *sourceMaskHeapWitness
 assumeGoodMask bool
 cache *scalachamp.SourceMutableLookupMap[silver.SourceDomainSeq[silver.Exp],sourcewriterlist.List[any]]
}
func sourceMaskHeapModule(w *sourceMaskHeapWitness)(*MaskHeapSupporterT,bool){
 if !w.known(){return nil,false};first,k:=w.access();if !k{return nil,false}
 m:=MaskHeapSupporter;if m==nil||m.sourceNativeAccess{return nil,false}
 if first{
  if m.sourceMask!=nil{return nil,false}
  // Original inherited debugOn Lazy and own simplifyOnConsume Lazy
  // untouched; eager assumeGoodMask then actual HashMap() factory.
  o:=&sourceMaskHeapOwner{self:m,w:w,assumeGoodMask:true}
  if !w.mapModule()||!w.emptyVarargs(){return nil,false}
  o.cache,k=scalachamp.NewSourceKnownSizeMutableMap[silver.SourceDomainSeq[silver.Exp],sourcewriterlist.List[any]](w.keys,0);if !k{return nil,false}
  more,k:=w.emptyIterator();if !k||more{return nil,false}
  m.sourceMask=o
 }
 return m,sourceMaskHeapKnown(m)&&m.sourceMask.w==w
}
func sourceMaskHeapKnown(m *MaskHeapSupporterT)bool{
 if m==nil||m!=MaskHeapSupporter||m.Self()!=m||m.sourceMask==nil||m.sourceNativeAccess{return false};o:=m.sourceMask
 if o.self!=m||!o.w.known()||!o.assumeGoodMask||!m.assumeGoodMask||o.cache==nil{return false}
 n,k:=o.cache.Len();return k&&n==0
}
func(m *MaskHeapSupporterT)requireOrdinarySourceMask(){if m.sourceMask!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected maskHeapSupporter native entry held"})};m.sourceNativeAccess=true}
