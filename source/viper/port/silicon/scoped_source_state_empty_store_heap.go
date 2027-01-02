// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original State default Store() and Heap() selected source factories.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scala21318treeseqmap";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewritervec")
type sourceStateEmptyOwnersWitness struct{
 self *sourceStateEmptyOwnersWitness
 store,heap func()(first,known bool)
 class func(string)bool
 mapEmpty,vectorEmpty func()bool
}
func(w *sourceStateEmptyOwnersWitness)known()bool{return w!=nil&&w.self==w&&w.store!=nil&&w.heap!=nil&&w.class!=nil&&w.mapEmpty!=nil&&w.vectorEmpty!=nil}
func(o *StoreObjT)requireOrdinaryStateStoreModule(){if o.sourceStateEmpty!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Store native factory held"})};o.sourceNativeAccess=true}
func(o *HeapObjT)requireOrdinaryStateHeapModule(){if o.sourceStateEmpty!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Heap native factory held"})};o.sourceNativeAccess=true}
func sourceStateStoreModule(w *sourceStateEmptyOwnersWitness)(*StoreObjT,bool){
 if !w.known(){return nil,false};first,k:=w.store();if !k{return nil,false};o:=StoreObj
 if first{if o.sourceNativeAccess||o.sourceStateEmpty!=nil{return nil,false};o.sourceStateEmpty=w}
 return o,o.sourceStateEmpty==w&&!o.sourceNativeAccess
}
func sourceStateHeapModule(w *sourceStateEmptyOwnersWitness)(*HeapObjT,bool){
 if !w.known(){return nil,false};first,k:=w.heap();if !k{return nil,false};o:=HeapObj
 if first{if o.sourceNativeAccess||o.sourceStateEmpty!=nil{return nil,false};o.sourceStateEmpty=w}
 return o,o.sourceStateEmpty==w&&!o.sourceNativeAccess
}
type sourceStateStorePair struct{term Term;exp sourceoption.Option[silver.Exp]}
type sourceStateStoreOwner struct{
 self *MapBackedStore;w *sourceStateEmptyOwnersWitness
 values scala21318treeseqmap.SourceTypedTreeSeqMap[silver.AbstractLocalVar,*sourceStateStorePair]
}
func sourceStateStoreKnown(s *MapBackedStore)bool{return s!=nil&&s.sourceStore!=nil&&s.sourceStore.self==s&&s.sourceStore.w.known()&&StoreObj.sourceStateEmpty==s.sourceStore.w&&s.sourceStore.values.Known()}
func(s *MapBackedStore)requireOrdinaryStateStore(){if s.sourceStore!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Store native entry held"})}}
func sourceStateStoreKeyHash(k silver.AbstractLocalVar)(uint32,bool){x,ok:=k.(*silver.LocalVar);if !ok||!silver.SourceLocalVarAdmitted(x){return 0,false};return silver.SourceLocalVarHash(x)}
func sourceStateStoreKeyEqual(a,b silver.AbstractLocalVar)(bool,bool){x,k:=a.(*silver.LocalVar);y,l:=b.(*silver.LocalVar);if !k||!l{return false,false};return silver.SourceLocalVarEqual(x,y)}
func sourceStateStoreKeySame(a,b silver.AbstractLocalVar)(bool,bool){x,k:=a.(*silver.LocalVar);y,l:=b.(*silver.LocalVar);if !k||!l{return false,false};return silver.SourceLocalVarSame(x,y)}
func sourceStateStoreEmpty(w *sourceStateEmptyOwnersWitness)(*MapBackedStore,bool){
 o,k:=sourceStateStoreModule(w);if !k||o!=StoreObj||!w.class("MapBackedStore")||!w.mapEmpty(){return nil,false}
 keys,k:=scalachamp.NewOps(sourceStateStoreKeyHash,sourceStateStoreKeyEqual,sourceStateStoreKeySame);if !k{return nil,false}
 m,k:=scala21318treeseqmap.NewEmptySourceTypedTreeSeqMap[silver.AbstractLocalVar,*sourceStateStorePair](keys);if !k{return nil,false}
 // Original new MapBackedStore(Map.empty), eager val values retains
 // same actual logical typed view of the erased TreeSeqMap.
 s:=&MapBackedStore{};s.sourceStore=&sourceStateStoreOwner{self:s,w:w,values:m};return s,sourceStateStoreKnown(s)
}
type sourceStateHeapOwner struct{self *ListBackedHeap;w *sourceStateEmptyOwnersWitness;chunks sourcewritervec.SourceWriterEffectVector[Chunk]}
func sourceStateHeapKnown(h *ListBackedHeap)bool{return h!=nil&&h.sourceHeap!=nil&&h.sourceHeap.self==h&&h.sourceHeap.w.known()&&HeapObj.sourceStateEmpty==h.sourceHeap.w&&h.sourceHeap.chunks.Known()&&h.chunks==nil}
func(h *ListBackedHeap)requireOrdinaryStateHeap(){if h.sourceHeap!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Heap native entry held"})}}
func sourceStateHeapEmpty(w *sourceStateEmptyOwnersWitness)(*ListBackedHeap,bool){
 o,k:=sourceStateHeapModule(w);if !k||o!=HeapObj||!w.class("ListBackedHeap")||!w.vectorEmpty(){return nil,false}
 // Original fresh ListBackedHeap holds actual Vector.empty (not List).
 h:=&ListBackedHeap{};h.sourceHeap=&sourceStateHeapOwner{self:h,w:w,chunks:sourcewritervec.EmptySourceVector[Chunk]()};return h,sourceStateHeapKnown(h)
}
