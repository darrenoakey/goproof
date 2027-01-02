// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original State default NoopFunctionRecorder and SnapshotMapCache.empty.
// Actual erased empty collection identities (no native proxy).
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceNoopRecorderWitness struct{
 self *sourceNoopRecorderWitness
 access func()(first,known bool)
 empty *sourceRecorderHandlerEmptyWitness
}
func(w *sourceNoopRecorderWitness)known()bool{return w!=nil&&w.self==w&&w.access!=nil&&w.empty.known()}
type sourceNoopRecorderOwner struct{
 self *NoopFunctionRecorderT;w *sourceNoopRecorderWitness
 maps [4]any;sets [8]any
 depth int32
}
func sourceNoopRecorderKnown(x *NoopFunctionRecorderT)bool{
 if x==nil||x!=NoopFunctionRecorder||x.sourceNoop==nil{return false};o:=x.sourceNoop
 if o.self!=x||!o.w.known()||o.depth!=0||x.sourceNativeAccess{return false}
 for _,m:=range o.maps{if m==nil{return false};same,k:=o.w.empty.same(o.maps[0],m);if !k||!same{return false}}
 for _,s:=range o.sets{if s==nil{return false};same,k:=o.w.empty.same(o.sets[0],s);if !k||!same{return false}}
 return true
}
func(x *NoopFunctionRecorderT)requireOrdinaryNoopRecorder(){if x.sourceNoop!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source NoopFunctionRecorder raw field held"})};x.sourceNativeAccess=true}
func(x *NoopFunctionRecorderT)requireNoopRecorderIdentity(){
 if x.sourceNoop==nil{x.sourceNativeAccess=true;return};if !sourceNoopRecorderKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source NoopFunctionRecorder owner held"})}
}
func sourceNoopFunctionRecorder(w *sourceNoopRecorderWitness)(*NoopFunctionRecorderT,bool){
 if !w.known(){return nil,false};first,k:=w.access();if !k{return nil,false};x:=NoopFunctionRecorder
 if first{
  if x.sourceNativeAccess||x.sourceNoop!=nil{return nil,false}
  o:=&sourceNoopRecorderOwner{self:x,w:w}
  // Four independently eager map fields in original declaration
  // order fappToSnaps, fappToSnap, locToSnaps, locToSnap.
  for i:=range o.maps{v,k:=w.empty.mapEmpty();if !k||v==nil{return nil,false};if i>0{same,k:=w.empty.same(o.maps[0],v);if !k||!same{return nil,false}};o.maps[i]=v}
  // Eight independently eager ordered set fields: fvfs, maps, invs,
  // constrained vars, constraints, snapshots, path symbols, macros.
  for i:=range o.sets{v,k:=w.empty.setEmpty();if !k||v==nil{return nil,false};if i>0{same,k:=w.empty.same(o.sets[0],v);if !k||!same{return nil,false}};o.sets[i]=v}
  o.depth=0;x.sourceNoop=o
 }
 return x,sourceNoopRecorderKnown(x)&&x.sourceNoop.w==w
}
func sourceNoopRecorderArguments(x *NoopFunctionRecorderT)(sourceoption.Option[any],bool){if !sourceNoopRecorderKnown(x){return sourceoption.Option[any]{},false};return sourceoption.None[any](),true}

type sourceSnapshotCacheEmptyWitness struct{
 self *sourceSnapshotCacheEmptyWitness
 access func()(first,known bool)
 hashMapEmpty func()(any,bool)
 class func()bool
}
func(w *sourceSnapshotCacheEmptyWitness)known()bool{return w!=nil&&w.self==w&&w.access!=nil&&w.hashMapEmpty!=nil&&w.class!=nil}
type sourceSnapshotCacheOwner struct{self *SnapshotMapCache;w *sourceSnapshotCacheEmptyWitness;empty any}
func sourceSnapshotCacheModule(w *sourceSnapshotCacheEmptyWitness)(*SnapshotMapCacheObjT,bool){
 if !w.known(){return nil,false};first,k:=w.access();if !k{return nil,false};o:=SnapshotMapCacheObj
 if first{if o.sourceNativeAccess||o.sourceCacheModule!=nil{return nil,false};o.sourceCacheModule=w};return o,o.sourceCacheModule==w&&!o.sourceNativeAccess
}
func sourceSnapshotCacheKnown(x *SnapshotMapCache)bool{return x!=nil&&x.sourceCache!=nil&&x.sourceCache.self==x&&x.sourceCache.w.known()&&SnapshotMapCacheObj.sourceCacheModule==x.sourceCache.w&&x.sourceCache.empty!=nil}
func(x *SnapshotMapCache)requireOrdinarySourceSnapshotCache(){if x.sourceCache!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SnapshotMapCache native entry held"})}}
func sourceSnapshotMapCacheEmpty(w *sourceSnapshotCacheEmptyWitness)(*SnapshotMapCache,bool){
 o,k:=sourceSnapshotCacheModule(w);if !k{return nil,false}
 // Original def empty = SnapshotMapCache(HashMap.empty): independent
 // same generated companion receiver before actual HashMap.empty.
 companion,k:=sourceSnapshotCacheModule(w);if !k||companion!=o{return nil,false}
 m,k:=w.hashMapEmpty();if !k||m==nil||!w.class(){return nil,false}
 x:=&SnapshotMapCache{};x.sourceCache=&sourceSnapshotCacheOwner{self:x,w:w,empty:m};return x,sourceSnapshotCacheKnown(x)
}
