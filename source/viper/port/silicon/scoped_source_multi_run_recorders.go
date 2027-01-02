// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original MultiRunRecorders module and empty selected lifecycle.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption")
type sourceMultiRunRecordersWitness struct{
 self *sourceMultiRunRecordersWitness
 access func()(first,known bool)
 mapModule,arrayBufferModule func()bool
 keys *scalachamp.Ops[string]
}
func(w *sourceMultiRunRecordersWitness)known()bool{return w!=nil&&w.self==w&&w.access!=nil&&w.mapModule!=nil&&w.arrayBufferModule!=nil&&w.keys!=nil}
type sourceMultiRunRecordersOwner struct{
 self *MultiRunRecordersT;w *sourceMultiRunRecordersWitness
 recorders *scalachamp.SourceMutableLookupMap[string,MultiRunRecorder]
 sinks *silver.ScopedSourceArrayBuffer[*silver.JPrintWriter]
 source sourceoption.Option[string]
}
func sourceMultiRunRecordersModule(w *sourceMultiRunRecordersWitness)(*MultiRunRecordersT,bool){
 if !w.known(){return nil,false};first,k:=w.access();if !k{return nil,false}
 m:=MultiRunRecorders;if m==nil||m.sourceNativeAccess{return nil,false}
 if first{
  if m.sourceRecorders!=nil||!w.mapModule(){return nil,false}
  recorders,k:=scalachamp.NewSourceMutableLookupMap[string,MultiRunRecorder](w.keys);if !k||!w.arrayBufferModule(){return nil,false}
  sinks:=silver.ScopedSourceNewArrayBuffer[*silver.JPrintWriter]()
  m.sourceRecorders=&sourceMultiRunRecordersOwner{self:m,w:w,recorders:recorders,sinks:sinks,source:sourceoption.None[string]()}
 }
 return m,sourceMultiRunRecordersKnown(m)&&m.sourceRecorders.w==w
}
func sourceMultiRunRecordersKnown(m *MultiRunRecordersT)bool{
 if m==nil||m!=MultiRunRecorders||m.sourceNativeAccess||m.sourceRecorders==nil{return false};o:=m.sourceRecorders
 if o.self!=m||!o.w.known()||o.recorders==nil||!o.sinks.Known()||!o.source.Known(){return false}
 n,k:=o.recorders.Len();if !k||n!=0{return false};n,k=o.sinks.Len();return k&&n==0
}
func sourceMultiRunRecordersSetSource(m *MultiRunRecordersT,s sourceoption.Option[string])bool{if !sourceMultiRunRecordersKnown(m)||!s.Known(){return false};m.sourceRecorders.source=s;return true}
func sourceMultiRunRecordersLifecycle(m *MultiRunRecordersT,op string)bool{
 if !sourceMultiRunRecordersKnown(m){return false};o:=m.sourceRecorders
 switch op{
 case "Start":
  n,k:=o.recorders.Len();if !k||n!=0{return false};n,k=o.sinks.Len();return k&&n==0
 case "Reset","Stop":
  // Actual valuesIterator foreach then ArrayBuffer foreach; selected
  // empty means no recorder/writer callbacks. Positive effects held.
  if !o.recorders.IterateValues(func(MultiRunRecorder)bool{return false})||!o.sinks.Foreach(func(*silver.JPrintWriter)bool{return false}){return false}
  if op=="Stop"{o.recorders.Clear();return o.sinks.Clear()}
  return true
 }
 return false
}
func(m *MultiRunRecordersT)requireOrdinarySourceMultiRunRecorders(){if m.sourceRecorders!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected MultiRunRecorders native entry held"})};m.sourceNativeAccess=true}
