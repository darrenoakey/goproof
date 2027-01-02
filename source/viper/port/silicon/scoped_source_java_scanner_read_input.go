// Selected OpenJDK21 Scanner.readInput/makeSpace; GPL2+Classpath source.
// Physical buffer/source/matcher operations remain actual witness-held.
package silicon
type sourceScannerBufferEffects struct{
 self *sourceScannerBufferEffects;scanner *sourceJavaScanner
 limit,capacity,position func(any)(int32,bool)
 setPosition,setLimit func(any,int32)bool
 compact,flip func(any)bool
 allocate func(int32)(any,bool)
 put func(any,any)bool
 resetMatcher func(any,any)bool
 read func(*sourceJavaStringReader,any)(int32,any,bool) // count, actual caught IOException only, qualification
}
func(w *sourceScannerBufferEffects)known(s *sourceJavaScanner)bool{return w!=nil&&w.self==w&&w.scanner==s&&sourceJavaScannerKnown(s)&&w.limit!=nil&&w.capacity!=nil&&w.position!=nil&&w.setPosition!=nil&&w.setLimit!=nil&&w.compact!=nil&&w.flip!=nil&&w.allocate!=nil&&w.put!=nil&&w.resetMatcher!=nil&&w.read!=nil}
func sourceScannerTranslateSavedIndexes(s *sourceJavaScanner,offset int32){if s.savedScannerPosition!= -1{s.savedScannerPosition-=offset}}
func sourceScannerMakeSpace(s *sourceJavaScanner,w *sourceScannerBufferEffects)bool{
 if !w.known(s){return false}
 sourceScannerClearCaches(s)
 offset:=s.savedScannerPosition;if offset== -1{offset=s.position}
 if !w.setPosition(s.buf,offset){return false}
 if offset>0{
  if !w.compact(s.buf){return false};sourceScannerTranslateSavedIndexes(s,offset);s.position-=offset;return w.flip(s.buf)
 }
 capacity,k:=w.capacity(s.buf);if !k{return false};newSize:=capacity*2
 next,k:=w.allocate(newSize);if !k||next==nil{return false};if !w.put(next,s.buf)||!w.flip(next){return false}
 sourceScannerTranslateSavedIndexes(s,offset);s.position-=offset;s.buf=next;return w.resetMatcher(s.matcher,s.buf)
}
func sourceScannerReadInput(s *sourceJavaScanner,w *sourceScannerBufferEffects)bool{
 if !w.known(s){return false}
 limit,k:=w.limit(s.buf);if !k{return false};capacity,k:=w.capacity(s.buf);if !k{return false};if limit==capacity&&!sourceScannerMakeSpace(s,w){return false}
 // Actual repeated buffer getter demands after possible makeSpace.
 saved,k:=w.position(s.buf);if !k{return false}
 receiver:=s.buf;limit,k=w.limit(s.buf);if !k||!w.setPosition(receiver,limit){return false}
 receiver=s.buf;capacity,k=w.capacity(s.buf);if !k||!w.setLimit(receiver,capacity){return false}
 n,ioe,k:=w.read(s.source,s.buf);if !k{return false}
 if ioe!=nil{s.lastException=ioe;n= -1}
 if n== -1{s.sourceClosed=true;s.needInput=false};if n>0{s.needInput=false}
 receiver=s.buf;position,k:=w.position(s.buf);if !k||!w.setLimit(receiver,position){return false}
 return w.setPosition(s.buf,saved)
}
