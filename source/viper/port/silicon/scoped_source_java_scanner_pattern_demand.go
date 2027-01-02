// Selected OpenJDK21 Scanner.hasNext/next(Pattern) demand order,
// actual buffer/parser callbacks. GPL2+Classpath original; publication held.
package silicon
type sourceScannerTokenEffects struct{
 self *sourceScannerTokenEffects;scanner *sourceJavaScanner
 completeToken func(*sourceJavaScanner,*sourceScannerPattern)(string,bool,bool)
 readInput func(*sourceJavaScanner)bool
 matcherGroup func(any)(string,bool)
 matcherEnd func(any)(int32,bool)
 matcherPattern func(any)(*sourceScannerPattern,bool)
}
func(w *sourceScannerTokenEffects)known(s *sourceJavaScanner)bool{return w!=nil&&w.self==w&&w.scanner==s&&sourceJavaScannerKnown(s)&&w.completeToken!=nil&&w.readInput!=nil&&w.matcherGroup!=nil&&w.matcherEnd!=nil&&w.matcherPattern!=nil}
func sourceScannerRevertState(s *sourceJavaScanner){s.position=s.savedScannerPosition;s.savedScannerPosition=-1;s.skipped=false}
func sourceScannerCacheResult(s *sourceJavaScanner,w *sourceScannerTokenEffects)bool{
 group,k:=w.matcherGroup(s.matcher);if !k{return false};s.hasNextResult=group
 end,k:=w.matcherEnd(s.matcher);if !k{return false};s.hasNextPosition=end
 pattern,k:=w.matcherPattern(s.matcher);if !k||!pattern.known(){return false};s.hasNextPattern=pattern;return true
}
func sourceScannerHasNextPattern(s *sourceJavaScanner,pattern *sourceScannerPattern,w *sourceScannerTokenEffects)(bool,bool){
 if !w.known(s)||s.closed||!pattern.known(){return false,false}
 // Original ensureOpen/null guard; reset regex cache, saveState,
 // modCount and repeat actual getCompleteTokenInBuffer/readInput.
 s.hasNextPattern=nil;s.savedScannerPosition=s.position;s.modCount++
 for{
  _,found,k:=w.completeToken(s,pattern);if !k{return false,false}
  if found{s.matchValid=true;if !sourceScannerCacheResult(s,w){return false,false};sourceScannerRevertState(s);return true,true}
  if s.needInput{if !w.readInput(s){return false,false}}else{sourceScannerRevertState(s);return false,true}
 }
}
func sourceScannerClearCaches(s *sourceJavaScanner){s.hasNextPattern=nil;s.typeCache=nil}
func sourceScannerGetCachedResult(s *sourceJavaScanner)string{s.position=s.hasNextPosition;s.hasNextPattern=nil;s.typeCache=nil;return s.hasNextResult}
func sourceScannerUseTypeCache(s *sourceJavaScanner)bool{if s.closed{return false};s.position=s.hasNextPosition;s.hasNextPattern=nil;s.typeCache=nil;return true}
func sourceScannerNextPattern(s *sourceJavaScanner,pattern *sourceScannerPattern,w *sourceScannerTokenEffects)(string,bool){
 if !w.known(s)||s.closed||!pattern.known(){return "",false};s.modCount++
 if s.hasNextPattern==pattern{return sourceScannerGetCachedResult(s),true}
 sourceScannerClearCaches(s)
 for{
  token,found,k:=w.completeToken(s,pattern);if !k{return "",false}
  if found{s.matchValid=true;s.skipped=false;return token,true}
  if !s.needInput{return "",false} // original throwFor exception held
  if !w.readInput(s){return "",false}
 }
}
