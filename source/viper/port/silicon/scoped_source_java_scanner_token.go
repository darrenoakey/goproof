// Selected OpenJDK21 Scanner.getCompleteTokenInBuffer.
// GPL2+Classpath original source; publication held.
package silicon
type sourceScannerCompleteTokenEffects struct{
 self *sourceScannerCompleteTokenEffects;scanner *sourceJavaScanner
 limit func(any)(int32,bool)
 usePattern func(any,*sourceScannerPattern)bool
 region func(any,int32,int32)bool
 lookingAt,hitEnd,find,requireEnd,matches func(any)(bool,bool)
 start,end func(any)(int32,bool)
 group func(any)(string,bool)
 findAnyPattern func()(*sourceScannerPattern,bool)
}
func(w *sourceScannerCompleteTokenEffects)known(s *sourceJavaScanner)bool{return w!=nil&&w.self==w&&w.scanner==s&&sourceJavaScannerKnown(s)&&w.limit!=nil&&w.usePattern!=nil&&w.region!=nil&&w.lookingAt!=nil&&w.hitEnd!=nil&&w.find!=nil&&w.requireEnd!=nil&&w.matches!=nil&&w.start!=nil&&w.end!=nil&&w.group!=nil&&w.findAnyPattern!=nil}
func sourceScannerRegionToLimit(s *sourceJavaScanner,w *sourceScannerCompleteTokenEffects)bool{
 matcher,position:=s.matcher,s.position;limit,k:=w.limit(s.buf);return k&&w.region(matcher,position,limit)
}
func sourceScannerCompleteToken(s *sourceJavaScanner,pattern *sourceScannerPattern,w *sourceScannerCompleteTokenEffects)(string,bool,bool){
 if !w.known(s)||pattern!=nil&&!pattern.known(){return "",false,false}
 s.matchValid=false
 if !w.usePattern(s.matcher,s.delimPattern){return "",false,false}
 // Original only one leading delimiter skip, wait if hitEnd and source open.
 if !s.skipped{
  if !sourceScannerRegionToLimit(s,w){return "",false,false}
  looking,k:=w.lookingAt(s.matcher);if !k{return "",false,false}
  if looking{
   hit,k:=w.hitEnd(s.matcher);if !k{return "",false,false};if hit&&!s.sourceClosed{s.needInput=true;return "",false,true}
   s.skipped=true;end,k:=w.end(s.matcher);if !k{return "",false,false};s.position=end
  }
 }
 position:=s.position;limit,k:=w.limit(s.buf);if !k{return "",false,false};if position==limit{if !s.sourceClosed{s.needInput=true};return "",false,true}
 if !sourceScannerRegionToLimit(s,w){return "",false,false}
 found,k:=w.find(s.matcher);if !k{return "",false,false}
 if found{end,k:=w.end(s.matcher);if !k{return "",false,false};if end==s.position{found,k=w.find(s.matcher);if !k{return "",false,false}}}
 if found{
  require,k:=w.requireEnd(s.matcher);if !k{return "",false,false};if require&&!s.sourceClosed{s.needInput=true;return "",false,true}
  tokenEnd,k:=w.start(s.matcher);if !k{return "",false,false}
  if pattern==nil{pattern,k=w.findAnyPattern();if !k||!pattern.known(){return "",false,false}}
  if !w.usePattern(s.matcher,pattern)||!w.region(s.matcher,s.position,tokenEnd){return "",false,false}
  matches,k:=w.matches(s.matcher);if !k||!matches{return "",false,k}
  value,k:=w.group(s.matcher);if !k{return "",false,false};end,k:=w.end(s.matcher);if !k{return "",false,false};s.position=end;return value,true,true
 }
 if s.sourceClosed{
  if pattern==nil{pattern,k=w.findAnyPattern();if !k||!pattern.known(){return "",false,false}}
  if !w.usePattern(s.matcher,pattern)||!sourceScannerRegionToLimit(s,w){return "",false,false}
  matches,k:=w.matches(s.matcher);if !k||!matches{return "",false,k}
  value,k:=w.group(s.matcher);if !k{return "",false,false};end,k:=w.end(s.matcher);if !k{return "",false,false};s.position=end;return value,true,true
 }
 s.needInput=true;return "",false,true
}
