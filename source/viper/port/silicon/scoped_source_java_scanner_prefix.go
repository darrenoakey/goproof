// Selected OpenJDK21 Scanner/StringReader/Reader source constructors
// and PatternLRUCache; GPL2+Classpath source, publication held.
package silicon
import("unicode/utf8";"gobra-direct/viper/silver")
type sourceJavaStringReader struct{self,lock *sourceJavaStringReader;text,originalText string;length,next,mark int32;closed bool}
func sourceNewJavaStringReader(text string)(*sourceJavaStringReader,bool){
 if !utf8.ValidString(text){return nil,false}
 // Original Reader() lock=this, subclass zero next/mark then length before String val.
 r:=&sourceJavaStringReader{};r.self=r;r.lock=r
 var length int64;for _,ch:=range text{length++;if ch>0xffff{length++};if length>2147483647{return nil,false}};r.length=int32(length);r.text=text;r.originalText=text;return r,true
}
func sourceJavaStringReaderKnown(r *sourceJavaStringReader)bool{
 if r==nil||r.self!=r||r.lock!=r||r.closed||r.text!=r.originalText||!utf8.ValidString(r.text)||r.length<0||r.next<0||r.mark<0||r.next>r.length||r.mark>r.length{return false};var n int64;for _,ch:=range r.text{n++;if ch>0xffff{n++}};return n==int64(r.length)
}
type sourceScannerPattern struct{self *sourceScannerPattern;name func()(string,bool)}
func(p *sourceScannerPattern)known()bool{return p!=nil&&p.self==p&&p.name!=nil}
type sourceScannerPatternLRU struct{size int32;array []*sourceScannerPattern}
func sourceScannerMovePatternToFront(values []*sourceScannerPattern,index int){
 ob:=values[index];for j:=index;j>0;j--{values[j]=values[j-1]};values[0]=ob
}
func sourceScannerPatternForName(c *sourceScannerPatternLRU,name string,compile func(string)(*sourceScannerPattern,bool))(*sourceScannerPattern,bool){
 if c==nil||c.size!=7||compile==nil{return nil,false}
 if c.array==nil{c.array=make([]*sourceScannerPattern,c.size)}else{
  if len(c.array)!=int(c.size){return nil,false}
  for i,p:=range c.array{if p==nil{continue};if !p.known(){return nil,false};actual,k:=p.name();if !k{return nil,false};same,k:=silver.SourceCauseStringEqual(actual,name);if !k{return nil,false};if same{if i>0{sourceScannerMovePatternToFront(c.array,i)};return p,true}}
 }
 p,k:=compile(name);if !k||!p.known(){return nil,false};c.array[len(c.array)-1]=p;sourceScannerMovePatternToFront(c.array,len(c.array)-1);return p,true
}
type sourceJavaScanner struct{
 self *sourceJavaScanner;effects *sourceScannerCtorEffects
 buf,matcher any;position,hasNextPosition int32
 delimPattern,hasNextPattern,integerPattern,floatPattern,decimalPattern *sourceScannerPattern
 hasNextResult string;source *sourceJavaStringReader
 sourceClosed,needInput,skipped,matchValid,closed bool
 savedScannerPosition,radix,defaultRadix,modCount int32
 typeCache,lastException,locale any
 patternCache *sourceScannerPatternLRU
 groupSeparator,decimalSeparator,nanString,infinityString,positivePrefix,negativePrefix,positiveSuffix,negativeSuffix string
 digits,non0Digit string;simpleGroupIndex int32
}
type sourceScannerCtorEffects struct{
 self *sourceScannerCtorEffects
 class func(string)bool
 whitespacePattern func()(*sourceScannerPattern,bool)
 allocateCharBuffer func(int32)(any,bool)
 limit func(any,int32)bool
 matcher func(*sourceScannerPattern,any)(any,bool)
 transparentBounds,anchoringBounds func(any,bool)bool
 defaultFormatLocale func()(any,bool)
 useLocale func(*sourceJavaScanner,any)bool
 compile func(string)(*sourceScannerPattern,bool)
}
func(w *sourceScannerCtorEffects)known()bool{return w!=nil&&w.self==w&&w.class!=nil&&w.whitespacePattern!=nil&&w.allocateCharBuffer!=nil&&w.limit!=nil&&w.matcher!=nil&&w.transparentBounds!=nil&&w.anchoringBounds!=nil&&w.defaultFormatLocale!=nil&&w.useLocale!=nil&&w.compile!=nil}
func sourceJavaScannerKnown(s *sourceJavaScanner)bool{return s!=nil&&s.self==s&&s.effects.known()&&sourceJavaStringReaderKnown(s.source)&&s.delimPattern.known()&&s.buf!=nil&&s.matcher!=nil&&s.patternCache!=nil&&s.patternCache.size==7&&s.locale!=nil}
func sourceNewJavaScanner(text string,w *sourceScannerCtorEffects)(*sourceJavaScanner,bool){
 if !w.known()||!w.class("java.util.Scanner")||!w.class("java.io.StringReader"){return nil,false}
 // Original Scanner(String) delegated arguments: new StringReader then
 // original static WHITESPACE_PATTERN, never a fabricated native regex.
 readable,k:=sourceNewJavaStringReader(text);if !k{return nil,false};pattern,k:=w.whitespacePattern();if !k||!pattern.known(){return nil,false}
 // Original instance field initializers in declaration order before
 // selected constructor body. Zero-valued fields are retained.
 s:=&sourceJavaScanner{effects:w,savedScannerPosition:-1,radix:10,defaultRadix:10};s.self=s
 if !w.class("java.util.Scanner$PatternLRUCache"){return nil,false};s.patternCache=&sourceScannerPatternLRU{size:7}
 s.groupSeparator="\\,";s.decimalSeparator="\\.";s.nanString="NaN";s.infinityString="Infinity";s.negativePrefix="\\-"
 s.digits="0123456789abcdefghijklmnopqrstuvwxyz";s.non0Digit="[\\p{javaDigit}&&[^0]]";s.simpleGroupIndex=5
 s.source=readable;s.delimPattern=pattern
 buf,k:=w.allocateCharBuffer(1024);if !k||buf==nil{return nil,false};s.buf=buf
 if !w.limit(buf,0){return nil,false};matcher,k:=w.matcher(pattern,buf);if !k||matcher==nil{return nil,false};s.matcher=matcher
 if !w.transparentBounds(matcher,true)||!w.anchoringBounds(matcher,false){return nil,false}
 locale,k:=w.defaultFormatLocale();if !k||locale==nil||!w.useLocale(s,locale){return nil,false}
 return s,sourceJavaScannerKnown(s)
}
func sourceJavaScannerUseDelimiter(s *sourceJavaScanner,pattern string)bool{
 if !sourceJavaScannerKnown(s){return false};s.modCount++
 p,k:=sourceScannerPatternForName(s.patternCache,pattern,s.effects.compile);if !k{return false};s.delimPattern=p;return true
}
