// Selected OpenJDK21 Scanner integer pattern/cache and Integer.parseInt
// radix 10 ASCII. Original GPL2+Classpath source; publication held.
package silicon
import "unicode/utf8"
type sourceScannerIntegerBox struct{self *sourceScannerIntegerBox;value int32;unbox func()(int32,bool)}
type sourceScannerIntegerEffects struct{
 self *sourceScannerIntegerEffects;scanner *sourceJavaScanner;tokens *sourceScannerTokenEffects
 matcherGroup func(any,int32)(string,bool,bool) // string, isNull, qualification
 box func(int32)(*sourceScannerIntegerBox,bool)
 numberFormatException func(string,int32)bool // actual matched exception authority
}
func(w *sourceScannerIntegerEffects)known(s *sourceJavaScanner)bool{return w!=nil&&w.self==w&&w.scanner==s&&w.tokens.known(s)&&w.matcherGroup!=nil&&w.box!=nil&&w.numberFormatException!=nil}
func sourceScannerSetRadix(s *sourceJavaScanner,radix int32)bool{
 if radix<2||radix>36{return false};if s.radix!=radix{s.integerPattern=nil;s.radix=radix};return true
}
func sourceScannerIntegerPattern(s *sourceJavaScanner)(*sourceScannerPattern,bool){
 if !sourceJavaScannerKnown(s)||s.radix<2||s.radix>36||s.digits!="0123456789abcdefghijklmnopqrstuvwxyz"{return nil,false}
 if s.integerPattern==nil{
  // Original Scanner.buildIntegerPatternString exact retained locale fields.
  radixDigits:=s.digits[:s.radix];digit:="((?i)["+radixDigits+"\\p{javaDigit}])"
  grouped:="("+s.non0Digit+digit+"?"+digit+"?("+s.groupSeparator+digit+digit+digit+")+)"
  numeral:="(("+digit+"++)|"+grouped+")"
  javaStyle:="([-+]?("+numeral+"))"
  negative:=s.negativePrefix+numeral+s.negativeSuffix;positive:=s.positivePrefix+numeral+s.positiveSuffix
  text:="("+javaStyle+")|("+positive+")|("+negative+")"
  pattern,k:=sourceScannerPatternForName(s.patternCache,text,s.effects.compile);if !k{return nil,false};s.integerPattern=pattern
 }
 return s.integerPattern,s.integerPattern.known()
}
func sourceScannerParseIntASCII(text string,radix int32)(int32,bool,bool){
 if radix!=10||!utf8.ValidString(text){return 0,false,false};for i:=range text{if text[i]>=128{return 0,false,false}}
 if len(text)==0{return 0,false,true}
 negative:=false;i:=0;limit:=int32(-2147483647);first:=text[0]
 if first<'0'{if first=='-'{negative=true;limit=-2147483648}else if first!='+'{return 0,false,true};if len(text)==1{return 0,false,true};i++}
 multmin:=limit/10;var result int32
 for i<len(text){ch:=text[i];i++;if ch<'0'||ch>'9'{return 0,false,true};digit:=int32(ch-'0');if result<multmin{return 0,false,true};result*=10;if result<limit+digit{return 0,false,true};result-=digit}
 if negative{return result,true,true};return -result,true,true
}
func sourceScannerHasNextInt(s *sourceJavaScanner,w *sourceScannerIntegerEffects)(bool,bool){
 if !w.known(s){return false,false};radix:=s.defaultRadix;if radix!=10||!sourceScannerSetRadix(s,radix){return false,false}
 pattern,k:=sourceScannerIntegerPattern(s);if !k{return false,false}
 result,k:=sourceScannerHasNextPattern(s,pattern,w.tokens);if !k||!result{return result,k}
 _,isNull,k:=w.matcherGroup(s.matcher,s.simpleGroupIndex);if !k||isNull{return false,false} // processIntegerToken held
 value,valid,k:=sourceScannerParseIntASCII(s.hasNextResult,radix);if !k{return false,false}
 if !valid{if !w.numberFormatException(s.hasNextResult,radix){return false,false};return false,true}
 box,k:=w.box(value);if !k||box==nil||box.self!=box||box.value!=value||box.unbox==nil{return false,false};s.typeCache=box;return true,true
}
func sourceScannerNextInt(s *sourceJavaScanner,w *sourceScannerIntegerEffects)(int32,bool){
 if !w.known(s){return 0,false};radix:=s.defaultRadix;if radix!=10{return 0,false}
 if box,k:=s.typeCache.(*sourceScannerIntegerBox);k&&box!=nil&&s.radix==radix{
  if box.self!=box||box.unbox==nil{return 0,false};value,k:=box.unbox();if !k||value!=box.value||!sourceScannerUseTypeCache(s){return 0,false};return value,true
 }
 if !sourceScannerSetRadix(s,radix){return 0,false};sourceScannerClearCaches(s)
 pattern,k:=sourceScannerIntegerPattern(s);if !k{return 0,false};token,k:=sourceScannerNextPattern(s,pattern,w.tokens);if !k{return 0,false}
 _,isNull,k:=w.matcherGroup(s.matcher,s.simpleGroupIndex);if !k||isNull{return 0,false} // processIntegerToken held
 value,valid,k:=sourceScannerParseIntASCII(token,radix);return value,k&&valid // original InputMismatch/position recovery held
}
