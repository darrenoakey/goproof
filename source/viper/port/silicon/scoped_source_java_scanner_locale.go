// Selected OpenJDK21 Scanner.useLocale and Pattern.quote, GPL2+Classpath
// original source; publication held.
package silicon
import("strconv";"strings";"unicode/utf8")
type sourceScannerLocaleEffects struct{
 self *sourceScannerLocaleEffects
 equal func(any,any)(bool,bool)
 numberFormat func(any)(any,bool)
 decimalSymbols func(any)(any,bool)
 isDecimalFormat func(any)(bool,bool)
 groupingSeparator,decimalSeparator func(any)(uint16,bool)
 nan,infinity func(any)(string,bool)
 positivePrefix,negativePrefix,positiveSuffix,negativeSuffix func(any)(string,bool)
}
func(w *sourceScannerLocaleEffects)known()bool{return w!=nil&&w.self==w&&w.equal!=nil&&w.numberFormat!=nil&&w.decimalSymbols!=nil&&w.isDecimalFormat!=nil&&w.groupingSeparator!=nil&&w.decimalSeparator!=nil&&w.nan!=nil&&w.infinity!=nil&&w.positivePrefix!=nil&&w.negativePrefix!=nil&&w.positiveSuffix!=nil&&w.negativeSuffix!=nil}
func sourceScannerPatternQuote(text string)(string,bool){
 if !utf8.ValidString(text)||len(text)>1<<20{return "",false}
 slash:=strings.Index(text,"\\E");if slash<0{return "\\Q"+text+"\\E",true}
 // Original slash-E branch: logical UTF16 hint (physical capacity held),
 // ordered builder appends then repeated String.indexOf from current.
 n:=0;for _,c:=range text{n++;if c>0xffff{n++}}
 hint:=n<<1;if n>=2147483647-8-n{hint=2147483647-8};_ = hint
 var out strings.Builder;out.WriteString("\\Q");current:=0
 for{
  out.WriteString(text[current:slash]);out.WriteString("\\E\\\\E\\Q");current=slash+2
  next:=strings.Index(text[current:],"\\E");if next<0{break};slash=current+next
 }
 out.WriteString(text[current:]);out.WriteString("\\E");return out.String(),true
}
func sourceScannerQuoteNonEmpty(value string)(string,bool){if value==""{return "",true};return sourceScannerPatternQuote(value)}
func sourceJavaScannerUseLocale(s *sourceJavaScanner,locale any,w *sourceScannerLocaleEffects)bool{
 // Called from original Scanner constructor before final known owner.
 if s==nil||s.self!=s||!w.known()||locale==nil{return false}
 same,k:=w.equal(locale,s.locale);if !k{return false};if same{return true}
 s.modCount++;s.locale=locale
 nf,k:=w.numberFormat(locale);if !k||nf==nil{return false};dfs,k:=w.decimalSymbols(locale);if !k||dfs==nil{return false}
 isDecimal,k:=w.isDecimalFormat(nf);if !k||!isDecimal{return false} // original alternate provider branch held
 df:=nf
 c,k:=w.groupingSeparator(dfs);if !k{return false};s.groupSeparator="\\x{"+strconv.FormatUint(uint64(c),16)+"}"
 c,k=w.decimalSeparator(dfs);if !k{return false};s.decimalSeparator="\\x{"+strconv.FormatUint(uint64(c),16)+"}"
 v,k:=w.nan(dfs);if !k{return false};s.nanString,k=sourceScannerPatternQuote(v);if !k{return false}
 v,k=w.infinity(dfs);if !k{return false};s.infinityString,k=sourceScannerPatternQuote(v);if !k{return false}
 v,k=w.positivePrefix(df);if !k{return false};s.positivePrefix=v;s.positivePrefix,k=sourceScannerQuoteNonEmpty(s.positivePrefix);if !k{return false}
 v,k=w.negativePrefix(df);if !k{return false};s.negativePrefix=v;s.negativePrefix,k=sourceScannerQuoteNonEmpty(s.negativePrefix);if !k{return false}
 v,k=w.positiveSuffix(df);if !k{return false};s.positiveSuffix=v;s.positiveSuffix,k=sourceScannerQuoteNonEmpty(s.positiveSuffix);if !k{return false}
 v,k=w.negativeSuffix(df);if !k{return false};s.negativeSuffix=v;s.negativeSuffix,k=sourceScannerQuoteNonEmpty(s.negativeSuffix);if !k{return false}
 s.integerPattern=nil;s.floatPattern=nil;return true
}
