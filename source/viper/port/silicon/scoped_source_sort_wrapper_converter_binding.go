// Selected actual logical converter result; physical String occurrence
// must be supplied by its own exact source witness.
package silicon
import "gobra-direct/viper/deps/scala21318treeseqmap"
type sourceWrapperConverterOccurrenceWitness struct{
 self *sourceWrapperConverterOccurrenceWitness
 effects *sourceSortWrapperEmitEffects
 occurrence func(*TermToSMTLib2Converter,Sort,bool,string)(scala21318treeseqmap.SourceTreeSeqKey,bool)
}
func sourceBindWrapperConverter(w *sourceSortWrapperEmitEffects,a *sourceWrapperConverterOccurrenceWitness)bool{
 if w==nil||w.self!=w||a==nil||a.self!=a||a.effects!=w||a.occurrence==nil||w.sanitized!=nil||w.convert!=nil{return false}
 convert:=func(x *TermToSMTLib2Converter,sort Sort,sanitized bool)(sourceWrapperText,bool){
  text,k:=sourceSMTConvertSort(x,sort,sanitized);if !k{return sourceWrapperText{},false}
  occurrence,k:=a.occurrence(x,sort,sanitized,text);if !k{return sourceWrapperText{},false}
  v:=sourceWrapperText{text:text,occurrence:occurrence};return v,v.known()
 }
 w.sanitized=func(x *TermToSMTLib2Converter,sort Sort)(sourceWrapperText,bool){return convert(x,sort,true)}
 w.convert=func(x *TermToSMTLib2Converter,sort Sort)(sourceWrapperText,bool){return convert(x,sort,false)}
 return true
}
