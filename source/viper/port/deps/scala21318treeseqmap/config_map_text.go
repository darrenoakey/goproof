// Scala 2.13.18 TreeSeqMap and StrictOptimizedIterableOps selected
// String non-pair map; Apache-2.0 original NOTICE, publication held.
package scala21318treeseqmap
import("strings";"gobra-direct/viper/deps/sourcewriterlist")
func SourceConfigMapOptionLines(m *ConfigTreeSeqMap)(sourcewriterlist.List[string],bool){
 if !m.valid(){return sourcewriterlist.List[string]{},false}
 // Original generic non-pair map strict Iterable.newBuilder (List),
 // then actual TreeSeqMap iterator and fresh binding tuple per item.
 var it *ConfigIterator
 return sourcewriterlist.FromIteratorQualified(func()(string,bool,bool){
  if it==nil{it=m.Iterator()}
  if !it.HasNext(){return "",false,true};pair:=it.Next();if !pair.valid(){return "",false,false}
  return "(set-option :"+pair.key.text+" "+pair.value.text+")",true,true
 })
}
func SourceConfigMapEntryText(m *ConfigTreeSeqMap)(string,bool){
 if !m.valid(){return "",false}
 // Independent original mkString over actual Tuple2 iterator.
 // Its product toString is `(key,value)` with no spaces.
 if m.mapping.Len()==0{return "",true}
 var out strings.Builder
 it:=m.Iterator();if !it.HasNext(){return "",false}
 first:=true
 for{
  pair:=it.Next();if !pair.valid(){return "",false}
  if !first{out.WriteString(", ")};first=false
  out.WriteByte('(');out.WriteString(pair.key.text);out.WriteByte(',');out.WriteString(pair.value.text);out.WriteByte(')')
  if !it.HasNext(){break}
 }
 return out.String(),true
}
