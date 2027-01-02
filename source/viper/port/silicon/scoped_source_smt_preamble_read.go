// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original SMTLib2PreambleReader.scala selected readPreamble.
package silicon
import("strings";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/silver")
type sourcePreambleLineIterator struct{
 self *sourcePreambleLineIterator
 hasNext func()(bool,bool)
 next func()(string,bool)
}
type sourcePreambleStreamEffects struct{
 self *sourcePreambleStreamEffects;reader *SMTLib2PreambleReader
 getClass func(*SMTLib2PreambleReader)(any,bool)
 getResourceAsStream func(any,string)(any,bool)
 fromInputStream func(any)(any,bool)
 getLines func(any)(*sourcePreambleLineIterator,bool)
 close func(any)bool
}
func(w *sourcePreambleStreamEffects)known(r *SMTLib2PreambleReader)bool{return w!=nil&&w.self==w&&r!=nil&&r.Self()==r&&r.sourcePreamble==w&&w.reader==r&&w.getClass!=nil&&w.getResourceAsStream!=nil&&w.fromInputStream!=nil&&w.getLines!=nil&&w.close!=nil}
func sourceNewSMTLib2PreambleReader(w *sourcePreambleStreamEffects)(*SMTLib2PreambleReader,bool){
 if w==nil||w.self!=w||w.reader!=nil{return nil,false}
 x:=&SMTLib2PreambleReader{};x.InitSelf(x);x.sourcePreamble=w;w.reader=x
 return x,w.known(x)
}
func(x *SMTLib2PreambleReader)requireOrdinaryPreambleReader(){if x.sourcePreamble!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SMTLib2PreambleReader native entry held"})}}
func sourcePreambleTrimASCII(s string)(string,bool){
 for i:=0;i<len(s);i++{if s[i]>=128{return "",false}}
 a,b:=0,len(s);for a<b&&s[a]<=0x20{a++};for a<b&&s[b-1]<=0x20{b--};return s[a:b],true
}
func sourcePreambleTakeIndented(lines sourcewriterlist.List[string])(sourcewriterlist.List[string],bool){
 if !lines.Known(){return sourcewriterlist.List[string]{},false}
 // Actual List.takeWhile fresh strict ListBuffer/result, no additional
 // predicate demand after first non-indented line.
 rest:=lines
 return sourcewriterlist.FromIteratorQualified(func()(string,bool,bool){
  if rest.IsEmpty(){return "",false,true};head:=rest.Head()
  if !strings.HasPrefix(head,"\t")&&!strings.HasPrefix(head,"  "){return "",false,true}
  value:=rest.Head();rest=rest.DropOne();return value,true,true
 })
}
func sourcePreambleRead(r *SMTLib2PreambleReader,resource string,w *sourcePreambleStreamEffects)(sourcewriterlist.List[string],bool){
 if !w.known(r){return sourcewriterlist.List[string]{},false}
 clazz,k:=w.getClass(r);if !k||clazz==nil{return sourcewriterlist.List[string]{},false}
 in,k:=w.getResourceAsStream(clazz,resource);if !k||in==nil{return sourcewriterlist.List[string]{},false} // original exception held
 source,k:=w.fromInputStream(in);if !k||source==nil{return sourcewriterlist.List[string]{},false}
 it,k:=w.getLines(source);if !k||it==nil||it.self!=it||it.hasNext==nil||it.next==nil{return sourcewriterlist.List[string]{},false}
 lines,k:=sourcewriterlist.FromIteratorQualified(func()(string,bool,bool){more,k:=it.hasNext();if !k||!more{return "",false,k};line,k:=it.next();return line,k,k});if !k{return sourcewriterlist.List[string]{},false}
 // Original complete List.filterNot: two independent trim demands
 // except when first compares empty, then original in.close.
 lines,k=sourcewriterlist.FilterQualified(lines,func(s string)(bool,bool){first,k:=sourcePreambleTrimASCII(s);if !k{return false,false};if first==""{return false,true};second,k:=sourcePreambleTrimASCII(s);return !strings.HasPrefix(second,";"),k});if !k||!w.close(in){return sourcewriterlist.List[string]{},false}
 assertions:=sourcewriterlist.Nil[string]()
 for !lines.IsEmpty(){
  head:=lines.Head();tail:=lines.DropOne();indented,k:=sourcePreambleTakeIndented(tail);if !k{return sourcewriterlist.List[string]{},false}
  part:=sourcewriterlist.Cons(head,indented)
  n:=part.Len();for i:=0;i<n;i++{if lines.IsEmpty(){return sourcewriterlist.List[string]{},false};lines=lines.DropOne()}
  // Original part.mkString single newline separator, then fresh Cons.
  var out strings.Builder
  iter:=part
  if !iter.IsEmpty(){out.WriteString(iter.Head());iter=iter.DropOne();for !iter.IsEmpty(){out.WriteByte('\n');out.WriteString(iter.Head());iter=iter.DropOne()}}
  assertions=sourcewriterlist.Cons(out.String(),assertions)
 }
 return sourcewriterlist.Reverse(assertions),true
}
