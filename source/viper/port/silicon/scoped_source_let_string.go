// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Let.toString same Lazy; actual TreeSeqMap non-pair map
// inherits StrictOptimizedIterableOps.map with immutable.Iterable
// factory delegated to List. Logical String behavior, physical held.
package silicon
import("strings";"gobra-direct/viper/deps/sourcewriterlist")
func sourceLetString(x *Let)(string,bool){
 if !sourceLetKnown(x){return "",false};o:=x.sourceLet
 return x.toString.GetQualified(func()(string,bool){
  // Original fresh ListBuffer builder before actual TreeSeqMap
  // iterator. Complete each interpolation argument pair before
  // StringContext conversion of key then value and independent addOne.
  builder:=sourcewriterlist.NewSourceAppendOnlyListBuffer[string]()
  it,k:=o.members.bindings.Iterator();if !k{return "",false}
  for{more,k:=it.HasNext();if !k{return "",false};if !more{break}
   pair,k:=it.Next();if !k||pair==nil{return "",false}
   key,value:=pair.Key,pair.Value
   left,k:=sourceSelectedTermString(key);if !k{return "",false}
   right,k:=sourceSelectedTermString(value);if !k||!builder.AddOne(left+" = "+right){return "",false}
  }
  list,k:=builder.Result();if !k{return "",false}
  // Original outer interpolation now has both argument references
  // (completed mapped List, body) before either conversion.
  body:=x.body
  var mapped string
  if list.IsEmpty(){mapped="List()"}else{
   // Original List.toString -> mkString -> new StringBuilder,
   // append start before independent actual List iterator.
   var buf strings.Builder;buf.WriteString("List(")
   inner,k:=sourcewriterlist.NewSourceListIterator(list);if !k{return "",false}
   more,k:=inner.HasNext();if !k{return "",false}
   if more{
    part,k:=inner.Next();if !k{return "",false};buf.WriteString(part)
    for{more,k:=inner.HasNext();if !k{return "",false};if !more{break};buf.WriteString(", ");part,k:=inner.Next();if !k{return "",false};buf.WriteString(part)}
   }
   buf.WriteString(")");mapped=buf.String()
  }
  str,k:=sourceSelectedTermString(body);if !k{return "",false}
  o.stringKnown=true;return "let "+mapped+" in "+str,true
 },func(string)bool{return o.stringKnown})
}
