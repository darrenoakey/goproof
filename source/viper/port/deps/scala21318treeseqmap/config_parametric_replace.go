// Selected OpenJDK21 String.replace / StringLatin1.replace exact
// ASCII logical value path and original TreeSeqMap binding fold.
// GPL2+Classpath and Apache-2.0 source; publication held.
package scala21318treeseqmap
func sourceLatin1IndexOf(value,targ string,from int)int{
 first:=targ[0];max:=len(value)-len(targ)
 for i:=from;i<=max;i++{
  if value[i]!=first{for i++;i<=max&&value[i]!=first;i++{}}
  if i<=max{j:=i+1;end:=j+len(targ)-1;for k:=1;j<end&&value[j]==targ[k];{j++;k++};if j==end{return i}}
 };return -1
}
func sourceLatin1Replace(value,targ,repl string)(string,bool){
 // Selected original nonempty target, multi-char path; ASCII logical
 // coder witness supplied by caller. Bounded arithmetic errors held.
 if len(targ)<2||len(value)>1<<20||len(targ)>1<<20||len(repl)>1<<20{return "",false}
 for _,s:=range []string{value,targ,repl}{for i:=0;i<len(s);i++{if s[i]>=128{return "",false}}}
 if len(value)==0{return value,true};i:=sourceLatin1IndexOf(value,targ,0);if i<0{return value,true}
 pos:=make([]int32,16);p:=0;pos[0]=int32(i);i+=len(targ)
 for{
  j:=sourceLatin1IndexOf(value,targ,i);if j<=0{break};p++
  if p==len(pos){growth:=p>>1;if growth<1{growth=1};next:=make([]int32,p+growth);copy(next,pos);pos=next}
  pos[p]=int32(j);i=j+len(targ)
 }
 p++;resultLen:=int64(len(value))+int64(p)*int64(len(repl)-len(targ));if resultLen<0||resultLen>1<<20{return "",false};if resultLen==0{return "",true}
 result:=make([]byte,int(resultLen));from,to:=0,0
 for q:=0;q<p;q++{next:=int(pos[q]);for from<next{result[to]=value[from];to++;from++};from+=len(targ);for k:=0;k<len(repl);k++{result[to]=repl[k];to++}}
 for from<len(value){result[to]=value[from];to++;from++};return string(result),true
}
func SourceConfigParametricReplace(m *ConfigTreeSeqMap,input string,latin1 func(string)(bool,bool))(string,bool){
 if !m.valid()||latin1==nil{return "",false}
 // Original substitutions.foldLeft(line) actual fresh Tuple2 binding
 // iterator. Original String.replace(target.toString, replacement.toString)
 // selected nonempty multi-character target and actual coder demands.
 it:=m.Iterator();line:=input
 for it.HasNext(){
  pair:=it.Next();if !pair.valid(){return "",false};target,replacement:=pair.key.text,pair.value.text
  if len(target)<2{return "",false}
  a,k:=latin1(line);if !k{return "",false};b,k:=latin1(target);if !k{return "",false};c,k:=latin1(replacement);if !k||!a||!b||!c{return "",false}
  line,k=sourceLatin1Replace(line,target,replacement);if !k{return "",false}
 }
 return line,true
}
