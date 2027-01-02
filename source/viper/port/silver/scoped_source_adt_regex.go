// Selected translation of OpenJDK 21+35 Pattern.BnM.optimize/match,
// BmpCharPropertyGreedy, Slice, LastNode, Matcher.find/search/group,
// and Scala 2.13.18 Regex.findFirstIn. OpenJDK GPL-2.0 with Classpath
// Exception and Scala Apache-2.0. Upstream license/publication held.
// Exact fixed AdtPlugin regex source graph only; general compile,
// JVM String/CharSequence/array backing and error paths held.
package silver
import("unicode/utf16";"unicode/utf8";"gobra-direct/viper/deps/sourceoption")
type sourceAdtRegexPattern struct{
 prefix,suffix []int
 lastOcc,optoSft []int
 cmin int
}
// Original Pattern.compile builds Slice("import"), ASCII_SPACE class
// greedy +, Slice("<adt/derives.vpr>"), LastNode; BnM.optimize only
// the selected leading case-sensitive BMP slice. The original full
// recursive-descent compiler for other regexes remains unavailable.
func sourceCompileAdtRegex(pattern string)(*sourceAdtRegexPattern,bool){
 if pattern!="import[\\s]+<adt\\/derives\\.vpr>"{return nil,false}
 prefix:=[]int{'i','m','p','o','r','t'}
 suffix:=[]int{'<','a','d','t','/','d','e','r','i','v','e','s','.','v','p','r','>'}
 length:=len(prefix)
 lastOcc:=make([]int,128)
 optoSft:=make([]int,length)
 for i:=0;i<length;i++{lastOcc[prefix[i]&0x7f]=i+1}
 NEXT:for i:=length;i>0;i--{
  j:=length-1
  for ;j>=i;j--{
   if prefix[j]==prefix[j-i]{optoSft[j-1]=i}else{continue NEXT}
  }
  for j>0{j--;optoSft[j]=i}
 }
 optoSft[length-1]=1
 return &sourceAdtRegexPattern{prefix,suffix,lastOcc,optoSft,1},true
}
type sourceAdtRegexMatcher struct{
 parent *sourceAdtRegexPattern
 text []uint16
 first,last,oldLast,from,to,lastAppendPosition,modCount int
 groups,locals []int
 localsPos []any
 hitEnd,requireEnd bool
 acceptMode int
}
func sourceNewAdtRegexMatcher(p *sourceAdtRegexPattern,text []uint16)*sourceAdtRegexMatcher{
 m:=&sourceAdtRegexMatcher{parent:p,text:text,groups:make([]int,20),locals:make([]int,0),localsPos:make([]any,0)}
 // Original Matcher.reset for selected no captures/closure locals.
 m.first=-1;m.last=0;m.oldLast=-1
 for i:=range m.groups{m.groups[i]=-1}
 for i:=range m.locals{m.locals[i]=-1}
 m.lastAppendPosition=0;m.from=0;m.to=len(m.text);m.modCount++
 return m
}
func sourceAdtRegexASCIISpace(ch uint16)bool{
 // Actual CharPredicates.ASCII_SPACE: ch<128 && ASCII.isSpace(ch)
 // Selected SPACE table entries are HT/LF/VT/FF/CR and space.
 return ch<128&&(ch==0x20||ch>=0x09&&ch<=0x0d)
}
func sourceAdtRegexLast(m *sourceAdtRegexMatcher,i int)bool{
 // Actual Matcher.NOANCHOR selected find (ENDANCHOR not used).
 if m.acceptMode==1&&i!=m.to{return false}
 m.last=i;m.groups[0]=m.first;m.groups[1]=m.last;return true
}
func sourceAdtRegexSlice(m *sourceAdtRegexMatcher,i int)bool{
 buf:=m.parent.suffix
 for j:=0;j<len(buf);j++{
  if i+j>=m.to{m.hitEnd=true;return false}
  if buf[j]!=int(m.text[i+j]){return false}
 }
 return sourceAdtRegexLast(m,i+len(buf))
}
func sourceAdtRegexWhitespace(m *sourceAdtRegexMatcher,i int)bool{
 // Original selected BmpCharPropertyGreedy.match, cmin=1.
 n:=0;to:=m.to
 for i<to&&sourceAdtRegexASCIISpace(m.text[i]){i++;n++}
 if i>=to{m.hitEnd=true}
 for n>=m.parent.cmin{
  if sourceAdtRegexSlice(m,i){return true}
  i--;n--
 }
 return false
}
func sourceAdtRegexBnM(m *sourceAdtRegexMatcher,i int)bool{
 p:=m.parent;src:=p.prefix;length:=len(src);last:=m.to-length
 NEXT:for i<=last{
  for j:=length-1;j>=0;j--{
   ch:=int(m.text[i+j])
   if ch!=src[j]{
    bad:=j+1-p.lastOcc[ch&0x7f];good:=p.optoSft[j]
    if good>bad{bad=good};i+=bad
    continue NEXT
   }
  }
  m.first=i
  if sourceAdtRegexWhitespace(m,i+length){
   m.first=i;m.groups[0]=m.first;m.groups[1]=m.last
   return true
  }
  i++
 }
 m.hitEnd=true
 return false
}
func sourceAdtRegexFind(m *sourceAdtRegexMatcher)bool{
 i:=m.last;if i==m.first{i++};if i<m.from{i=m.from}
 if i>m.to{for j:=range m.groups{m.groups[j]=-1};return false}
 // Original Matcher.search selected initial match.
 m.hitEnd=false;m.requireEnd=false
 if i<0{i=0};m.first=i;if m.oldLast<0{m.oldLast=i}
 for j:=range m.groups{m.groups[j]=-1}
 m.acceptMode=0
 found:=sourceAdtRegexBnM(m,i)
 if !found{m.first=-1}
 m.oldLast=m.last;m.modCount++
 return found
}
func sourceAdtRegexFindFirst(pattern,input string)(sourceoption.Option[string],bool){
 var no sourceoption.Option[string]
 // Original StringOps.r creates fresh Regex, eager Pattern.compile,
 // then findFirstIn creates actual fresh matcher and invokes find.
 p,known:=sourceCompileAdtRegex(pattern);if !known||!utf8.ValidString(input){return no,false}
 units:=utf16.Encode([]rune(input));if len(units)>1<<20{return no,false}
 matcher:=sourceNewAdtRegexMatcher(p,units)
 if !sourceAdtRegexFind(matcher){return sourceoption.None[string](),true}
 // Original group(0), checked actual successful groups and String
 // subSequence(...).toString. Selected matched content cannot
 // contain non-ASCII; physical String identity remains held.
 start,end:=matcher.groups[0],matcher.groups[1]
 if start<0||end<start||end>len(units){return no,false}
 return sourceoption.Some(string(utf16.Decode(units[start:end]))),true
}
