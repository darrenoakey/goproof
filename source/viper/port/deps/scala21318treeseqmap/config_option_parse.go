// Selected Silicon Config.scala smtlibOptionsConverter string arm,
// Scala2.13.18 and OpenJDK21 original logical arrays/strings.
// Original MPL-2.0, Apache-2.0 and GPL2+Classpath sources; publication held.
package scala21318treeseqmap
import("strings";"gobra-direct/viper/deps/sourceoption")
type sourceConfigLogicalArray struct{values []string;occurrences []sourceString;splitOccurred bool}
func sourceConfigCharSplit(s string,delimiter byte)(*sourceConfigLogicalArray,bool){
 if delimiter!=' '&&delimiter!='='{return nil,false}
 if len(s)>1<<20{return nil,false};for i:=0;i<len(s);i++{if s[i]>=128{return nil,false}}
 // Original StringOps.split(Char) -> String.split(regex,0), selected
 // single nonmeta ASCII fast path; independent substring per match.
 var parts []string;var occurrences []sourceString;off:=0
 for{
  index:=strings.IndexByte(s[off:],delimiter);if index<0{break};next:=off+index
  part:=properSubstring(s[off:next]);parts=append(parts,part.text);occurrences=append(occurrences,part);off=next+1
 }
 if off==0{return &sourceConfigLogicalArray{values:[]string{s}},true}
 last:=properSubstring(s[off:]);parts=append(parts,last.text);occurrences=append(occurrences,last);size:=len(parts)
 for size>0&&parts[size-1]==""{size--}
 // Fresh result array after original temporary list and trailing trim.
 values:=make([]string,size);copy(values,parts[:size]);refs:=make([]sourceString,size);copy(refs,occurrences[:size]);return &sourceConfigLogicalArray{values:values,occurrences:refs,splitOccurred:true},true
}
func sourceConfigTrimASCII(s string)string{a,b:=0,len(s);for a<b&&s[a]<=0x20{a++};for a<b&&s[b-1]<=0x20{b--};return s[a:b]}
func SourceConfigParseOptionString(s string)(mapping *ConfigTreeSeqMap,diagnostic string,success,known bool){
 split,k:=sourceConfigCharSplit(s,' ');if !k{return nil,"",false,false}
 // Original strict complete reference-array map then independent filter
 // then complete array map of second split before flatMap starts.
 trimmed:=make([]string,len(split.values));for i,v:=range split.values{trimmed[i]=sourceConfigTrimASCII(v)}
 filtered:=make([]string,0);for _,v:=range trimmed{if v!=""{filtered=append(filtered,v)}}
 separated:=make([]*sourceConfigLogicalArray,len(filtered));for i,v:=range filtered{a,k:=sourceConfigCharSplit(v,'=');if !k{return nil,"",false,false};separated[i]=a}
 pairs:=make([]*ConfigPair,0)
 for _,a:=range separated{
  if len(a.values)!=2{return nil,"unexpected arguments '"+strings.Join(a.values,", ")+"'",false,true}
  if !a.splitOccurred||len(a.occurrences)!=2||!a.occurrences[0].valid()||!a.occurrences[1].valid(){return nil,"",false,false}
  // Exactly two elements from a delimiter split are actual proper
  // substrings (empty uses canonical String), never inferred identities
  // of a no-match receiver. Fresh tuple then fresh Some callback.
  pair:=&ConfigPair{key:a.occurrences[0],value:a.occurrences[1]};pair.owner=pair
  some:=sourceoption.Some(pair);pairs=append(pairs,some.Get())
 }
 // Original toMap = Map.empty ++ it, across actual selected pair array
 // iterator; physical ArrayBuilder, ClassTag/wrapper and backing held.
 result:=EmptyConfigMap().ConcatPairs(pairs);return result,"",true,true
}
