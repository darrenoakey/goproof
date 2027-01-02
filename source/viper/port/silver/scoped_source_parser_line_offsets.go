// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// FastParser.scala990–1008 and Scala 2.13.18 StringOps linesSeparated,
// initial Array[Int] lengths -> in-place offset prefix, success implicit
// copyArrayToImmutableIndexedSeq then actual fresh ArraySeq.ofInt.
package silver
import("unicode/utf8";"unicode/utf16";"gobra-direct/viper/deps/sourcewriterlist")
type sourceParserLineOffsetArray struct{
 self *sourceParserLineOffsetArray
 values []int32
 native []int
}
type sourceParserLineString struct{units []uint16}
type sourceParserLineIterator struct{input *sourceParserLineString;index int}
func(i *sourceParserLineIterator)hasNext()bool{return i.index<len(i.input.units)}
func(i *sourceParserLineIterator)next()(*sourceParserLineString,bool){
 if !i.hasNext(){return nil,false}
 start:=i.index
 for i.hasNext()&&i.input.units[i.index]!=13&&i.input.units[i.index]!=10{i.index++}
 if i.hasNext(){
  c:=i.input.units[i.index];i.index++
  if i.hasNext()&&c==13&&i.input.units[i.index]==10{i.index++}
 }
 // Original substring includes separators, full-range String.substring
 // retains same String owner. Physical substring backing held.
 if start==0&&i.index==len(i.input.units){return i.input,true}
 return &sourceParserLineString{units:i.input.units[start:i.index]},true
}
func sourceNewParserLineOffsets(s string)(*sourceParserLineOffsetArray,bool){
 if !utf8.ValidString(s)||len(s)>1<<26{return nil,false}
 lines:=&sourceParserLineIterator{input:&sourceParserLineString{units:utf16.Encode([]rune(s))}}
 // Original mapped iterator toArray consumes all line lengths before
 // independent offset loop. Physical ArrayBuilder backing held.
 values:=make([]int32,0)
 for lines.hasNext(){line,known:=lines.next();if !known{return nil,false};values=append(values,int32(len(line.units)))}
 offset:=int32(0)
 for i:=0;i<len(values);i++{lineLength:=values[i];values[i]=offset;offset+=lineLength}
 native:=make([]int,len(values));for i,v:=range values{native[i]=int(v)}
 x:=&sourceParserLineOffsetArray{values:values,native:native};x.self=x
 return x,true
}
type sourceProgramOffsets struct{
 self *sourceProgramOffsets
 list sourcewriterlist.List[int32]
 array []int32
 native []int
}
var sourceCanonicalProgramOffsetNil=func()*sourceProgramOffsets{
 x:=&sourceProgramOffsets{list:sourcewriterlist.Nil[int32]()};x.self=x;return x
}()
func sourceProgramOffsetsMatch(x *sourceProgramOffsets,native []int)bool{
 if x==nil||x.self!=x{return false}
 if x.list.Known(){return x==sourceCanonicalProgramOffsetNil&&x.list.IsEmpty()&&x.array==nil&&native==nil}
 if x.array==nil||x.native==nil||native==nil||len(native)!=len(x.array)||len(x.native)!=len(native){return false}
 if len(native)>0&&&native[0]!=&x.native[0]{return false}
 for i,v:=range x.array{if native[i]!=int(v)||x.native[i]!=native[i]{return false}}
 return true
}
func sourceSetParserProgramOffsets(b *FastParserBase,p *PProgram)bool{
 if b==nil||!b.sourceParserMode||b.sourceLineOffsets==nil{return false}
 a:=b.sourceLineOffsets;if a.self!=a||len(a.native)!=len(a.values)||len(b.line_offset_)!=len(a.values){return false}
 if len(a.native)>0&&&b.line_offset_[0]!=&a.native[0]{return false}
 for i,v:=range a.values{if a.native[i]!=int(v)||b.line_offset_[i]!=int(v){return false}}
 owner,known:=sourcePProgramFields(p);if !known{return false}
 // Original implicit ArrayOps.toIndexedSeq: actual fresh copied array
 // before ArraySeq.unsafeWrapArray -> specialized fresh ofInt owner.
 array:=make([]int32,len(a.values));copy(array,a.values)
 native:=make([]int,len(array));for i,v:=range array{native[i]=int(v)}
 out:=&sourceProgramOffsets{array:array,native:native};out.self=out
 owner.sourceOffsets=out;p.offsets=native
 return sourceProgramOffsetsMatch(out,p.offsets)
}
