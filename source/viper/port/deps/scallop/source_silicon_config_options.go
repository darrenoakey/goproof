// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Silicon Config.scala49–73 anonymous ValueConverter, using
// the original Scallop4.0.4 ValueConverter trait cache and ArgType.
package scallop
import("gobra-direct/viper/deps/scala21318treeseqmap";"gobra-direct/viper/deps/sourceoption")
func SourceSiliconConfigOptionsConverter()(*SourceScallopConverter[*scala21318treeseqmap.ConfigTreeSeqMap],bool){
 type M=*scala21318treeseqmap.ConfigTreeSeqMap
 // Original eager anonymous ValueConverter trait cache before LIST val.
 return newSourceScallopConverter[M](sourceScallopManyArgType,func(s sourceScallopCallList)(*sourceScallopParseResult[M],bool){
  if !s.Known(){return nil,false}
  // Original first tuple and exactly singleton args and outer List.
  if !s.IsEmpty(){
   call:=s.Head();if !call.known(){return nil,false}
   if !call.args.IsEmpty(){
    text:=call.args.Head();argTail:=call.args.DropOne()
    if argTail.IsEmpty()&&s.DropOne().IsEmpty(){
     result,msg,success,k:=scala21318treeseqmap.SourceConfigParseOptionString(text);if !k{return nil,false}
     if !success{return sourceScallopLeft[M](msg),true}
     return sourceScallopRight(sourceoption.Some[M](result)),true
    }
   }
   return sourceScallopLeft[M]("unexpected arguments"),true
  }
  return sourceScallopRight(sourceoption.None[M]()),true
 })
}
