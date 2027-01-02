// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original RefutePlugin.scala88–91 actual List.filterNot and contains.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceRefutePositionPairEqual(a,b *sourceRefutePositionPair)(bool,bool){
 if a==nil||b==nil{return false,false}
 if a==b{return true,true}
 same,known:=sourceRefuteNodeEqual(a.refute,b.refute,make(map[sourceParsedNodePair]bool));if !known||!same{return same,known}
 return sourceConsistencyPositionEqual(a.pos,b.pos)
}
func sourceRefuteErrorOccurrencesContain(list sourcewriterlist.List[*sourceRefutePositionPair],pair *sourceRefutePositionPair)(bool,bool){
 if !list.Known(){return false,false}
 // Scala List.contains stored head == query, ordered early stop.
 for rest:=list;!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){
   same,k:=sourceRefutePositionPairEqual(sourcewriterlist.Head(rest),pair);if !k||same{return same,k}
 }
 return false,true
}
func sourceRefuteMissingOccurrences(contained,reported sourcewriterlist.List[*sourceRefutePositionPair])(sourcewriterlist.List[*sourceRefutePositionPair],bool){
 if !contained.Known()||!reported.Known(){return sourcewriterlist.List[*sourceRefutePositionPair]{},false}
 // Original List.filterNot uses flipped filter common. Actual contains
 // demands no fresh Some and the passing suffix retains source cons.
 return sourcewriterlist.FilterQualified(contained,func(pair *sourceRefutePositionPair)(bool,bool){yes,k:=sourceRefuteErrorOccurrencesContain(reported,pair);return !yes,k})
}
