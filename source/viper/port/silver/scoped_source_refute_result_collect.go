// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original RefutePlugin.scala84–86 Node.collect and Ast.scala68–76.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceRefutePositionPair struct{refute *Refute;pos Position}
func sourceRefutesContainedInNode(n Node)(sourcewriterlist.List[*sourceRefutePositionPair],bool){
 var no sourcewriterlist.List[*sourceRefutePositionPair]
 // Original Iterable.collect constructs View.Collect then actual
 // source Node.iterator: full preorder Queue before the PF first demand.
 iterator,k:=sourceProgramIterator(n);if !k{return no,false}
 return sourcewriterlist.FromIteratorQualified(func()(*sourceRefutePositionPair,bool,bool){
   for{
     next,more,k:=iterator.next();if !k||!more{return nil,more,k}
     info,k:=sourceNodeWithRefuteInfo(next);if !k{return nil,false,false}
     if info.IsEmpty(){continue}
     o,k:=sourceRefuteInfoFields(info.Get());if !k{return nil,false,false}
     r:=o.refute
     // Original RefuteInfo(r) extractor then fresh Tuple2(r,r.pos).
     return &sourceRefutePositionPair{r,r.Pos()},true,true
   }
 })
}
