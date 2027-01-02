// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original FunctionRecorder.scala112–119,168–169. Selected empty
// recordings: actual independent TreeSeqMap.map result owners.
package silicon

import "gobra-direct/viper/deps/scala21318treeseqmap"

func sourceActualRecorderLocToSnap(x *ActualFunctionRecorder)(scala21318treeseqmap.SourceValueTreeSeqMap,bool){
 if !sourceActualRecorderKnown(x){return scala21318treeseqmap.SourceValueTreeSeqMap{},false}
 recordings:=x.sourceActualRecorder.locToSnaps
 return scala21318treeseqmap.SourceValueTreeSeqEmptyStrictMap(recordings)
}
func sourceActualRecorderFappToSnap(x *ActualFunctionRecorder)(scala21318treeseqmap.SourceValueTreeSeqMap,bool){
 if !sourceActualRecorderKnown(x){return scala21318treeseqmap.SourceValueTreeSeqMap{},false}
 recordings:=x.sourceActualRecorder.fappToSnaps
 return scala21318treeseqmap.SourceValueTreeSeqEmptyStrictMap(recordings)
}
