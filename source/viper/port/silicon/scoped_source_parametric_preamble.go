// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original SMTLib2PreambleReader read/emitParametricPreamble.
package silicon
import("gobra-direct/viper/deps/scala21318treeseqmap";"gobra-direct/viper/deps/sourcewriterlist")
func sourcePreambleReadParametric(r *SMTLib2PreambleReader,resource string,substitutions *scala21318treeseqmap.ConfigTreeSeqMap,latin1 func(string)(bool,bool))(sourcewriterlist.List[string],bool){
 if r==nil{return sourcewriterlist.List[string]{},false}
 // Complete actual readPreamble before strict original List.map;
 // each callback independently folds actual retained substitution map.
 lines,k:=sourcePreambleRead(r,resource,r.sourcePreamble);if !k{return sourcewriterlist.List[string]{},false}
 return sourcewriterlist.MapQualified(lines,func(line string)(string,bool){return scala21318treeseqmap.SourceConfigParametricReplace(substitutions,line,latin1)})
}
func sourcePreambleEmitParametric(r *SMTLib2PreambleReader,resource string,substitutions *scala21318treeseqmap.ConfigTreeSeqMap,sink AllProvers,latin1 func(string)(bool,bool),w *sourceStaticPreambleEffects)bool{
 lines,k:=sourcePreambleReadParametric(r,resource,substitutions,latin1);if !k{return false}
 return sourcePreambleEmit(r,lines,sink,false,w)
}
