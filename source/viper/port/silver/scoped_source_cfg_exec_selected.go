// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Selected actual CFG graph entry and empty outEdges receiver.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func ScopedSourceCfgEntry(x *SilverCfg)(SilverBlock,bool){if !sourceSilverCfgKnown(x){return nil,false};return x.sourceCfg.entry,true}
func ScopedSourceCfgExecEmptyOutEdges(x *SilverCfg,b SilverBlock,seqEmpty func()bool)(sourcewriterlist.List[SilverEdge],bool){
 if !sourceSilverCfgKnown(x){return sourcewriterlist.List[SilverEdge]{},false}
 return sourceCfgEmptyOutEdges(x,b,x.sourceCfg.w,seqEmpty)
}

func ScopedSourceCfgLocalDeclStmtKnown(x *LocalVarDeclStmt)bool{return sourceCfgDeclStmtKnown(x)}
