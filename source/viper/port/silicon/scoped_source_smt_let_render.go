// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// TermToSMTLib2Converter.scala391–393 actual selected Let extractor,
// retained singleton typed TreeSeqMap and complete bindings.toSeq map.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")
func sourceSMTRenderLet(x *TermToSMTLib2Converter,t *Let,w *sourceSMTSelectedTermRenderEffects)(*silver.SourcePrettyDoc,bool){
 if !w.known(x)||!sourceLetKnown(t)||w.letExtractor==nil||!w.letExtractor(t){return nil,false}
 m:=t.sourceLet.members
 // Original bindings.toSeq via immutable.Seq.from, selected known-size
 // positive TreeSeqMap actual binding iterator -> fresh List.
 if !w.seqModule(){return nil,false}
 it,k:=m.bindings.Iterator();if !k{return nil,false}
 pairs,k:=sourcewriterlist.FromIteratorQualified(func()(*scala21318treeseqmap.SourceTypedTreeSeqPair[*Var,Term],bool,bool){
  more,k:=it.HasNext();if !k||!more{return nil,false,k};pair,k:=it.Next();return pair,true,k
 });if !k{return nil,false}
 // Original complete List map with key render then value render,
 // immediate spaced/parens per actual binding before next callback.
 docs,k:=sourcewriterlist.MapQualified(pairs,func(p *scala21318treeseqmap.SourceTypedTreeSeqPair[*Var,Term])(*silver.SourcePrettyDoc,bool){
  if p==nil{return nil,false}
  key,k:=sourceSMTRenderSelectedTerm(x,p.Key,w);if !k{return nil,false}
  value,k:=sourceSMTRenderSelectedTerm(x,p.Value,w);if !k{return nil,false}
  doc,k:=silver.ScopedSourcePrettySpaced(key,value);if !k{return nil,false};return silver.ScopedSourcePrettyParens(doc)
 });if !k||!w.seqModule(){return nil,false}
 bindings,k:=silver.ScopedSourcePrettySSepSpace(docs);if !k{return nil,false}
 // Original text("let") only after independently completed bindings,
 // then parens and space concat, actual body render last.
 head,k:=sourceSMTDocText("let");if !k{return nil,false}
 inner,k:=silver.ScopedSourcePrettyParens(bindings);if !k{return nil,false}
 prefix,k:=silver.ScopedSourcePrettySpaced(head,inner);if !k{return nil,false}
 body,k:=sourceSMTRenderSelectedTerm(x,m.body,w);if !k{return nil,false}
 doc,k:=silver.ScopedSourcePrettySpaced(prefix,body);if !k{return nil,false};return silver.ScopedSourcePrettyParens(doc)
}
