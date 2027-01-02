// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// TermToSMTLib2Converter.scala182/421 original selected And extractor,
// expanded retained List terms and renderNAryOp.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
func sourceSMTRenderAndList(x *TermToSMTLib2Converter,t *And,w *sourceSMTSelectedTermRenderEffects)(*silver.SourcePrettyDoc,bool){
 if !w.known(x)||!sourceAndKnown(t)||w.andExtractor==nil||!w.andExtractor(t){return nil,false}
 // Original extractor's retained Seq, expanded as varargs without
 // a new singleton ArraySeq. Fresh original Some occurrence qualified.
 terms:=t.sourceAnd.members.terms
 head,k:=sourceSMTDocText("and");if !k{return nil,false}
 indent:=x.sourceSMT.indent
 line,k:=silver.ScopedSourcePrettyLine();if !k{return nil,false}
 // Original complete strict terms.map(render) before immutable.Seq
 // factory conversion and independent line separator.
 docs,k:=sourcewriterlist.MapQualified(terms,func(term Term)(*silver.SourcePrettyDoc,bool){return sourceSMTRenderSelectedTerm(x,term,w)});if !k||!w.seqModule(){return nil,false}
 rest,k:=silver.ScopedSourcePrettySSepLine(docs);if !k{return nil,false}
 body,k:=silver.ScopedSourcePrettyConcat(line,rest);if !k{return nil,false}
 body,k=silver.ScopedSourcePrettyGroup(body);if !k{return nil,false}
 body,k=silver.ScopedSourcePrettyNest(indent,body);if !k{return nil,false}
 doc,k:=silver.ScopedSourcePrettyConcat(head,body);if !k{return nil,false}
 return silver.ScopedSourcePrettyParens(doc)
}
