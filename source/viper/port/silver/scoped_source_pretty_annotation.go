// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Ast.scala344–353 and PrettyPrinter.scala761–771 actual selected
// AnnotationInfo unique search, Map1 non-pair map, source docs.
package silver
import(
    "unicode/utf8"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
func sourcePrettyUniqueAnnotation(info Info,active map[*ConsInfo]bool)(sourceoption.Option[*AnnotationInfo],bool){
    no:=sourceoption.None[*AnnotationInfo]()
    if !sourceAnnotationInfoAdmitted(info){return no,false}
    // Original ClassTag match before ConsInfo destructor.
    if ai,ok:=info.(*AnnotationInfo);ok{return sourceoption.Some(ai),true}
    if c,ok:=info.(*ConsInfo);ok{
        if active[c]{return no,false}
        active[c]=true;defer delete(active,c)
        head,known:=sourcePrettyUniqueAnnotation(c.head,active);if !known{return no,false}
        if head.IsDefined(){return sourceoption.Some(head.Get()),true}
        return sourcePrettyUniqueAnnotation(c.tail,active)
    }
    return no,true
}
type sourcePrettyAnnotationPair struct{key string;values SourceAnnotationValuesVector;nilValues *sourceCommentList}
func sourcePrettyShowAnnotation(n Infoed,breakLines bool)(sourceoption.Option[*sourcePrettyDoc],bool){
    no:=sourceoption.None[*sourcePrettyDoc]()
    if n==nil{return no,true}
    opt,known:=sourcePrettyUniqueAnnotation(n.Info(),make(map[*ConsInfo]bool));if !known{return no,false}
    if opt.IsEmpty(){return no,true}
    ai:=opt.Get()
    key,values,nilValues,known:=ai.sourceMap1Entry();if !known{return no,false}
    // Actual Map1.nonEmpty guard and fresh iterator input Tuple2.
    pair:=&sourcePrettyAnnotationPair{key,values,nilValues}
    prefix:=sourcePrettyConcat(sourcePrettyChar('@'),sourcePrettyText(pair.key))
    var valueDocs SourceDomainSeq[*sourcePrettyDoc]
    if pair.nilValues!=nil{
        // Original canonical Nil.map, no element callback.
        valueDocs=SourceDomainSeqList(sourcewriterlist.Nil[*sourcePrettyDoc]())
    }else{
        // Actual source backend Vector.map callback before separator.
        size:=pair.values.Len()
        mapped:=make([]*sourcePrettyDoc,0,size)
        for i:=0;i<size;i++{
            v,k:=pair.values.SourceBackendAnnotationValueAt(i);if !k||!utf8.ValidString(v){return no,false}
            mapped=append(mapped,sourcePrettyText("\""+v+"\""))
        }
        result,k:=sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[*sourcePrettyDoc](),mapped);if !k{return no,false}
        valueDocs=SourceDomainSeqVector(result)
    }
    inside,known:=sourcePrettySSep(valueDocs,sourcePrettyText(", "));if !known{return no,false}
    doc:=sourcePrettyConcat(prefix,sourcePrettyParens(inside))
    // Map.map to non-pair result uses immutable Iterable/List factory,
    // direct .toSeq retains the actual mapped List.
    docs:=sourcewriterlist.Literal(doc)
    var sep *sourcePrettyDoc
    if breakLines{sep=sourcePrettyLine(" ")}else{sep=sourcePrettySpace()}
    result,known:=sourcePrettySSep(SourceDomainSeqList(docs),sep);if !known{return no,false}
    return sourceoption.Some(result),true
}
