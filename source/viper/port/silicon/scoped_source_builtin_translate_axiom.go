// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2019 ETH Zurich.
// Original BuiltinDomainsContributor.translateAxiom selected domain
// name and actual DefaultDomainsTranslator invocation.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/silver";"strings")
func sourceBuiltinAxiomDomainName(x BuiltinDomainsContributor,d *silver.DomainType,w *sourceBuiltinAwareEffects)(string,bool){
    if !sourceBuiltinConcreteKnown(x)||!silver.ScopedSourceBuiltinTypeKnown(d)||!w.known(){return "",false}
    // Original f interpolation arguments: domainName first, then
    // full values.map (each independent symbolConverter receiver).
    name:=d.DomainName()
    m,k:=silver.ScopedSourceBuiltinDomainTypeValues(d);if !k{return "",false}
    var mapped sourcewriterlist.List[Sort]
    if m.Len()==0{mapped=sourcewriterlist.Nil[Sort]()}else{
        it,k:=scalachamp.NewSourceMapValueIterator(m);if !k{return "",false}
        mapped,k=sourcewriterlist.FromIteratorQualified(func()(Sort,bool,bool){
            more,k:=it.HasNext();if !k||!more{return nil,false,k}
            typ,k:=it.Next();if !k{return nil,false,false}
            converter,k:=sourceBuiltinSymbolConverter(x,w);if !k{return nil,false,false}
            sort,k:=sourceBuiltinAwareToSort(converter,typ);return sort,k,k
        });if !k{return "",false}
    }
    // Original independent inner mkString(","): Nil fast path or
    // fresh builder then persistent actual List iterator and String.
    part:=""
    if !mapped.IsEmpty(){
        var builder strings.Builder
        it,k:=sourcewriterlist.NewSourceListIterator(mapped);if !k{return "",false}
        more,k:=it.HasNext();if !k||!more{return "",false}
        v,k:=it.Next();if !k{return "",false};text,k:=sourceSortString(v);if !k{return "",false};builder.WriteString(text)
        for{more,k:=it.HasNext();if !k{return "",false};if !more{break};builder.WriteString(",");v,k:=it.Next();if !k{return "",false};text,k:=sourceSortString(v);if !k{return "",false};builder.WriteString(text)}
        part=builder.String()
    }
    return name+"["+part+"]",true
}
func sourceBuiltinTranslateAxiom(x BuiltinDomainsContributor,ax silver.DomainAxiom,d *silver.DomainType,w *sourceBuiltinAwareEffects,transform func(Term,string)(Term,bool))(Term,bool){
    if !sourceBuiltinConcreteKnown(x)||!silver.ScopedSourceBuiltinDomainAxiomKnown(ax)||transform==nil{return nil,false}
    name,k:=sourceBuiltinAxiomDomainName(x,d,w);if !k{return nil,false}
    // Actual domainTranslator receiver before ax and source stable
    // eta closure; symbolConverter getter evaluated per call of toSort.
    o,_,_,_:=sourceBuiltinConcreteFields(x)
    translator,k:=o.translator.(*DefaultDomainsTranslator);if !k||!sourceDomainsTranslatorKnown(translator){return nil,false}
    toSort:=func(t silver.Type)(Sort,bool){c,k:=sourceBuiltinSymbolConverter(x,w);if !k{return nil,false};return sourceBuiltinAwareToSort(c,t)}
    term,k:=sourceDomainsTranslateAxiom(translator,ax,toSort,true);if !k{return nil,false}
    // Original Term.transform explicit recursive=true and selected
    // q.name/Equals PF lower; actual qualified callback mandatory.
    return transform(term,name)
}
