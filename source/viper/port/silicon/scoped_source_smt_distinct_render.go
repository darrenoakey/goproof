// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original TermToSMTLib2Converter.render(Distinct(symbols)).
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scalachamp")
func sourceSMTRenderSelectedDistinct(x *TermToSMTLib2Converter,t *Distinct,w *sourceSMTSelectedTermRenderEffects)(*silver.SourcePrettyDoc,bool){
    if !w.known(x)||!sourceDistinctKnown(t){return nil,false}
    o:=t.sourceDistinct
    if !sourceSelectedFactoryModule(DistinctObj,o.authority.terms.factories){return nil,false}
    symbols:=sourceoption.Some(o.set).Get()
    // Original text("distinct") before symbols.toSeq actual immutable
    // List.from. Complete source Set iteration before separate id map.
    head,k:=sourceSMTDocText("distinct");if !k{return nil,false}
    it,k:=scalachamp.NewSourceSetIterator(symbols.value);if !k{return nil,false}
    list,k:=sourcewriterlist.FromIteratorQualified(func()(*DomainFun,bool,bool){
        more,k:=it.HasNext();if !k||!more{return nil,false,k};f,k:=it.Next();return f,k,k
    });if !k{return nil,false}
    docs,k:=sourcewriterlist.MapQualified(list,func(f *DomainFun)(*silver.SourcePrettyDoc,bool){
        if !sourceDomainFunKeyKnown(f){return nil,false};name,k:=sourceSMTRenderIdentifier(x,f.Id(),true);if !k{return nil,false};return sourceSMTDocText(name)
    });if !k{return nil,false}
    joined,k:=silver.ScopedSourcePrettySSepSpace(docs);if !k{return nil,false}
    doc,k:=silver.ScopedSourcePrettySpaced(head,joined);if !k{return nil,false};return silver.ScopedSourcePrettyParens(doc)
}
