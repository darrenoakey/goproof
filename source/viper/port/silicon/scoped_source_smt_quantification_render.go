// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original TermToSMTLib2Converter selected actual nonempty Forall.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
func sourceSMTRenderSelectedQuantification(x *TermToSMTLib2Converter,q *Quantification,w *sourceSMTSelectedTermRenderEffects)(*silver.SourcePrettyDoc,bool){
    if !w.known(x)||!sourceQuantificationKnown(q){return nil,false}
    owner:=q.sourceQuantification
    // Original actual Quantification extractor fresh Some then
    // primary members (wildcard isGlobal unneeded).
    if _,k:=sourceQuantificationModule(owner.effects.module);!k{return nil,false}
    m:=sourceoption.Some(owner.members).Get()
    body,k:=sourceSMTRenderSelectedTerm(x,m.body,w);if !k{return nil,false}
    if m.vars.IsEmpty(){return nil,false} // original warning render of full term held
    args,k:=sourcewriterlist.MapQualified(m.vars,func(v *Var)(*silver.SourcePrettyDoc,bool){
        id,k:=sourceSMTRenderIdentifier(x,v.Id(),true);if !k{return nil,false}
        name,k:=sourceSMTDocText(id);if !k{return nil,false};sort,k:=sourceSMTDoRenderSort(x,v.Sort(),false,x.sourceSMT.sortRender);if !k{return nil,false}
        doc,k:=silver.ScopedSourcePrettySpaced(name,sort);if !k{return nil,false};return silver.ScopedSourcePrettyParens(doc)
    });if !k{return nil,false}
    vars,k:=silver.ScopedSourcePrettySSepSpace(args);if !k{return nil,false}
    forall,k:=sourceForallModule(owner.effects.forall);if !k||forall!=m.q{return nil,false}
    quant,k:=sourceSMTDocText("forall");if !k{return nil,false}
    triggered,k:=sourcewriterlist.CollectQualified(m.triggers,func(t *Trigger)(*silver.SourcePrettyDoc,bool,bool){
        if !sourceTriggerKnown(t){return nil,false,false}
        if t.sourceTrigger.p.IsEmpty(){return nil,false,true}
        docs,k:=sourcewriterlist.MapQualified(t.sourceTrigger.p,func(term Term)(*silver.SourcePrettyDoc,bool){return sourceSMTRenderSelectedTerm(x,term,w)});if !k{return nil,false,false}
        d,k:=silver.ScopedSourcePrettySSepSpace(docs);return d,k,k
    });if !k{return nil,false}
    var triggers *silver.SourcePrettyDoc
    if triggered.IsEmpty(){triggers,k=silver.ScopedSourcePrettyNil()}else{
        ds,k:=sourcewriterlist.MapQualified(triggered,func(d *silver.SourcePrettyDoc)(*silver.SourcePrettyDoc,bool){
            label,k:=sourceSMTDocText(":pattern");if !k{return nil,false};p,k:=silver.ScopedSourcePrettyParens(d);if !k{return nil,false};return silver.ScopedSourcePrettySpaced(label,p)
        });if !k{return nil,false}
        triggers,k=silver.ScopedSourcePrettySSepLine(ds);if !k{return nil,false}
    };if !k{return nil,false}
    var qid *silver.SourcePrettyDoc
    if m.name==""{qid,k=silver.ScopedSourcePrettyNil()}else{qid,k=sourceSMTDocText(":qid |"+m.name+"|")};if !k{return nil,false}
    if !m.weight.IsEmpty(){return nil,false}
    weight,k:=silver.ScopedSourcePrettyNil();if !k{return nil,false}
    // Original independent name/triggers empty guard before constructing
    // left docQuant <+> parens(docVars), then selected annotation RHS.
    bare:=m.name==""&&m.triggers.IsEmpty()
    vars,k=silver.ScopedSourcePrettyParens(vars);if !k{return nil,false};head,k:=silver.ScopedSourcePrettySpaced(quant,vars);if !k{return nil,false}
    var annotation *silver.SourcePrettyDoc
    if !bare{annotation,k=sourceSMTDocText("!");if !k{return nil,false}}
    indent:=x.sourceSMT.indent
    line,k:=silver.ScopedSourcePrettyLine();if !k{return nil,false};tail,k:=silver.ScopedSourcePrettyConcat(line,body);if !k{return nil,false}
    if !bare{
        line,k=silver.ScopedSourcePrettyLine();if !k{return nil,false};tail,k=silver.ScopedSourcePrettyConcat(tail,line);if !k{return nil,false};tail,k=silver.ScopedSourcePrettyConcat(tail,triggers);if !k{return nil,false}
        line,k=silver.ScopedSourcePrettyLine();if !k{return nil,false};tail,k=silver.ScopedSourcePrettyConcat(tail,line);if !k{return nil,false};tail,k=silver.ScopedSourcePrettyConcat(tail,qid);if !k{return nil,false}
    }
    tail,k=silver.ScopedSourcePrettyConcat(tail,weight);if !k{return nil,false};tail,k=silver.ScopedSourcePrettyNest(indent,tail);if !k{return nil,false}
    if !bare{tail,k=silver.ScopedSourcePrettyConcat(annotation,tail);if !k{return nil,false};tail,k=silver.ScopedSourcePrettyParens(tail);if !k{return nil,false}}
    head,k=silver.ScopedSourcePrettySpaced(head,tail);if !k{return nil,false};return silver.ScopedSourcePrettyParens(head)
}
