// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// PrettyPrinter.scala488/602–606/802–810 source Trigger, vars,
// selected retained library quantifier receiver families and body.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
func sourcePrettyMapSeq[A any](v SourceDomainSeq[A],f func(A)(*sourcePrettyDoc,bool))(SourceDomainSeq[*sourcePrettyDoc],bool){
    var no SourceDomainSeq[*sourcePrettyDoc]
    if !v.known(){return no,false}
    if v.list.Known(){out,k:=sourcewriterlist.MapQualified(v.list,f);return SourceDomainSeqList(out),k}
    out,k:=sourcewritervec.Map(v.vector,f);return SourceDomainSeqVector(out),k
}
func sourcePrettyShowVar(v *LocalVarDecl)(*sourcePrettyDoc,bool){
    if v==nil||v.Self()!=v{return nil,false}
    prefix:=sourcePrettyConcat(sourcePrettyText(v.Name()),sourcePrettyText(":"))
    t,k:=sourcePrettyType(v.Typ(),make(map[Type]bool));if !k{return nil,false}
    return sourcePrettySpaced(prefix,t),true
}
func sourcePrettyShowVars(vars SourceDomainSeq[*LocalVarDecl])(*sourcePrettyDoc,bool){
    docs,k:=sourcePrettyMapSeq(vars,sourcePrettyShowVar);if !k{return nil,false}
    return sourcePrettySSep(docs,sourcePrettyCommaLine())
}
func sourcePrettyTriggerTerms(t *Trigger)(SourceDomainSeq[Exp],bool){
    var no SourceDomainSeq[Exp]
    if ScopedSourceLibraryTriggerMarked(t){v,k:=ScopedSourceLibraryTriggerTerms(t);return SourceDomainSeqList(v),k}
    if ScopedSourceExplicitTriggerMarked(t){v,k:=ScopedSourceExplicitTriggerTerms(t);return SourceDomainSeqVector(v),k}
    // Prior generated-trigger private List retained, not promoted
    // through a native projection to this lower List family.
    return no,false
}
func sourcePrettyShowTrigger(t *Trigger,show sourcePrettyExpCallback)(*sourcePrettyDoc,bool){
    terms,k:=sourcePrettyTriggerTerms(t);if !k{return nil,false}
    // Original case Trigger(exps), left brace text before separate
    // strict exps.map, separator after complete map, closing text last.
    left:=sourcePrettyText("{")
    mapped,k:=sourcePrettyMapExp(terms,show);if !k{return nil,false}
    d,k:=sourcePrettySSep(mapped,sourcePrettyCommaLine());if !k{return nil,false}
    return sourcePrettySpaced(sourcePrettySpaced(left,d),sourcePrettyText("}")),true
}
func sourcePrettyQuantifier(q QuantifiedExp,show sourcePrettyExpCallback)(*sourcePrettyDoc,bool){
    if fp,ok:=q.(*ForPerm);ok{return sourcePrettyForPerm(fp,show)}
    o,k:=sourceLibraryQuantifierFields(q);if !k{return nil,false}
    vars,triggers,body:=o.vars,o.triggers,o.body
    var word string
    switch q.(type){case *Forall:word="forall";case *Exists:word="exists";default:return nil,false}
    prefix:=sourcePrettyText(word)
    declaration,k:=sourcePrettyShowVars(vars);if !k{return nil,false}
    left:=sourcePrettySpaced(sourcePrettySpaced(prefix,declaration),sourcePrettyText("::"))
    tr:=sourcePrettyNilDoc
    nonEmpty:=triggers.list.Known()&&!triggers.list.IsEmpty()||triggers.vector.Known()&&triggers.vector.Len()!=0
    if nonEmpty{
        var leading *sourcePrettyDoc
        if word=="forall"{leading=sourcePrettyLine(" ")}else{leading=sourcePrettySpace()}
        docs,k:=sourcePrettyMapSeq(triggers,func(t *Trigger)(*sourcePrettyDoc,bool){return sourcePrettyShowTrigger(t,show)});if !k{return nil,false}
        var sep *sourcePrettyDoc
        if word=="forall"{sep=sourcePrettyLine(" ")}else{sep=sourcePrettySpace()}
        d,k:=sourcePrettySSep(docs,sep);if !k{return nil,false}
        tr=sourcePrettyConcat(leading,d)
    }
    e,k:=show(body);if !k{return nil,false}
    if word=="forall"{
        return sourcePrettyGroup(sourcePrettyParens(sourcePrettyConcat(left,sourcePrettyNest(sourcePrettyDefaultIndent,sourcePrettyBreak(tr,e))))),true
    }
    return sourcePrettyParens(sourcePrettyConcat(left,sourcePrettyNest(sourcePrettyDefaultIndent,sourcePrettySpaced(tr,e)))),true
}

func sourcePrettyForPerm(x *ForPerm,show sourcePrettyExpCallback)(*sourcePrettyDoc,bool){
    o,k:=sourceForPermFields(x);if !k{return nil,false}
    vars,resource,body:=o.vars,o.resource,o.body
    // Original group(parens(text("forperm") <> nest(defaultIndent,
    // line <> showVars(vars) <+> brackets(show(resource))
    // <+> "::" <+> show(exp)))).
    prefix:=sourcePrettyText("forperm")
    leading:=sourcePrettyLine(" ")
    decl,k:=sourcePrettyShowVars(SourceDomainSeqList(vars));if !k{return nil,false}
    left:=sourcePrettyConcat(leading,decl)
    r,k:=show(resource);if !k{return nil,false}
    left=sourcePrettySpaced(sourcePrettySpaced(left,sourcePrettyBrackets(r)),sourcePrettyText("::"))
    e,k:=show(body);if !k{return nil,false}
    return sourcePrettyGroup(sourcePrettyParens(sourcePrettyConcat(prefix,sourcePrettyNest(sourcePrettyDefaultIndent,sourcePrettySpaced(left,e))))),true
}
