// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// PrettyPrinter.scala474–488/775–923 actual selected recursive
// toParenDoc and independent original annotation Option after branch.
package silver
func sourcePrettyExpDoc(e Exp,active map[Exp]bool)(*sourcePrettyDoc,bool){
    clause,isClause:=e.(DecreasesClause)
    if isClause{if _,_,_,_,k:=sourceDecreasesPrettyFields(clause);!k{return nil,false}}else if !sourceParsedProductAdmitted(e){return nil,false}
    if active[e]{return nil,false}
    active[e]=true;defer delete(active,e)
    show:=func(arg Exp)(*sourcePrettyDoc,bool){return sourcePrettyExpDoc(arg,active)}
    var doc *sourcePrettyDoc;var matched,known bool
    if isClause{doc,known=sourceDecreasesPrettyDoc(clause,show);matched=true}else{doc,matched,known=sourcePrettyExpBasic(e,show)}
    if !known{return nil,false}
    if !matched{
        doc,matched,known=sourcePrettyFixedExp(e,show);if !known{return nil,false}
    }
    if !matched{
        if q,ok:=e.(QuantifiedExp);ok{
            doc,known=sourcePrettyQuantifier(q,show);if !known{return nil,false};matched=true
        }
    }
    if !matched{
        doc,matched,known=sourcePrettyOperatorExp(e,show);if !known||!matched{return nil,false}
    }
    // Original independent showAnnotation(e,false) after complete res.
    annotation,known:=sourcePrettyShowAnnotation(e,false);if !known{return nil,false}
    if annotation.IsEmpty(){return doc,true}
    return sourcePrettyBreak(annotation.Get(),sourcePrettyParens(doc)),true
}
func sourcePrettyRenderTrigger(t *Trigger)(string,bool){
    // Ast.toString -> actual FastPrettyPrinter.pretty(Trigger)
    // default width 75 and original show Trigger; not Pretty2/native.
    active:=make(map[Exp]bool)
    d,known:=sourcePrettyShowTrigger(t,func(e Exp)(*sourcePrettyDoc,bool){return sourcePrettyExpDoc(e,active)})
    if !known{return "",false}
    return sourcePrettyLayout(75,d),true
}

// Original Node.toString invokes FastPrettyPrinter.pretty(defaultWidth,show).
func sourcePrettyRenderDecreases(x DecreasesClause)(string,bool){
 d,k:=sourcePrettyExpDoc(x,make(map[Exp]bool));if !k{return "",false}
 return sourcePrettyLayout(75,d),true
}
