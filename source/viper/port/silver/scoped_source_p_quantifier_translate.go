// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Translator.scala587–599 actual selected parser quantifier source.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func(x *Translator)sourceTranslatePQuantifier(q PQuantifier,goExp func(PExp)Exp,meta func(func(Position,Info,ErrorTrafo)Exp)Exp)Exp{
 o,known:=sourcePQuantifierFields(q);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed quantifier owner"})}
 // Original triggers.map, each complete terms map before distinct map
 // extracting PredicateAccessPredicate inner. Only afterwards t position.
 triggers,known:=sourcewriterlist.MapQualified(o.triggers,func(t *PTrigger)(*Trigger,bool){
    terms,known:=sourcePTriggerTerms(t);if !known{return nil,false}
    translated:=sourcewriterlist.Map(terms,goExp)
    mapped,known:=sourcewriterlist.MapQualified(translated,func(e Exp)(Exp,bool){
        if !sourcePureFunctionNodeOwned(e){return nil,false}
        if v,ok:=e.(*PredicateAccessPredicate);ok{
            if _,known:=ScopedSourceAccessPermissionOption(v);!known{return nil,false}
            return v.Loc(),true
        }
        return e,true
    })
    if !known{return nil,false}
    return ScopedSourceNewLibraryTrigger(mapped,TranslatorObj.LiftWhere(t),NoInfo,NoTrafos)
 })
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed quantifier triggers"})}
 vars,known:=sourcePQuantifierVars(q);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed quantifier variables"})}
 mapped:=sourcewriterlist.Map(vars,x.LiftLogicalDecl)
 body:=goExp(o.body)
 switch q.(type){
 case *PExists:
    return meta(func(p Position,i Info,t ErrorTrafo)Exp{
        exp,known:=ScopedSourceNewLibraryExists(mapped,triggers,body,p,i,t)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Exists constructor"})};return exp
    })
 case *PForall:
    exp:=meta(func(p Position,i Info,t ErrorTrafo)Exp{
        fa,known:=ScopedSourceNewLibraryForall(mapped,triggers,body,p,i,t)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Forall constructor"})};return fa
    })
    pure,known:=sourceQuantifiedPure(exp)
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Forall purity"})}
    if pure{return exp}
    fa,ok:=exp.(*Forall)
    if !ok{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Forall owner"})}
    result,known:=sourceLibraryQPTranslatorResult(fa)
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed List Forall permission desugar"})}
    return result
 }
 panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed quantifier variant"})
}
