// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Translator.scala548–574 actual selected source PCall Function/Predicate.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
func sourceParsedFuncAppOwner(f *Function)bool{
 if sourceParsedFunctionSignatureMarked(f){_,known:=sourceParsedFunctionSignatureFields(f);return known}
 _,known:=ScopedSourceLibraryFunctionFieldsOf(f);return known
}
func(x *Translator)sourceTranslatePCall(e *PCall,node PExp,info Info,goExp func(PExp)Exp,meta func(func(Position,Info,ErrorTrafo)Exp)Exp)Exp{
 if _,known:=sourcePCallFields(e);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall owner"})}
 // Original member lookup first. Actual source PCall fields only;
 // Domain substitution uses selected retained source Option/map.
 id:=e.Idnref()
 switch f:=x.memberApply(id.Name()).(type){
 case *Function:
    args,known:=sourcePCallArgs(e);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall args"})}
    mapped:=sourcewriterlist.Map(args,goExp)
    return meta(func(p Position,i Info,t ErrorTrafo)Exp{
        // Original FuncApp companion inside curried attachMeta:
        // name and typ getters on each independent constructor call.
        if !sourceParsedFuncAppOwner(f){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall Function member"})}
        result,known:=ScopedSourceNewFuncAppList(f.Name(),mapped,p,i,f.Typ(),t)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall FuncApp"})};return result
    })
 case *DomainFunc:
    return x.sourceTranslateDomainCall(e,f,goExp,meta)
 case *Predicate:
    args,known:=sourcePCallArgs(e);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall predicate args"})}
    mapped:=sourcewriterlist.Map(args,goExp)
    // Original findPredicate repeats member query after complete args map.
    predicate:=x.findPredicate(id)
    if sourceParsedPredicateMarked(predicate){if _,known:=sourceParsedPredicateFields(predicate);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall Predicate member"})}}else if _,known:=ScopedSourcePredicateFieldsOf(predicate);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall Predicate member"})}
    name:=predicate.Name()
    inner,known:=sourceNewPredicateAccessList(mapped,name,translatorPos(node),info,NoTrafos)
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall PredicateAccess"})}
    none:=sourceoption.None[Exp]()
    return meta(func(p Position,i Info,t ErrorTrafo)Exp{
        result,known:=ScopedSourceNewPredicateAccessPredicateOption(inner,none,p,i,t)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall PredicateAccessPredicate"})};return result
    })
 default:
    panic(rt.NewRuntimeException("unexpected reference to non-function"))
 }
}
