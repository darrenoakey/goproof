// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Translator.scala617–645 source Old Option map and selected access
// permission Option map before receiver and original curried constructor.
package silver
import "gobra-direct/viper/deps/sourceoption"
func sourceTranslateOld(x *POldExp,goExp func(PExp)Exp,meta func(func(Position,Info,ErrorTrafo)Exp)Exp)(Exp,bool){
    op,k:=sourceParserOpFields(x);if !k||op.kind!=4{return nil,false}
    o,k:=sourcePOldFields(x);if !k{return nil,false}
    ee:=goExp(x.E().Inner())
    mapped:=sourceoption.None[Exp]()
    if o.actual.IsDefined(){
        choice:=o.actual.Get().Inner()
        if !choice.known(){return nil,false}
        var label string
        if choice.lhs!=nil{keyword,ok:=choice.lhs.Rs().(PKeyword);if !ok{return nil,false};label=keyword.Keyword()}else{label=choice.ref.Name()}
        mapped=sourceoption.Some(meta(func(p Position,i Info,t ErrorTrafo)Exp{return NewLabelledOld(ee,label,p,i,t)}))
    }
    if mapped.IsDefined(){return mapped.Get(),true}
    return meta(func(p Position,i Info,t ErrorTrafo)Exp{return NewOld(ee,p,i,t)}),true
}
func sourceTranslateAccessPredicate(x *PAccPred,goExp func(PExp)Exp,meta func(func(Position,Info,ErrorTrafo)Exp)Exp)(Exp,bool){
    _,k:=sourceParserOpFields(x);if !k{return nil,false}
    opt,k:=sourceParserAccPredPermExp(x);if !k{return nil,false}
    perm:=sourceoption.None[Exp]()
    if opt.IsDefined(){perm=sourceoption.Some(goExp(opt.Get()))}
    // Original independent location demand after complete Option.map.
    loc:=goExp(x.Loc())
    if !sourcePureFunctionNodeOwned(loc){return nil,false}
    switch v:=loc.(type){
    case *FieldAccess:
        return meta(func(p Position,i Info,t ErrorTrafo)Exp{
            result,known:=ScopedSourceNewFieldAccessPredicateOption(v,perm,p,i,t)
            if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed FieldAccessPredicate ctor"})};return result
        }),true
    case *PredicateAccess:
        if !sourcePermissionNodeProductAdmitted(v){return nil,false}
        return sourceTranslatePredicatePermission(v,perm,meta),true
    case *PredicateAccessPredicate:
        if !ScopedSourceAccessPermissionMarked(v){return nil,false}
        if _,known:=ScopedSourceAccessPermissionOption(v);!known{return nil,false}
        inner,ok:=v.Loc().(*PredicateAccess);if !ok||!sourcePermissionNodeProductAdmitted(inner){return nil,false}
        return sourceTranslatePredicatePermission(inner,perm,meta),true
    }
    return nil,false
}
func sourceTranslatePredicatePermission(v *PredicateAccess,perm sourceoption.Option[Exp],meta func(func(Position,Info,ErrorTrafo)Exp)Exp)Exp{
    return meta(func(p Position,i Info,t ErrorTrafo)Exp{
        result,known:=ScopedSourceNewPredicateAccessPredicateOption(v,perm,p,i,t)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed PredicateAccessPredicate ctor"})};return result
    })
}
func sourceTranslateCurrentPerm(x *PCurPerm,goExp func(PExp)Exp,meta func(func(Position,Info,ErrorTrafo)Exp)Exp)(Exp,bool){
    _,k:=sourceParserOpFields(x);if !k{return nil,false}
    res:=goExp(x.Res().Inner())
    if !sourcePureFunctionNodeOwned(res){return nil,false}
    var loc ResourceAccess
    switch v:=res.(type){
    case *PredicateAccessPredicate:
        if !ScopedSourceAccessPermissionMarked(v){return nil,false}
        if _,known:=ScopedSourceAccessPermissionOption(v);!known{return nil,false}
        var ok bool
        loc,ok=v.Loc().(ResourceAccess);if !ok{return nil,false}
    case *FieldAccess:loc=v
    case *PredicateAccess:if !sourcePermissionNodeProductAdmitted(v){return nil,false};loc=v
    case *MagicWand:loc=v
    default:return nil,false
    }
    return meta(func(p Position,i Info,t ErrorTrafo)Exp{return NewCurrentPerm(loc,p,i,t)}),true
}
