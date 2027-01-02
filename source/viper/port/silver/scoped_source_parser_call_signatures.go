// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala930–955 actual selected PCall Function/Predicate
// def signatures and funcDecl Option filter/map.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
func sourceParserCallFuncDecl(x *PCall)(sourceoption.Option[PAnyFunction],bool){
    no:=sourceoption.None[PAnyFunction]()
    if _,known:=sourcePCallFields(x);!known{return no,false}
    decl,known:=sourceIdnUseDecl(x.CallableIdnref());if !known{return no,false}
    // Actual Option.filter retains original Some only on class
    // success, then independent Option.map yields fresh Some.
    if decl.IsEmpty(){return no,true}
    if _,ok:=decl.Get().(PAnyFunction);!ok{return no,true}
    actual,ok:=decl.Get().(PAnyFunction);if !ok{return no,false}
    return sourceoption.Some(actual),true
}
func sourceParserCallFormalArgs(f PAnyFunction)(sourcewriterlist.List[PAnyFormalArgDecl],bool){
    var no sourcewriterlist.List[PAnyFormalArgDecl]
    switch x:=f.(type){
    case *PFunction:
        o,known:=sourcePFunctionFields(x);if !known{return no,false}
        list,known:=sourceParsedFormalArgs(o.args);if !known{return no,false}
        return sourcewriterlist.CovariantView[*PFormalArgDecl,PAnyFormalArgDecl](list)
    case *PPredicate:
        o,known:=sourcePPredicateFields(x);if !known{return no,false}
        list,known:=sourceParsedFormalArgs(o.args);if !known{return no,false}
        return sourcewriterlist.CovariantView[*PFormalArgDecl,PAnyFormalArgDecl](list)
    case *PDomainFunction:
        return sourcePDomainFunctionArgs(x)
    default:return no,false
    }
}
func sourceParserSignatureFromVector(v sourcewritervec.SourceWriterEffectVector[*sourceParserSubBinding])(PTypeSubstitution,bool){
    if !v.Known(){return nil,false}
    builder,known:=scalachamp.NewMapBuilder(sourceParserSubMapOps,scalachamp.SmallMapFactory);if !known{return nil,false}
    for i:=0;i<v.Len();i++{
        p:=v.At(i);if p==nil||!sourceParserSubLeafKnown(p.value)||!builder.Add(p.key,p.value){return nil,false}
    }
    m:=&sourceParserSubMap{source:builder.Result()};m.self=m
    return sourceNewParserTypeSubstitution(m,false)
}
func sourceParserCallSignatures(x *PCall)(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    decl,known:=sourceParserCallFuncDecl(x);if !known{return no,false}
    if decl.IsEmpty(){return sourcewriterlist.Nil[PTypeSubstitution](),true}
    f:=decl.Get()
    switch f.(type){case *PFunction,*PPredicate,*PDomainFunction:default:return no,false}
    formals,known:=sourceParserCallFormalArgs(f);if !known{return no,false}
    n:=formals.Len()
    args,known:=sourcePCallArgs(x);if !known{return no,false}
    if n!=args.Len(){return sourcewriterlist.Nil[PTypeSubstitution](),true}
    _,domain:=f.(*PDomainFunction)
    if domain{
        // Actual && domainTypeRenaming.isDefined only after size.
        state,known:=sourceParserCallStateFields(x);if !known{return no,false}
        if state.renaming.IsEmpty(){return sourcewriterlist.Nil[PTypeSubstitution](),true}
    }
    // Actual independent args.indices Range.map. Every callback
    // constructs arrow left pArgS before redemanding formalArgs(i).
    actual,known:=sourcePCallArgs(x);if !known{return no,false}
    indices:=&sourceParserOpIndices{length:actual.Len()}
    var pairs []*sourceParserSubBinding
    for i:=0;i<indices.length;i++{
        key:=POpAppObj.PArgS(i)
        list,known:=sourceParserCallFormalArgs(f);if !known{return no,false}
        formal,known:=sourcewriterlist.At(list,i);if !known{return no,false}
        value:=formal.Typ()
        if domain{
            // Actual separate repeated getter .get per mapped arg.
            state,known:=sourceParserCallStateFields(x);if !known||state.renaming.IsEmpty(){return no,false}
            value,known=sourceParserSelectedSubstitute(value,state.renaming.Get());if !known{return no,false}
        }
        pairs=append(pairs,&sourceParserSubBinding{key,value})
    }
    mapped,known:=sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[*sourceParserSubBinding](),pairs);if !known{return no,false}
    key:=POpAppObj.PResS()
    var result PType
    switch x:=f.(type){
    case *PFunction:
        ft,ok:=x.Typ().(*PFunctionType);if !ok{return no,false}
        if _,known:=sourceParsedFunctionTypeFields(ft);!known{return no,false}
        result=ft.ResultType()
    case *PDomainFunction:
        ft,ok:=x.Typ().(*PFunctionType);if !ok{return no,false}
        if _,known:=sourceParsedFunctionTypeFields(ft);!known{return no,false}
        result=ft.ResultType()
    case *PPredicate:result=x.ResultType()
    default:return no,false
    }
    if domain{
        // Result actual typ/result getter before independent rename.
        state,known:=sourceParserCallStateFields(x);if !known||state.renaming.IsEmpty(){return no,false}
        result,known=sourceParserSelectedSubstitute(result,state.renaming.Get());if !known{return no,false}
    }
    // Actual :+ fresh Tuple2 after complete args map.
    vector,known:=sourcewritervec.AppendOne(mapped,&sourceParserSubBinding{key,result});if !known{return no,false}
    sig,known:=sourceParserSignatureFromVector(vector);if !known{return no,false}
    return sourcewriterlist.Literal(sig),true
}
