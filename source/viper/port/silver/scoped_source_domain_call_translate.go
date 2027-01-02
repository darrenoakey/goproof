// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Translator.scala550–568 actual selected DomainFunc PCall source
// substitution map, two independent key-set assertions, companion.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
func(x *Translator)sourceTranslatorDomainCallTypes(ps PTypeSubstitution)(ScopedSourceDomainTypeMapN,bool){
    var no ScopedSourceDomainTypeMapN
    product,known:=sourceParserSubProductOf(ps);if !known{return no,false}
    original,known:=sourceParserSubProductMap(product);if !known{return no,false}
    // Actual strict Map.map existing receiver factory, fresh input
    // tuple then TypeVar before ttyp callback, output binding, Add.
    builder,known:=scalachamp.NewMapBuilder(sourceDomainTypeMapNOps,original.Factory());if !known{return no,false}
    if !original.Each(func(e scalachamp.MapEntry[string,PType])bool{
        in:=&sourceParserSubBinding{e.Key,e.Value}
        key:=NewTypeVar(in.key)
        value,known:=x.sourceTranslateType(in.value);if !known{return false}
        out:=NewScopedSourceTypeBinding(key,value)
        return builder.Add(out.key,out.value)
    }){return no,false}
    return sourceDomainTypeMapNResult(builder.Result())
}
func sourceTranslatorDomainCallKeyAssertion(s ScopedSourceDomainTypeMapN,d *Domain,equal bool)bool{
    if !s.known(){return false}
    // Original left keys.toSet before independent d.typVars.toSet.
    // Positive immutable Map key view retained; empty canonical Set.
    view:=&sourceDomainTypeMapNKeySet{owner:s.owner}
    leftSize:=view.owner.source.Len()
    if leftSize==0{
        keys,known:=sourceDomainTypeKeyOps();if !known{return false}
        empty,known:=scalachamp.Empty(keys,scalachamp.SetFactory);if !known||empty.Len()!=0{return false}
    }
    params,_,known:=sourceTranslatorDomainParameters(d);if !known{return false}
    keys,known:=sourceDomainTypeKeyOps();if !known{return false}
    builder,known:=scalachamp.NewBuilder(keys,scalachamp.SetFactory);if !known{return false}
    if !sourcewriterlist.Forall(params,builder.Add){return false}
    right:=builder.Result()
    if equal&&leftSize!=right.Len(){rt.Assert(false,nil);return false}
    valid:=true
    subset:=view.owner.source.Each(func(e scalachamp.MapEntry[*TypeVar,Type])bool{
        has,k:=right.Contains(e.Key);if !k{valid=false;return false};return has
    })
    if !valid{return false}
    rt.Assert(subset,nil)
    return true
}
func(x *Translator)sourceTranslateDomainCall(pfa *PCall,f *DomainFunc,goExp func(PExp)Exp,meta func(func(Position,Info,ErrorTrafo)Exp)Exp)Exp{
    // Actual complete args.inner.toSeq map before domainSubstitution.
    args,known:=sourcePCallArgs(pfa);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual Domain PCall args"})}
    actual:=sourcewriterlist.Map(args,goExp)
    state,known:=sourceParserCallStateFields(pfa);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual Domain PCall substitution"})}
    so:=sourceoption.None[ScopedSourceDomainTypeMapN]()
    if state.domainSub.IsDefined(){
        mapped,known:=x.sourceTranslatorDomainCallTypes(state.domainSub.Get());if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual Domain PCall mapped substitution"})}
        so=sourceoption.Some(mapped)
    }
    if so.IsEmpty(){panic(rt.NewRuntimeException("type unification error - should report and not crash"))}
    s:=so.Get()
    if !scopedSourceDomainFuncKnown(f){panic(SourceAnnotationInfoUnavailable{Stage:"actual Domain PCall member"})}
    d,ok:=x.memberApply(f.DomainName()).(*Domain);if !ok{panic(SourceAnnotationInfoUnavailable{Stage:"actual Domain PCall Domain"})}
    if !sourceTranslatorDomainCallKeyAssertion(s,d,false){panic(SourceAnnotationInfoUnavailable{Stage:"actual Domain PCall keys subset"})}
    sp:=s
    if !sourceTranslatorDomainCallKeyAssertion(sp,d,true){panic(SourceAnnotationInfoUnavailable{Stage:"actual Domain PCall keys equality"})}
    // Original interpreted/backend branch after both key assertions.
    if f.sourceDomainFunc.interpretation.IsDefined(){
        return meta(func(p Position,i Info,t ErrorTrafo)Exp{
            result,known:=sourceBackendAppApply(f,actual,p,i,t)
            if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual Domain PCall backend companion"})}
            return result
        })
    }
    return meta(func(p Position,i Info,t ErrorTrafo)Exp{
        result,known:=ScopedSourceDomainAppMapNApply(f,SourceDomainSeqList(actual),sp,p,i,t)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual Domain PCall companion"})}
        return result
    })
}
