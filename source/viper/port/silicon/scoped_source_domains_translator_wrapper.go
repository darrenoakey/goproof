// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2019 ETH Zurich.
// Original DefaultDomainsTranslator constructor and selected
// translateAxiom wrapper; actual ExpressionTranslator body required.
package silicon
import(
    "gobra-direct/viper/silver"
    "gobra-direct/viper/deps/sourceoption"
)
type sourceDomainsTranslatorEffects struct{
    self *sourceDomainsTranslatorEffects
    class func()bool
    translateFactory func(*DefaultDomainsTranslator,func(silver.Type)(Sort,bool))(func(silver.Exp)(Term,bool),bool)
    selected *sourceSelectedExpressionTranslatorEffects
    quantification *sourceQuantificationEffects
}
func(w *sourceDomainsTranslatorEffects)known()bool{return w!=nil&&w.self==w&&w.class!=nil&&(w.translateFactory!=nil)!=(w.selected!=nil)&&((w.selected==nil)||w.selected.known())&&w.quantification.known()}
type sourceDomainsTranslatorOwner struct{self *DefaultDomainsTranslator;base *ExpressionTranslatorBase;effects *sourceDomainsTranslatorEffects}
func sourceDomainsTranslatorKnown(x *DefaultDomainsTranslator)bool{return x!=nil&&x.Self()==x&&x.sourceHeapTranslator==nil&&x.sourceDomainsTranslator!=nil&&x.sourceDomainsTranslator.self==x&&x.sourceDomainsTranslator.base==&x.ExpressionTranslatorBase&&x.sourceDomainsTranslator.effects.known()}
func sourceNewDomainsTranslator(w *sourceDomainsTranslatorEffects)(*DefaultDomainsTranslator,bool){
    if !w.known()||!w.class(){return nil,false}
    // Original new DefaultDomainsTranslator() inherits
    // ExpressionTranslator.isBuiltin=false before concrete body.
    x:=&DefaultDomainsTranslator{};x.InitSelf(x);x.isBuiltin=false
    x.sourceDomainsTranslator=&sourceDomainsTranslatorOwner{x,&x.ExpressionTranslatorBase,w}
    return x,sourceDomainsTranslatorKnown(x)
}
func sourceDomainsTranslateAxiom(x *DefaultDomainsTranslator,ax silver.DomainAxiom,toSort func(silver.Type)(Sort,bool),builtin bool)(Term,bool){
    if !sourceDomainsTranslatorKnown(x)||!silver.ScopedSourceBuiltinDomainAxiomKnown(ax)||toSort==nil{return nil,false}
    w:=x.sourceDomainsTranslator.effects
    // Original isBuiltin assignment before actual translate(toSort)
    // function receiver, then independent ax.exp before application.
    x.isBuiltin=builtin
    var fn func(silver.Exp)(Term,bool);var k bool
    if w.selected!=nil{fn,k=sourceSelectedExpressionTranslateFactory(x,toSort,w.selected)}else{fn,k=w.translateFactory(x,toSort)}
    if !k||fn==nil{return nil,false}
    term,k:=fn(ax.Exp());if !k{return nil,false}
    if q,ok:=term.(*Quantification);ok{
        if !sourceQuantificationKnown(q){return nil,false}
        if _,k:=sourceQuantificationModule(w.quantification.module);!k{return nil,false}
        extracted:=sourceoption.Some(q.sourceQuantification.members);m:=extracted.Get()
        quant,vars,body,triggers:=m.q,m.vars,m.body,m.triggers
        if m.name==""{
            weight:=m.weight // wildcard isGlobal not demanded
            qid:=""
            if named,k:=ax.(*silver.NamedDomainAxiom);k{qid="prog."+named.Name()}
            module,k:=sourceQuantificationModule(w.quantification.module);if !k{return nil,false}
            term,k=sourceQuantificationApplyWeight(module,quant,vars,body,triggers,qid,weight,w.quantification);if !k{return nil,false}
        }
    }else if !sourceSelectedTermKnown(term){return nil,false}
    // Original assignment only after completed match/call (not finally).
    x.isBuiltin=false;return term,true
}
