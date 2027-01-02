// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original FunctionPreconditionTransformer selected actual Term tree.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/silver")
type sourceFunctionPreconditionEffects struct{
    self *sourceFunctionPreconditionEffects
    access func(*FunctionPreconditionTransformerT)(first,known bool)
    and *sourceAndListEffects
    quantification *sourceQuantificationEffects
    apps *sourceAppFactoryEffects
    functions *sourceFunctionSupporterEffects
    utilsModule func()bool
}
func(w *sourceFunctionPreconditionEffects)known()bool{return w!=nil&&w.self==w&&w.access!=nil&&w.and.known()&&w.quantification.known()&&w.apps.known()&&w.functions.known()&&w.utilsModule!=nil&&w.apps.factories==w.and.authority.terms.factories&&w.quantification.module.factories==w.apps.factories&&w.functions.factories==w.apps.factories}
func sourceFunctionPreconditionModule(w *sourceFunctionPreconditionEffects)(*FunctionPreconditionTransformerT,bool){
    if !w.known(){return nil,false};x:=FunctionPreconditionTransformer
    first,k:=w.access(x);if !k{return nil,false}
    if first{if x.sourcePrecondition!=nil||x.sourceNativeAccess{return nil,false};x.sourcePrecondition=w}
    return x,x.sourcePrecondition==w
}
func sourceFunctionPreconditionTransform(x *FunctionPreconditionTransformerT,t Term,p *silver.Program,w *sourceFunctionPreconditionEffects)(Term,bool){
    if x==nil||x!=FunctionPreconditionTransformer||x.sourcePrecondition!=w||!w.known()||!sourceBuiltinAxiomTermKeyKnown(t){return nil,false}
    if _,k:=silver.ScopedSourceProgramFieldsOf(p);!k{return nil,false}
    if _,k:=t.(Literal);k{return sourceBooleanLiteralAccess(true,w.and.bools)}
    if q,k:=t.(*Quantification);k{
        if _,k:=sourceQuantificationModule(w.quantification.module);!k{return nil,false}
        m:=sourceoption.Some(q.sourceQuantification.members).Get()
        body,k:=sourceFunctionPreconditionTransform(x,m.body,p,w);if !k{return nil,false}
        truth,k:=sourceBooleanLiteralAccess(true,w.and.bools);if !k{return nil,false}
        equal,k:=sourceBuiltinAxiomTermEqual(body,truth,w.and.authority.terms);if !k{return nil,false};if equal{return body,true}
        // Original independent Quantification receiver then stable Forall.
        module,k:=sourceQuantificationModule(w.quantification.module);if !k{return nil,false}
        universal,k:=sourceForallModule(w.quantification.forall);if !k{return nil,false}
        return sourceQuantificationApplyFullSelected(module,universal,m.vars,body,m.triggers,m.name,m.isGlobal,m.weight,w.quantification)
    }
    if app,k:=t.(*App);k{
        // Original App extractor inspected before fallback, actual
        // fresh Some of retained equality tuple.
        if !sourceSelectedFactoryModule(AppObj,w.apps.factories){return nil,false}
        m:=sourceoption.Some(app.sourceApp.members).Get()
        if hdf,k:=m.applicable.(*HeapDepFun);k{
            if !sourceOtherFunKnown(hdf)||!sourceSelectedFactoryModule(HeapDepFunObj,w.apps.factories){return nil,false}
            _=sourceoption.Some(hdf.sourceOtherFun.members)
            // Original And receiver before complete args.map; independent
            // App factory before functionSupporter preconditionVersion.
            if !sourceSelectedFactoryModule(AndObj,w.apps.factories){return nil,false}
            args,k:=sourcewriterlist.MapQualified(m.args,func(t Term)(Term,bool){return sourceFunctionPreconditionTransform(x,t,p,w)});if !k{return nil,false}
            if !sourceSelectedFactoryModule(AppObj,w.apps.factories){return nil,false}
            module,k:=sourceFunctionSupporterModule(w.functions);if !k{return nil,false}
            pre,k:=sourceFunctionSupporterPrecondition(module,hdf,w.functions);if !k{return nil,false}
            applied,k:=sourceAppApply(AppObj,pre,m.args,w.apps);if !k{return nil,false}
            all:=sourcewriterlist.AppendOne[Term](args,applied)
            return sourceAndListApply(AndObj,all,w.and)
        }
    }
    // Original default And(other.subterms.map(...)). And receiver
    // precedes the same original Term.subterms Lazy demand.
    if !sourceSelectedFactoryModule(AndObj,w.apps.factories){return nil,false}
    subs,k:=sourceSelectedSubterms(t,w.utilsModule);if !k{return nil,false}
    mapped,k:=sourcewriterlist.MapQualified(subs,func(t Term)(Term,bool){return sourceFunctionPreconditionTransform(x,t,p,w)});if !k{return nil,false}
    return sourceAndListApply(AndObj,mapped,w.and)
}
