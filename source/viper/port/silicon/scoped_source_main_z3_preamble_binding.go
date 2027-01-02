// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual selected Z3 concrete receiver bindings to original main preamble.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
type sourceMainZ3PreambleBinding struct{self *sourceMainZ3PreambleBinding;owner *sourceMainCompletePreambleEffects}
func sourceMainBindZ3PreambleIO(v DefaultMainVerifier,w *sourceMainCompletePreambleEffects,b *sourceMainZ3PreambleBinding)bool{
    if w==nil||w.self!=w||w.verifier!=v||!w.prefix.known(v)||!w.analysis.known(v)||w.saturate==nil||b==nil||b.self!=b||b.owner!=w||w.z3Binding!=nil{return false}
    wrappers:=w.analysis.wrappers;static:=wrappers.preamble;comments:=static.comments
    if !static.known(v)||w.prefix.comments!=comments||w.analysis.builtinBinding==nil||w.analysis.userBinding==nil{return false}
    builtin,user:=w.analysis.builtinBinding.emission,w.analysis.userBinding.emission.emitter
    if !builtin.known(v)||!user.known(v)||builtin.wrappers!=wrappers||user.wrappers!=wrappers{return false}
    comment,emit,settings,staticName,seeds,declare,saturate:=comments.comment,static.emit,static.emitSettings,static.staticPreamble,static.randomizeSeedsOptions,wrappers.declare,w.saturate
    comments.comment=func(p ProverLike,c func()(string,bool))bool{
        if x,k:=p.(*Z3ProverStdIOImpl);k{if c==nil{return false};_,k:=sourceZ3BoundOperations(x);return k} // original no-log by-name not forced
        return comment(p,c)
    }
    static.emit=func(p ProverLike,lines sourcewriterlist.List[string])bool{
        if x,k:=p.(*Z3ProverStdIOImpl);k{return sourceZ3BoundEmitAll(x,lines)}
        return emit(p,lines)
    }
    static.emitSettings=func(p ProverLike,lines sourcewriterlist.List[string])bool{
        if x,k:=p.(*Z3ProverStdIOImpl);k{return sourceZ3BoundEmitSettings(x,lines)}
        return settings(p,lines)
    }
    static.staticPreamble=func(p Prover)(string,bool){
        if x,k:=p.(*Z3ProverStdIOImpl);k{if !sourceZ3ProverKnown(x){return "",false};return x.sourceStdIO.staticPreamble,true}
        return staticName(p)
    }
    static.randomizeSeedsOptions=func(p Prover)(sourcewriterlist.List[string],bool){
        if x,k:=p.(*Z3ProverStdIOImpl);k{if !sourceZ3ProverKnown(x){return sourcewriterlist.List[string]{},false};return x.sourceStdIO.seeds,true}
        if seeds==nil{return sourcewriterlist.List[string]{},false};return seeds(p)
    }
    wrappers.declare=func(p ProverLike,d Decl)bool{
        if x,k:=p.(*Z3ProverStdIOImpl);k{ops,k:=sourceZ3BoundOperations(x);return k&&sourceZ3ProverDeclare(x,d,ops)}
        return declare(p,d)
    }
    bindAssume:=func(e *sourceBuiltinPreambleEmitEffects){
        previous:=e.assume
        e.assume=func(p ProverLike,t Term)bool{
            if x,k:=p.(*Z3ProverStdIOImpl);k{ops,k:=sourceZ3BoundOperations(x);return k&&sourceZ3ProverAssume(x,t,ops)}
            return previous(p,t)
        }
    }
    bindAssume(builtin);if user!=builtin{bindAssume(user)}
    w.saturate=func(p ProverLike,timeout sourceoption.Option[*ProverStateSaturationTimeout])bool{
        if x,k:=p.(*Z3ProverStdIOImpl);k{return sourceZ3BoundSaturate(x,timeout)}
        return saturate(p,timeout)
    }
    // Original actual main prefix calls concrete static preamble.
    w.prefix.emitStaticPreamble=func(receiver DefaultMainVerifier,sink AllProvers)bool{
        return receiver==v&&sourceEmitStaticPreamble(receiver,sink,static)
    }
    w.z3Binding=b;return true
}
