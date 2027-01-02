// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original And.createAnd selected actual List result simplification.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/rt";"gobra-direct/viper/deps/sourceoption")
type sourceAndListEffects struct{
    self *sourceAndListEffects
    authority *sourceBuiltinKeyAuthority
    bools *sourceBooleanLiteralWitness
    seqModule func()bool
    assertPredef func()bool
}
func(w *sourceAndListEffects)known()bool{return w!=nil&&w.self==w&&w.authority.known()&&w.bools.known()&&w.seqModule!=nil}
func sourceAndListUnapplyLength[A any](v sourcewriterlist.List[A],length int,w *sourceAndListEffects)(bool,bool){
    if !v.Known()||!w.seqModule(){return false,false}
    // Original actual SeqFactory.unapplySeq AnyVal wrapper, get
    // then lengthCompare. Selected nonnegative 0/1 direct List loop.
    rest:=v;for i:=0;i<length;i++{if rest.IsEmpty(){return false,true};rest=rest.DropOne()}
    return rest.IsEmpty(),true
}
func sourceAndListApply(module *AndObjT,ts sourcewriterlist.List[Term],w *sourceAndListEffects)(Term,bool){
    if !w.known()||!sourceSelectedFactoryKnown(module,w.authority.terms.factories)||!ts.Known(){return nil,false}
    // Original apply(Iterable) actual immutable List.toSeq identity.
    // Selected input has no already-And term (wider extractor held).
    flattened,k:=sourcewriterlist.FlatMapListIteratorQualified(ts,func(t Term)(sourcewriterlist.List[Term],bool){
        if !sourceBuiltinAxiomTermKeyKnown(t){return sourcewriterlist.List[Term]{},false}
        if nested,k:=t.(*And);k{
            if !sourceAndKnown(nested)||!sourceSelectedFactoryModule(AndObj,w.authority.terms.factories){return sourcewriterlist.List[Term]{},false}
            // Original actual extractor fresh Some of retained Seq.
            return sourceoption.Some(nested.sourceAnd.members.terms).Get(),true
        }
        return sourcewriterlist.Cons(t,sourcewriterlist.Nil[Term]()),true
    });if !k{return nil,false}
    filtered,k:=sourcewriterlist.FilterQualified(flattened,func(t Term)(bool,bool){
        truth,k:=sourceBooleanLiteralAccess(true,w.bools);if !k{return false,false}
        same,k:=sourceBuiltinAxiomTermEqual(t,truth,w.authority.terms);return !same,k
    });if !k{return nil,false}
    conjuncts,k:=sourcewriterlist.DistinctIteratorQualified(filtered,func()(func(Term)(bool,bool),bool){
        seen,k:=scalachamp.NewSourceDistinctSet(w.authority.axioms);if !k{return nil,false};return seen.Add,true
    });if !k{return nil,false}
    empty,k:=sourceAndListUnapplyLength(conjuncts,0,w);if !k{return nil,false};if empty{return sourceBooleanLiteralAccess(true,w.bools)}
    single,k:=sourceAndListUnapplyLength(conjuncts,1,w);if !k{return nil,false};if single{return conjuncts.Head(),true}
    // Original contains(False) reads actual stable false before
    // List.contains query equality. Positive non-simplified And held.
    f,k:=sourceBooleanLiteralAccess(false,w.bools);if !k{return nil,false}
    for rest:=conjuncts;!rest.IsEmpty();rest=rest.DropOne(){
        equal,k:=sourceBuiltinAxiomTermEqual(rest.Head(),f,w.authority.terms);if !k{return nil,false};if equal{return sourceBooleanLiteralAccess(false,w.bools)}
    }
    return sourceAndCreateList(conjuncts,w)
}
func(o *AndObjT)Unapply(x *And)rt.Option[[]Term]{sourceSelectedFactoryNativeGuard(o.sourceModule);sourceTermNativeGuard(x);return o.condFlyweightFactoryBase.Unapply(x)}
