// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original And.apply(Term*) selected actual reference ArraySeq.
package silicon
import("gobra-direct/viper/deps/sourcearrayseq";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scalachamp")
type sourceAndVarargsEffects struct{
    self *sourceAndVarargsEffects;list *sourceAndListEffects
    wrap func(Term,Term)bool
    flatFactory,filterFactory,distinctFactory func()bool
}
func(w *sourceAndVarargsEffects)known()bool{return w!=nil&&w.self==w&&w.list.known()&&w.wrap!=nil&&w.flatFactory!=nil&&w.filterFactory!=nil&&w.distinctFactory!=nil}
func sourceAndApplyPair(module *AndObjT,left,right Term,w *sourceAndVarargsEffects)(Term,bool){
    if !w.known()||!sourceSelectedFactoryKnown(module,w.list.authority.terms.factories){return nil,false}
    ts,k:=sourcearrayseq.WrapSourceRefPair(left,right,w.wrap);if !k{return nil,false}
    return sourceAndCreateArraySeq(ts,w)
}
func sourceAndApplyOne(module *AndObjT,value Term,wrap func(Term)bool,w *sourceAndVarargsEffects)(Term,bool){
    if !w.known()||!sourceSelectedFactoryKnown(module,w.list.authority.terms.factories)||wrap==nil{return nil,false}
    ts,k:=sourcearrayseq.WrapSourceRefOne(value,wrap);if !k{return nil,false}
    return sourceAndCreateArraySeq(ts,w)
}
func sourceAndCreateArraySeq(ts sourcearrayseq.ArraySeq[Term],w *sourceAndVarargsEffects)(Term,bool){
    // Original apply(Term*) calls createAnd directly, not Iterable.toSeq.
    flattened,k:=sourcearrayseq.FlatMapListStrict(ts,w.flatFactory,func(term Term)(sourcewriterlist.List[Term],bool){
        if !sourceBuiltinAxiomTermKeyKnown(term){return sourcewriterlist.List[Term]{},false}
        return sourcewriterlist.Cons(term,sourcewriterlist.Nil[Term]()),true
    });if !k{return nil,false}
    filtered,k:=sourcearrayseq.FilterNotStrict(flattened,w.filterFactory,func(term Term)(bool,bool){
        truth,k:=sourceBooleanLiteralAccess(true,w.list.bools);if !k{return false,false}
        return sourceBuiltinAxiomTermEqual(term,truth,w.list.authority.terms)
    });if !k{return nil,false}
    conjuncts,k:=sourcearrayseq.DistinctStrict(filtered,w.distinctFactory,func()(func(Term)(bool,bool),bool){
        seen,k:=scalachamp.NewSourceDistinctSet(w.list.authority.axioms);if !k{return nil,false};return seen.Add,true
    });if !k{return nil,false}
    // Independent Seq.unapplySeq wrappers and original concrete IndexedSeq.lengthCompare.
    if !w.list.seqModule(){return nil,false};if conjuncts.Len()==0{return sourceBooleanLiteralAccess(true,w.list.bools)}
    if !w.list.seqModule(){return nil,false};if conjuncts.Len()==1{return conjuncts.At(0)}
    falsity,k:=sourceBooleanLiteralAccess(false,w.list.bools);if !k{return nil,false}
    yes,k:=sourcearrayseq.ExistsStrict(conjuncts,func(t Term)(bool,bool){return sourceBuiltinAxiomTermEqual(t,falsity,w.list.authority.terms)})
    if !k{return nil,false};if yes{return sourceBooleanLiteralAccess(false,w.list.bools)}
    return nil,false // original nonsimplified and nested And held
}
