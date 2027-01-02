// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DefaultSetsContributor.computeGroundTypeInstances selected
// program.existsDefined guard before fresh quantified set types.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
func sourceBuiltinExistsDefined(n Node,probe func(Node)(bool,bool))(bool,bool){
    if probe==nil{return false,false}
    matched,known:=false,true
    completed:=sourceProgramPreorder(n,func(x Node)bool{
        var k bool
        matched,k=probe(x);if !k{known=false;return false};return !matched
    },make(map[Node]bool))
    if !known{return false,false};if matched{return true,true};return false,completed
}
func sourceBuiltinTriggerResource(e Exp)(bool,bool){
    return sourceBuiltinExistsDefined(e,func(n Node)(bool,bool){_,matched:=n.(ResourceAccess);return matched,true})
}
func sourceBuiltinQuantifierTriggerResource(q QuantifiedExp)(bool,bool){
    triggers,k:=sourceQuantifiedFieldsTriggerSeq(q);if !k{return false,false}
    // Original complete flatten of actual trigger exps, then
    // independent exists short circuit. Selected List/fitting Vector.
    if triggers.list.Known(){
        terms,k:=sourcewriterlist.FlatMapSeqIteratorQualified(triggers.list,func(t *Trigger)(sourcewriterlist.List[Exp],sourcewritervec.SourceWriterEffectVector[Exp],bool){
            v,k:=sourcePrettyTriggerTerms(t);return v.list,v.vector,k&&v.known()
        });if !k{return false,false}
        for rest:=terms;!rest.IsEmpty();rest=rest.DropOne(){matched,k:=sourceBuiltinTriggerResource(rest.Head());if !k||matched{return matched,k}}
        return false,true
    }
    terms,k:=sourceFittingVectorFlatMap(triggers.vector,sourcePrettyTriggerTerms);if !k{return false,false}
    if terms.Len()==0{return false,true}
    it,k:=sourcewritervec.NewSourceFittingVectorIterator(terms);if !k{return false,false}
    for{more,k:=it.HasNext();if !k||!more{return false,k};e,k:=it.Next();if !k{return false,false};matched,k:=sourceBuiltinTriggerResource(e);if !k||matched{return matched,k}}
}
func ScopedSourceBuiltinQuantifiedSetsRequired(p *Program)(bool,bool){
    if _,k:=ScopedSourceProgramFieldsOf(p);!k{return false,false}
    return sourceBuiltinExistsDefined(p,func(n Node)(bool,bool){
        // Original ordered partial-function guards: concrete Forall
        // and Exists trigger guard, then generic QuantifiedExp purity.
        switch q:=n.(type){
        case *Forall:matched,k:=sourceBuiltinQuantifierTriggerResource(q);if !k||matched{return matched,k}
        case *Exists:matched,k:=sourceBuiltinQuantifierTriggerResource(q);if !k||matched{return matched,k}
        }
        if q,ok:=n.(QuantifiedExp);ok{pure,k:=sourceQuantifiedPure(q);return !pure,k}
        return false,true
    })
}
