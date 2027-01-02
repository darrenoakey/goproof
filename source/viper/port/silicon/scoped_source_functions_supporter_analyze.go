// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
// Original FunctionVerificationUnit.scala99–121 analyze and units.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceFunctionsSupporterAnalyzeEffects struct{
    self *sourceFunctionsSupporterAnalyzeEffects
    order *sourceFunctionsSupporterOrderEffects
    packageModule func()bool
    quantifiedPermissionsModule func()bool
    fields *sourceInsertionOrderedFieldWitness
    data *sourceFunctionDataConstructorEffects
    identifierFactory func(Verifier)(*DefaultIdentifierFactory,bool)
    predicateOccurrence func(*silver.Predicate,string)(scala21318treeseqmap.SourceTreeSeqKey,bool)
}
func(w *sourceFunctionsSupporterAnalyzeEffects)known()bool{
    return w!=nil&&w.self==w&&w.order.known()&&w.packageModule!=nil&&w.quantifiedPermissionsModule!=nil&&w.fields.known()&&w.data.known()&&w.identifierFactory!=nil&&w.predicateOccurrence!=nil
}
func sourceFunctionsSupporterAnalyze(x *DefaultFunctionsSupporterT,p *silver.Program,w *sourceFunctionsSupporterAnalyzeEffects)bool{
    if !sourceFunctionsSupporterKnown(x)||!w.known(){return false}
    o:=x.sourceFunctionsSupporter
    heights,k:=sourceFunctionsSupporterAnalyzeOrder(x,p,w.order);if !k||!w.packageModule(){return false}
    // Original toMap receiver before complete strict heights.map;
    // each original pair has the same retained funcName occurrence.
    pairs,k:=sourcewriterlist.MapQualified(heights,func(pair *sourceFunctionHeightPair)(*scala21318treeseqmap.SourceValueTreeSeqPair,bool){
        if pair==nil{return nil,false};name,k:=scala21318treeseqmap.SourceTreeSeqKeyText(pair.Key);if !k{return nil,false}
        func_,k:=silver.ScopedSourceSiliconFindFunction(p,name);if !k{return nil,false}
        if !sourceInsertionOrderedFieldModule(w.fields)||!w.quantifiedPermissionsModule(){return nil,false}
        collected,k:=silver.ScopedSourceSiliconQuantifiedFields(func_,p);if !k{return nil,false}
        fields,k:=sourceInsertionOrderedFieldFrom(collected,w.fields);if !k||!sourceInsertionOrderedFieldSetKnown(fields){return nil,false}
        // Actual class demand before argument values then curried
        // original converter, translator, identifierFactory, closure,
        // encoding, config and reporter getter sequence.
        c,k:=sourceFunctionDataClass(w.data);if !k{return nil,false}
        converter,k:=o.witness.converter(x.verifier);if !k||converter!=w.data.prefix.symbol.converter{return nil,false}
        translator:=o.translator
        if !sourceHeapTranslatorKnown(translator){return nil,false}
        ids,k:=w.identifierFactory(x.verifier);if !k||ids!=w.data.prefix.formals.identifierFactory{return nil,false}
        predicateData:=func(pred *silver.Predicate)(*PredicateData,bool){
            // Original deferred closure retains this source owner;
            // later independent predicateData getter before pred.name.
            if !sourceFunctionsSupporterKnown(x)||!o.predicateAssigned{return nil,false}
            mapping:=o.predicateData
            if pred==nil||pred.Self()!=pred{return nil,false};name:=pred.Name()
            key,k:=w.predicateOccurrence(pred,name);if !k||!scala21318treeseqmap.SourceTreeSeqKeyMatches(key,name){return nil,false}
            raw,k:=mapping.Apply(key);if !k{return nil,false};data,k:=raw.(*PredicateData);return data,k&&sourcePredicateDataKnown(data)
        }
        encoding:=o.encoding;if encoding!=w.data.prefix.encoding{return nil,false}
        cfg,k:=o.witness.config();if !k||cfg==nil{return nil,false}
        reporter,k:=o.witness.reporter(x.verifier);if !k||reporter==nil{return nil,false}
        data,k:=sourceFunctionDataConstruct(c,func_,pair.Value,fields,p,translator,predicateData,cfg,reporter);if !k{return nil,false}
        return scala21318treeseqmap.NewSourceValueTreeSeqPair(pair.Key,data)
    });if !k{return false}
    // Original package.toMap body Map.empty ++ completed List.
    if !o.witness.mapModule(){return false}
    result,k:=scala21318treeseqmap.EmptySourceValueTreeSeqMap().ConcatPairs(pairs,func(a,b any)(bool,bool){
        x,k:=a.(*FunctionData);if !k||!sourceFunctionDataInitialKnown(x){return false,false}
        y,k:=b.(*FunctionData);return x==y,k&&sourceFunctionDataInitialKnown(y)
    });if !k{return false}
    o.functionData=result
    // Original independent translator getter and functionData getter
    // for delayed assignment of the very same source Map owner.
    return sourceHeapTranslatorSetFunctionData(o.translator,o.functionData)&&sourceFunctionsSupporterKnown(x)
}
func sourceFunctionsSupporterUnits(x *DefaultFunctionsSupporterT)(sourcewriterlist.List[*silver.Function],bool){
    if !sourceFunctionsSupporterKnown(x){return sourcewriterlist.List[*silver.Function]{},false}
    // Actual Map.values.map(_.programFunction) source immutable List;
    // List.toSeq is identity on the retained result.
    return scala21318treeseqmap.SourceValueTreeSeqMapValuesMap(x.sourceFunctionsSupporter.functionData,func(raw any)(*silver.Function,bool){
        d,k:=raw.(*FunctionData);if !k||!sourceFunctionDataInitialKnown(d){return nil,false};return d.programFunction,true
    })
}
