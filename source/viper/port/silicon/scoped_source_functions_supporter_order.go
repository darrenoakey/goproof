// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original FunctionsSupporter.analyze program/order/heights prefix.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scallop";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceFunctionHeightKey=scala21318treeseqmap.SourceTreeSeqKey
type sourceFunctionHeightPair=scalachamp.SourceMapPair[sourceFunctionHeightKey,int32]
type sourceFunctionsSupporterOrderEffects struct{
    self *sourceFunctionsSupporterOrderEffects
    heights *silver.ScopedSourceFunctionsHeightsWitness
    alternative func(*Config)(*scallop.SourceScallopOption[bool],bool)
}
func(w *sourceFunctionsSupporterOrderEffects)known()bool{
    return w!=nil&&w.self==w&&w.heights!=nil&&w.heights.Named!=nil&&w.heights.Named.NameOccurrence!=nil&&w.heights.Named.JavaHash!=nil&&w.heights.Named.JavaEqual!=nil&&w.alternative!=nil
}
func sourceFunctionsSupporterOrderOps(w *sourceFunctionsSupporterOrderEffects)(*scalachamp.MapOps[sourceFunctionHeightKey,int32],bool){
    if !w.known(){return nil,false}
    keys,k:=scalachamp.NewOps(func(v sourceFunctionHeightKey)(uint32,bool){
        h,k:=w.heights.Named.JavaHash(v);if !k{return 0,false}
        logical,k:=scala21318treeseqmap.SourceTreeSeqKeyLogicalHash(v);return h,k&&h==logical
    },func(a,b sourceFunctionHeightKey)(bool,bool){
        eq,k:=w.heights.Named.JavaEqual(a,b);if !k{return false,false}
        logical,k:=scala21318treeseqmap.SourceTreeSeqKeyEqual(a,b);return eq,k&&eq==logical
    },scala21318treeseqmap.SourceTreeSeqKeySame);if !k{return nil,false}
    return scalachamp.NewMapOps(keys,func(a,b int32)(bool,bool){return false,false})
}
func sourceFunctionsSupporterFunctionOrder(p *silver.Program,w *sourceFunctionsSupporterOrderEffects)(scalachamp.Map[sourceFunctionHeightKey,int32],bool){
    var no scalachamp.Map[sourceFunctionHeightKey,int32]
    fields,k:=silver.ScopedSourceProgramFieldsOf(p);if !k{return no,false}
    // Original full zipWithIndex before independent complete map of
    // fresh (function.name,index) tuples.
    indexed,k:=sourcewriterlist.ZipWithIndexQualified(fields.Functions);if !k{return no,false}
    pairs,k:=sourcewriterlist.MapQualified(indexed,func(p *sourcewriterlist.SourceIndexedPair[*silver.Function])(*sourceFunctionHeightPair,bool){
        name:=p.Value.Name();key,k:=w.heights.Named.NameOccurrence(p.Value,name);if !k||!scala21318treeseqmap.SourceTreeSeqKeyMatches(key,name){return nil,false}
        return &sourceFunctionHeightPair{Key:key,Value:p.Index},true
    });if !k{return no,false}
    // Original immutable Map.from empty guard then fresh builder before
    // actual source List iterator and each original binding.
    ops,k:=sourceFunctionsSupporterOrderOps(w);if !k{return no,false}
    if pairs.IsEmpty(){return scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)}
    builder,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k{return no,false}
    it,k:=sourcewriterlist.NewSourceListIterator(pairs);if !k{return no,false}
    for{
        more,k:=it.HasNext();if !k{return no,false};if !more{break}
        p,k:=it.Next();if !k||p==nil||!builder.Add(p.Key,p.Value){return no,false}
    }
    return builder.Result(),true
}
func sourceFunctionsSupporterHeightMapToSeq(m scalachamp.Map[sourceFunctionHeightKey,int32])(sourcewriterlist.List[*sourceFunctionHeightPair],bool){
    var no sourcewriterlist.List[*sourceFunctionHeightPair]
    if !m.Valid(){return no,false}
    // Original immutable Seq.from -> List.from knownSize==0 skips
    // iterator; otherwise actual Map tuple iterator in concrete order.
    if m.Len()==0{return sourcewriterlist.Nil[*sourceFunctionHeightPair](),true}
    it,k:=scalachamp.NewSourceMapPairIterator(m);if !k{return no,false}
    return sourcewriterlist.FromIteratorQualified(func()(*sourceFunctionHeightPair,bool,bool){
        more,k:=it.HasNext();if !k||!more{return nil,more,k};v,k:=it.Next();return v,true,k
    })
}
type sourceFunctionsSupporterSortKey struct{height,negativeOrder int32}
func sourceFunctionsSupporterSortHeights(input sourcewriterlist.List[*sourceFunctionHeightPair],order scalachamp.Map[sourceFunctionHeightKey,int32])(sourcewriterlist.List[*sourceFunctionHeightPair],bool){
    var no sourcewriterlist.List[*sourceFunctionHeightPair]
    known:=true
    key:=func(p *sourceFunctionHeightPair)(*sourceFunctionsSupporterSortKey,bool){
        if p==nil{return nil,false};height:=p.Value
        i,k:=order.ApplyQualified(p.Key);if !k{return nil,false}
        return &sourceFunctionsSupporterSortKey{height,-i},true
    }
    // Original Ordering.by evaluates the complete left key then the
    // complete right key, even when heights differ, before Tuple2 order.
    sorted,k:=sourcewriterlist.Sorted(input,func(a,b *sourceFunctionHeightPair)int{
        if !known{return 0}
        x,k:=key(a);if !k{known=false;return 0};y,k:=key(b);if !k{known=false;return 0}
        if x.height<y.height{return -1};if x.height>y.height{return 1}
        if x.negativeOrder<y.negativeOrder{return -1};if x.negativeOrder>y.negativeOrder{return 1};return 0
    });if !known||!k{return no,false}
    return sourcewriterlist.Reverse(sorted),true
}
func sourceFunctionsSupporterAnalyzeOrder(x *DefaultFunctionsSupporterT,p *silver.Program,w *sourceFunctionsSupporterOrderEffects)(sourcewriterlist.List[*sourceFunctionHeightPair],bool){
    var no sourcewriterlist.List[*sourceFunctionHeightPair]
    if !sourceFunctionsSupporterKnown(x)||!w.known(){return no,false}
    // Original first this.program assignment before actual order expression.
    x.program=p
    order,k:=sourceFunctionsSupporterFunctionOrder(p,w);if !k{return no,false}
    // Original Functions module receiver before actual alternative config argument.
    if !silver.ScopedSourceFunctionsHeightsModule(w.heights){return no,false}
    cfg,k:=x.sourceFunctionsSupporter.witness.config();if !k||cfg==nil{return no,false}
    option,k:=w.alternative(cfg);if !k||option==nil{return no,false}
    alternative,k:=option.ToOption();if !k||alternative.IsEmpty(){return no,false}
    heights,k:=silver.ScopedSourceFunctionsHeights(p,alternative.Get(),w.heights);if !k{return no,false}
    seq,k:=sourceFunctionsSupporterHeightMapToSeq(heights);if !k{return no,false}
    return sourceFunctionsSupporterSortHeights(seq,order)
}
