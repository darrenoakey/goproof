// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DefaultSetsContributor independent map ground collect/flatten.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/silver")
type sourceMapGroundSetPair struct{value scalachamp.Set[silver.GenericType]}
func sourceMapGroundSetPairKnown(p *sourceMapGroundSetPair)bool{return p!=nil&&p.value.Valid()&&p.value.Factory()==scalachamp.SetFactory&&p.value.Len()>0&&p.value.Len()<=2}
func sourceMapGroundSetPairOps()(*scalachamp.Ops[*sourceMapGroundSetPair],bool){
    return scalachamp.NewOps(func(p *sourceMapGroundSetPair)(uint32,bool){if !sourceMapGroundSetPairKnown(p){return 0,false};return scalachamp.SourceCompactSetValueHash(p.value)},func(p,q *sourceMapGroundSetPair)(bool,bool){if !sourceMapGroundSetPairKnown(p)||!sourceMapGroundSetPairKnown(q){return false,false};if p==q{return true,true};return scalachamp.SourceCompactSetValueEqual(p.value,q.value)},func(p,q *sourceMapGroundSetPair)(bool,bool){return p==q,sourceMapGroundSetPairKnown(p)&&sourceMapGroundSetPairKnown(q)})
}
func sourceBuiltinMapGroundSets(program *silver.Program,w *sourceBuiltinAnalyzeEffects)(scalachamp.Set[silver.GenericType],bool){
    var no scalachamp.Set[silver.GenericType]
    if !w.known(){return no,false}
    src,k:=w.ground.GroundTypeInstances(program);if !k{return no,false}
    op,k:=sourceMapGroundSetPairOps();if !k{return no,false}
    collected,k:=scalachamp.SourceSetCollectActual(src,op,func(t silver.Type)(*sourceMapGroundSetPair,bool,bool){
        if !silver.ScopedSourceBuiltinTypeKnown(t){return nil,false,false}
        if _,yes:=t.(*silver.MapType);!yes{return nil,false,true}
        key,value,k:=silver.ScopedSourceBuiltinMapTypeElements(t);if !k{return nil,true,false}
        left,k:=silver.ScopedSourceBuiltinSetType(key);if !k{return nil,true,false}
        right,k:=silver.ScopedSourceBuiltinSetType(value);if !k{return nil,true,false}
        // Original complete two Set literal argument values before
        // actual immutable Set factory/builder and insertion order.
        b,k:=scalachamp.NewBuilder(w.groundTypes.keys,scalachamp.SetFactory);if !k||!b.Add(left)||!b.Add(right){return nil,true,false}
        p:=&sourceMapGroundSetPair{value:b.Result()};return p,true,sourceMapGroundSetPairKnown(p)
    });if !k{return no,false}
    // Original independent Set.flatten via concrete factory flatMap.
    return scalachamp.FlatMapSetIterator(collected,w.groundTypes.keys,func(p *sourceMapGroundSetPair)(scalachamp.Set[silver.GenericType],bool){if !sourceMapGroundSetPairKnown(p){return no,false};return p.value,true})
}
func sourceBuiltinOrderedConcatGroundSets(left *sourceBuiltinOrderedSet[silver.GenericType],right scalachamp.Set[silver.GenericType])(*sourceBuiltinOrderedSet[silver.GenericType],bool){
    if !left.known()||!right.Valid(){return nil,false}
    result:=left
    it,k:=scalachamp.NewSourceSetIterator(right);if !k{return nil,false}
    for{more,k:=it.HasNext();if !k{return nil,false};if !more{return result,true};v,k:=it.Next();if !k{return nil,false};result,k=result.incl(v);if !k{return nil,false}}
}
