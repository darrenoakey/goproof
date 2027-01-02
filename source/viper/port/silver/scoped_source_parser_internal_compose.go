// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala679–698 actual selected internal compose.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceParserSubProductMap(o sourceParserSubProduct)(scalachamp.Map[string,PType],bool){
    if o.positive!=nil{return o.positive.source,true}
    return scalachamp.EmptyMap(sourceParserSubMapOps,scalachamp.SmallMapFactory)
}
func sourceParserSubstitutionMapPairs(s,substitute PTypeSubstitution)(sourcewriterlist.List[*sourceParserSubBinding],bool){
    var no sourcewriterlist.List[*sourceParserSubBinding]
    o,known:=sourceParserSubProductOf(s);if !known{return no,false}
    if o.positive==nil{return sourcewriterlist.Nil[*sourceParserSubBinding](),true}
    // Actual generic map[B] strict List output, fresh input/output
    // tuple and source substitution callback before next.
    return sourcewriterlist.MapEntriesQualified(o.positive.source,func(e scalachamp.MapEntry[string,PType])(*sourceParserSubBinding,bool){
        in:=&sourceParserSubBinding{e.Key,e.Value}
        key:=in.key
        value,known:=sourceParserSelectedSubstitute(in.value,substitute);if !known{return nil,false}
        return &sourceParserSubBinding{key,value},true
    })
}
func sourceParserInternalCompose(x *PTypeSubstitutionInternal,other PTypeSubstitution)(*sourceParserInternalEither,bool){
    o,known:=sourceParserInternalFields(x);if !known{return nil,false}
    rhs,known:=sourceParserSubProductOf(other);if !known{return nil,false}
    if rhs.positive==nil{return sourceParserInternalRight(x),true}
    lhs,known:=sourceParserSubProductOf(o.m);if !known{return nil,false}
    left,known:=sourceParserSubProductMap(lhs);if !known{return nil,false}
    right,known:=sourceParserSubProductMap(rhs);if !known{return nil,false}
    // Actual independent keySet views and left.intersect before
    // separate exists callback and, only if needed, fresh find.
    shared,known:=scalachamp.SourceMapKeySetIntersection(left,right);if !known{return nil,false}
    mismatch:=func(key string)(bool,bool){
        a,k:=sourceParserSubstitutionGet(o.m,key);if !k||a.IsEmpty(){return false,false}
        av:=a.Get()
        b,k:=sourceParserSubstitutionGet(other,key);if !k||b.IsEmpty(){return false,false}
        equal,k:=sourceParserSelectedTypeEqual(av,b.Get());return !equal,k
    }
    anyBad:=false
    known=true
    shared.Each(func(key string)bool{
        bad,k:=mismatch(key);if !k{known=false;return false}
        if bad{anyBad=true;return false};return true
    })
    if !known{return nil,false}
    if anyBad{
        found:=sourceoption.None[string]()
        shared.Each(func(key string)bool{
            bad,k:=mismatch(key);if !k{known=false;return false}
            if bad{found=sourceoption.Some(key);return false};return true
        })
        if !known||found.IsEmpty(){return nil,false}
        key:=found.Get()
        a,k:=sourceParserSubstitutionGet(o.m,key);if !k||a.IsEmpty(){return nil,false}
        av:=a.Get()
        b,k:=sourceParserSubstitutionGet(other,key);if !k||b.IsEmpty(){return nil,false}
        return sourceParserInternalLeft(&sourceParserTypePair{av,b.Get()}),true
    }
    first,known:=sourceParserSubstitutionMapPairs(o.m,other);if !known{return nil,false}
    second,known:=sourceParserSubstitutionMapPairs(other,o.m);if !known{return nil,false}
    combined:=sourcewriterlist.Concat(first,second)
    mapping,known:=sourceNewParserSubMap(combined);if !known{return nil,false}
    next,known:=sourceNewParserTypeSubstitution(mapping,false);if !known{return nil,false}
    result,known:=sourceNewParserInternal(next,o.added);if !known{return nil,false}
    return sourceParserInternalRight(result),true
}
