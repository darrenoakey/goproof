// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Strategy.scala399/507 actual Map/Tuple2/Some recursion for selected
// String-only interpretation maps, no Node callback on scalar slots.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/rt")
func sourceInterpretationMapRewrite(m *sourceInterpretationMap)(*sourceInterpretationMap,bool){
    if !sourceInterpretationMapKnown(m){return nil,false}
    builder,k:=scalachamp.NewMapBuilder(sourceInterpretationMapOps,m.source.Factory());if !k{return nil,false}
    if !m.source.Each(func(e scalachamp.MapEntry[string,string])bool{
        p:=&sourceInterpretationBinding{e.Key,e.Value}
        // Original Tuple2 first and second rewrite: selected String
        // scalar fallback returns same source occurrence, no node rule.
        key:=p.key
        value:=p.value
        mapped:=&sourceInterpretationBinding{key,value}
        return builder.Add(mapped.key,mapped.value)
    }){return nil,false}
    return sourceInterpretationMapResult(builder.Result())
}
func sourceInterpretationOptionRewrite(o sourceoption.Option[*sourceInterpretationMap])(sourceoption.Option[*sourceInterpretationMap],bool){
    no:=sourceoption.None[*sourceInterpretationMap]()
    if !o.Known(){return no,false}
    if o.IsEmpty(){return no,true}
    m,k:=sourceInterpretationMapRewrite(o.Get());if !k{return no,false}
    return sourceoption.Some(m),true
}
func sourceBackendTypeRewriteSame(x *BackendType)bool{
    if !sourceBackendTypeKnown(x){return false}
    o:=x.sourceBackendType
    children:=x.Children();if len(children)!=2{return false}
    name,ok:=children[0].(string);if !ok||name!=o.name{return false}
    m,ok:=children[1].(rt.Map[string,string]);if !ok||m!=o.interpretations.native{return false}
    mapped,k:=sourceInterpretationMapRewrite(o.interpretations);if !k{return false}
    children=x.Children();if len(children)!=2{return false}
    current,ok:=children[0].(string);if !ok{return false}
    same,k:=SourceCauseStringEqual(current,name);if !k||!same{return false}
    m,ok=children[1].(rt.Map[string,string]);if !ok||m!=o.interpretations.native{return false}
    same,k=sourceInterpretationMapEqual(o.interpretations,mapped)
    return same&&k
}
