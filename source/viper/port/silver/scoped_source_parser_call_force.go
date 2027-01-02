// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala962–980 selected domain call force producers,
// actual retained Map assertions and independent values fold.
// Caller stores Some(s3) between these two callbacks.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/rt"
)
type sourceParserCallSubKeyView struct{source scalachamp.Map[string,PType]}
type sourceParserCallRenameKeyView struct{source scalachamp.Map[string,string]}
func sourceParserDomainCallSubstitution(dtr *PTypeRenaming,ots PTypeSubstitution)(PTypeSubstitution,bool){
    o,known:=sourceParserRenamingFields(dtr);if !known{return nil,false}
    // Concrete source compact and promoted Map.map factories; keySet
    // equality below is selected immutable KeySet Set.equals/subsetOf.
    // Actual Map.mm.map with retained concrete map factory,
    // fresh input tuple and output tuple, immediate builder add.
    builder,known:=scalachamp.NewMapBuilder(sourceParserSubMapOps,o.mapping.Factory());if !known{return nil,false}
    if !o.mapping.Each(func(e scalachamp.MapEntry[string,string])bool{
        in:=&sourceParserRenamingBinding{e.Key,e.Value}
        key:=in.key
        v,k:=sourceParserSubstitutionGet(ots,in.value);if !k{return false}
        var value PType
        if v.IsDefined(){value=v.Get()}else{value=PTypeSubstitutionObj.DefaultType()}
        out:=&sourceParserSubBinding{key,value}
        return builder.Add(out.key,out.value)
    }){return nil,false}
    mapping:=&sourceParserSubMap{source:builder.Result()};mapping.self=mapping
    s3,known:=sourceNewParserTypeSubstitution(mapping,false);if !known{return nil,false}
    // Independent actual left keySet then right keySet views.
    product,known:=sourceParserSubProductOf(s3);if !known{return nil,false}
    actual,known:=sourceParserSubProductMap(product);if !known{return nil,false}
    left:=&sourceParserCallSubKeyView{actual}
    again,known:=sourceParserRenamingFields(dtr);if !known{return nil,false}
    right:=&sourceParserCallRenameKeyView{again.mapping}
    equal:=left.source.Len()==right.source.Len();valid:=true
    if equal{
        equal=left.source.Each(func(p scalachamp.MapEntry[string,PType])bool{
            has,k:=right.source.Contains(p.Key);if !k{valid=false;return false};return has
        })
    }
    if !valid{return nil,false}
    rt.Assert(equal,nil)
    // Actual separately repeated s3.m.forall, Tuple2 callback
    // and selected ground predicate before next.
    repeated,known:=sourceParserSubProductOf(s3);if !known{return nil,false}
    actual,known=sourceParserSubProductMap(repeated);if !known{return nil,false}
    valid=true
    ground:=actual.Each(func(p scalachamp.MapEntry[string,PType])bool{
        pair:=&sourceParserSubBinding{p.Key,p.Value}
        g,k:=sourceParserSelectedGround(pair.value);if !k{valid=false;return false};return g
    })
    if !valid{return nil,false}
    rt.Assert(ground,nil)
    return s3,true
}
type sourceParserCallRenameValues struct{source scalachamp.Map[string,string]}
func sourceParserDomainCallForceFold(dtr *PTypeRenaming,ots PTypeSubstitution)(PTypeSubstitution,bool){
    o,known:=sourceParserRenamingFields(dtr);if !known{return nil,false}
    view:=&sourceParserCallRenameValues{o.mapping}
    current:=ots
    if !view.source.Each(func(p scalachamp.MapEntry[string,string])bool{
        s:=p.Value
        actual,k:=sourceParserSubstitutionGet(current,s);if !k{return false}
        if actual.IsDefined(){return true}
        // Actual string overload add allocates fresh TypeVar before
        // selected add; default type is argument first, then body.
        value:=PTypeSubstitutionObj.DefaultType()
        next,k:=sourceParserSubstitutionAddSelected(current,sourceParserTypeVar(s),value)
        if !k||next==nil||next.self!=next{return false}
        if (next.left==nil)==(next.right==nil){return false}
        if next.left==nil{current=next.right}else{current=nil}
        return true
    }){return nil,false}
    return current,current!=nil
}
