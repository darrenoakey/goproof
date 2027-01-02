// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original ParseAst.scala361–441 actual DomainType args, valid/ground,
// free variable name and independent eager subNodes traversal.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceParserSubLeafKnownActive(t PType,active map[PType]bool)bool{
    if !sourcePNodeOwned(t)||active[t]{return false}
    active[t]=true;defer delete(active,t)
    if _,ok:=sourceParserCollectionClass(t);ok{
        p,k:=sourceParserCollectionProductOf(t);if !k{return false}
        return sourcewriterlist.Forall(p.owner.args,func(a PType)bool{return sourceParserSubLeafKnownActive(a,active)})
    }
    if d,ok:=t.(*PDomainType);ok{
        o,k:=sourceParsedDomainProduct(d);if !k{return false}
        return sourcewriterlist.Forall(o.typeArguments,func(a PType)bool{return sourceParserSubLeafKnownActive(a,active)})
    }
    _,k:=sourceParserSimpleTypeTag(t);return k
}
func sourceParserDomainForall(t *PDomainType,f func(PType)(bool,bool))(bool,bool){
    args,k:=sourceParsedDomainTypeArgs(t);if !k{return false,false}
    known:=true
    result:=sourcewriterlist.Forall(args,func(a PType)bool{
        yes,k:=f(a);if !k{known=false;return false};return yes
    })
    return result,known
}
func sourceParserPopulatedDomainValid(t *PDomainType)(bool,bool){
    if !sourceParserSubLeafKnown(t){return false,false}
    if !(t.IsTypeVar()||t.Kind()==DomainObj||t.Kind()==Undeclared){return false,true}
    return sourceParserDomainForall(t,sourceParserSubLeafValid)
}
func sourceParserPopulatedDomainGround(t *PDomainType)(bool,bool){
    if !sourceParserSubLeafKnown(t){return false,false}
    all,k:=sourceParserDomainForall(t,sourceParserSelectedGround);if !k||!all{return all,k}
    if !t.IsTypeVar(){return true,true}
    return !PTypeVar.IsFreePTVName(t.Domain().Name()),true
}
func sourceParserPopulatedDomainFreeName(t *PDomainType)(sourceoption.Option[string],bool){
    no:=sourceoption.None[string]()
    if !sourceParserSubLeafKnown(t){return no,false}
    if t.IsTypeVar()&&PTypeVar.IsFreePTVName(t.Domain().Name()){return sourceoption.Some(t.GenericName()),true}
    return no,true
}
func sourceParserPopulatedDomainExistsFree(t *PDomainType,p func(string)(bool,bool))(bool,bool){
    name,k:=sourceParserPopulatedDomainFreeName(t);if !k{return false,false}
    if name.IsDefined(){yes,k:=p(name.Get());if !k||yes{return yes,k}}
    sub,k:=sourceParsedDomainTypeEager(t,true);if !k{return false,false}
    known:=true
    found:=!sourcewriterlist.Forall(sub,func(a PType)bool{
        yes,k:=sourceParserSubLeafExistsFree(a,p);if !k{known=false;return false};return !yes
    })
    return found&&known,known
}
func sourceParserPopulatedDomainFreeSet(t *PDomainType)(scalachamp.Set[string],bool){
    var no scalachamp.Set[string]
    if !sourceParserSubLeafKnown(t){return no,false}
    sub,k:=sourceParsedDomainTypeEager(t,true);if !k{return no,false}
    // Original subNodes.flatMap/free Set iteration then independent toSet.
    flat,k:=sourcewriterlist.FlatMapListSetQualified(sub,sourceParserLeafFreeSet);if !k{return no,false}
    builder,k:=scalachamp.NewBuilder(sourceParserGroundStringOps,scalachamp.SetFactory);if !k{return no,false}
    if !sourcewriterlist.Forall(flat,builder.Add){return no,false}
    first:=builder.Result()
    name,k:=sourceParserPopulatedDomainFreeName(t);if !k{return no,false}
    second,k:=scalachamp.Empty(sourceParserGroundStringOps,scalachamp.SetFactory);if !k{return no,false}
    if name.IsDefined(){second,k=second.Add(name.Get());if !k{return no,false}}
    result,_,k:=scalachamp.Concat(first,second)
    return result,k
}
