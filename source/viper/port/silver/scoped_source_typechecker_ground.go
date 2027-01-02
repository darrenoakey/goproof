// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala514–546 selected actual grounding source flow;
// default warning original formatter explicitly held.
package silver
import(
    "strings"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
var sourceParserGroundStringOps=func()*scalachamp.Ops[string]{
    ops,known:=sourceDeclarationMapKeys();if !known{return nil};return ops
}()
func sourceParserLeafFreeSet(t PType)(scalachamp.Set[string],bool){
    var no scalachamp.Set[string]
    if !sourceParserSubLeafKnown(t){return no,false}
    if _,ok:=sourceParserCollectionClass(t);ok{return sourceParserCollectionFreeSet(t,sourceParserLeafFreeSet)}
    if d,ok:=t.(*PDomainType);ok{return sourceParserPopulatedDomainFreeSet(d)}
    // Selected primitive leaf original subNodes.flatMap(...).toSet Nil.
    first,known:=scalachamp.Empty(sourceParserGroundStringOps,scalachamp.SetFactory);if !known{return no,false}
    free:=sourceoption.None[string]()
    // Actual freeTypeVariableName.toSet then union.
    second,known:=scalachamp.Empty(sourceParserGroundStringOps,scalachamp.SetFactory);if !known{return no,false}
    if !free.IsEmpty(){second,known=second.Add(free.Get());if !known{return no,false}}
    result,_,known:=scalachamp.Concat(first,second)
    return result,known
}
func sourceParserAncestorDomain(n PNode)(sourceoption.Option[*PDomain],bool){
    no:=sourceoption.None[*PDomain]()
    owner,known:=sourcePNodeLinks(n);if !known{return no,false}
    current:=owner.parent
    active:=make(map[PNode]bool)
    // Original getParent then ClassTag runtimeClass.isInstance
    // of actual p.get. Repeated p.get on loop body before getParent.
    for !current.IsEmpty(){
        v:=current.Get()
        if _,ok:=v.(*PDomain);ok{break}
        actual:=current.Get()
        if active[actual]{return no,false};active[actual]=true
        links,known:=sourcePNodeLinks(actual);if !known{return no,false}
        current=links.parent
    }
    // Original final Option.map cast fresh Some only present.
    if current.IsEmpty(){return no,true}
    d,ok:=current.Get().(*PDomain);if !ok{return no,false}
    return sourceoption.Some(d),true
}
func sourceTypeCheckerGroundSelected(x *TypeChecker,e PExp,pts PTypeSubstitution)(PTypeSubstitution,bool){
    if _,known:=sourceTypeCheckerFields(x);!known||!sourcePNodeOwned(e){return nil,false}
    product,known:=sourceParserSubProductOf(pts);if !known{return nil,false}
    if product.positive==nil{return pts,true}
    // Original full generic Map.flatMap to List before foldLeft.
    free,known:=sourcewriterlist.FlatMapMapSetQualified(product.positive.source,func(kv scalachamp.MapEntry[string,PType])(scalachamp.Set[string],bool){
        var no scalachamp.Set[string]
        pair:=&sourceParserSubBinding{kv.Key,kv.Value}
        set,k:=sourceParserLeafFreeSet(pair.value);if !k{return no,false}
        // Actual independent pts.m.keySet and Set.&~ filterNot.
        keys:=product.positive.source
        return set.Filter(func(key string)(bool,bool){return keys.Contains(key)},true)
    });if !known{return nil,false}
    current:=pts
    if !sourcewriterlist.Forall(free,func(fv string)bool{
        var chosen PType=TypeHelper.Int()
        domain,known:=sourceParserAncestorDomain(x.curMember);if !known{return false}
        if !domain.IsEmpty(){
            d:=domain.Get()
            prefix:=d.Idndef().Name()+PTypeVar.DomainNameSep()
            if strings.HasPrefix(fv,prefix){
                // Independent repeated domain identifier demand,
                // selected valid UTF8 prefix is exact UTF16 span.
                tvName:=fv[len(d.Idndef().Name())+1:]
                if strings.Contains(tvName,PTypeVar.Sep()){
                    tvName=tvName[:strings.Index(tvName,PTypeVar.Sep())]
                }
                vars,k:=sourcePDomainTypVars(d);if !k{return false}
                if !sourcewriterlist.Forall(vars,func(v *PTypeVarDecl)bool{return v.Idndef().Name()!=tvName}){
                    chosen=sourceParserTypeVar(tvName)
                }
            }
        }
        equal,known:=sourceParserSelectedTypeEqual(chosen,TypeHelper.Int());if !known{return false}
        // Actual warning branch formats source parser Type.pretty
        // and FastMessaging(error=false); not yet qualified.
        if equal{return false}
        next,known:=sourceParserSubstitutionAddSelected(current,sourceParserTypeVar(fv),chosen);if !known{return false}
        option,known:=next.toOption();if !known||option.IsEmpty(){return false}
        current=option.Get();return true
    }){return nil,false}
    return current,true
}
