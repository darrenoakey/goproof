// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original immutable MultiMap.empty/addBinding selected source.
package silicon
import "gobra-direct/viper/deps/scalachamp"
type sourceUserDomainUniqueSet struct{value scalachamp.Set[*DomainFun]}
type sourceUserDomainUniqueMap struct{self *sourceUserDomainUniqueMap;ops *scalachamp.MapOps[Sort,*sourceUserDomainUniqueSet];value scalachamp.Map[Sort,*sourceUserDomainUniqueSet];keys *sourceBuiltinKeyAuthority}
type sourceUserDomainUniqueEffects struct{self *sourceUserDomainUniqueEffects;keys *sourceBuiltinKeyAuthority;multiMapModule,emptyModule,mapModule,setModule func()bool}
func(w *sourceUserDomainUniqueEffects)known()bool{return w!=nil&&w.self==w&&w.keys.known()&&w.multiMapModule!=nil&&w.emptyModule!=nil&&w.mapModule!=nil&&w.setModule!=nil}
func sourceUserDomainUniqueMapKnown(m *sourceUserDomainUniqueMap,w *sourceUserDomainUniqueEffects)bool{return m!=nil&&m.self==m&&w.known()&&m.keys==w.keys&&m.ops!=nil&&m.value.Valid()}
func sourceUserDomainUniqueEmpty(w *sourceUserDomainUniqueEffects)(*sourceUserDomainUniqueMap,bool){
    if !w.known()||!w.multiMapModule()||!w.emptyModule()||!w.mapModule(){return nil,false}
    ops,k:=scalachamp.NewMapOps(w.keys.sorts,func(a,b *sourceUserDomainUniqueSet)(bool,bool){return a==b,a!=nil&&b!=nil&&a.value.Valid()&&b.value.Valid()});if !k{return nil,false}
    m,k:=scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory);if !k{return nil,false}
    x:=&sourceUserDomainUniqueMap{ops:ops,value:m,keys:w.keys};x.self=x;return x,true
}
func sourceUserDomainUniqueAdd(m *sourceUserDomainUniqueMap,key Sort,value *DomainFun,w *sourceUserDomainUniqueEffects)(*sourceUserDomainUniqueMap,bool){
    if !sourceUserDomainUniqueMapKnown(m,w)||!sourceSortKnown(key)||!sourceDomainFunKeyKnown(value){return nil,false}
    // Original outer map receiver, key ArrowAssoc, independent map
    // getOrElse with by-name Set.empty only on miss, then actual +.
    existing,k:=m.value.GetOrElse(key,func()(*sourceUserDomainUniqueSet,bool){
        if !w.setModule(){return nil,false}
        empty,k:=scalachamp.Empty(w.keys.functions,scalachamp.SetFactory);if !k{return nil,false}
        return &sourceUserDomainUniqueSet{value:empty},true
    });if !k||existing==nil||!existing.value.Valid(){return nil,false}
    next,same,k:=scalachamp.SourceSetInclIdentity(existing.value,value);if !k{return nil,false}
    result:=existing
    if !same{result=&sourceUserDomainUniqueSet{value:next}}
    // Original fresh key/result tuple then outer immutable Map.+.
    pair:=&struct{key Sort;value *sourceUserDomainUniqueSet}{key,result}
    updated,k:=m.value.Updated(pair.key,pair.value);if !k{return nil,false}
    out:=&sourceUserDomainUniqueMap{ops:m.ops,value:updated,keys:w.keys};out.self=out;return out,true
}
