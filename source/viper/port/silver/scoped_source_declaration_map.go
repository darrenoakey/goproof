// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala869–894/926–937 actual DeclarationMap constructor,
// checkUnique, backward newDecl, newRef and clear selected source state.
package silver
import(
    "unicode/utf8"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceDeclarationUniquePair struct{
    inScope bool
    declaration PDeclaration
}
type sourceDeclarationMap struct{
    self *sourceDeclarationMap
    decls *scalachamp.SourceMutableLookupMap[string,*sourceResolverBuffer[PDeclaration]]
    unique *scalachamp.SourceMutableLookupMap[string,*sourceDeclarationUniquePair]
    refs *scalachamp.SourceMutableLookupMap[string,*sourceResolverBuffer[PIdnUseName]]
    isMember,isGlobal bool
}
func sourceDeclarationMapKeys()(*scalachamp.Ops[string],bool){
    return scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,func(a,b string)(bool,bool){
        return a==b,utf8.ValidString(a)&&utf8.ValidString(b)
    },func(a,b string)(bool,bool){return false,false})
}
func sourceNewDeclarationMap(isMember,isGlobal bool)(*sourceDeclarationMap,bool){
    keys,known:=sourceDeclarationMapKeys();if !known{return nil,false}
    decls,known:=scalachamp.NewSourceMutableLookupMap[string,*sourceResolverBuffer[PDeclaration]](keys);if !known{return nil,false}
    unique,known:=scalachamp.NewSourceMutableLookupMap[string,*sourceDeclarationUniquePair](keys);if !known{return nil,false}
    refs,known:=scalachamp.NewSourceMutableLookupMap[string,*sourceResolverBuffer[PIdnUseName]](keys);if !known{return nil,false}
    x:=&sourceDeclarationMap{decls:decls,unique:unique,refs:refs,isMember:isMember,isGlobal:isGlobal}
    x.self=x;return x,true
}
func(x *sourceDeclarationMap)known()bool{
    return x!=nil&&x.self==x&&x.decls!=nil&&x.unique!=nil&&x.refs!=nil
}
func sourceDeclarationMapGet[V any](m *scalachamp.SourceMutableLookupMap[string,V],name string)(sourceoption.Option[V],bool){
    no:=sourceoption.None[V]()
    v,found,known:=m.Get(name);if !known{return no,false}
    if !found{return no,true}
    return sourceoption.Some(v),true
}
// Original Option.map(_._1 && _._2.isInstanceOf[...]).getOrElse(false).
func sourceDeclarationUniqueMap(uniq sourceoption.Option[*sourceDeclarationUniquePair],test func(PDeclaration)bool)bool{
    result:=sourceoption.None[bool]()
    if !uniq.IsEmpty(){
        p:=uniq.Get()
        result=sourceoption.Some(p.inScope&&test(p.declaration))
    }
    if result.IsEmpty(){return false}
    return result.Get()
}
func sourceGlobalUnique(d PDeclaration)bool{_,ok:=d.(PGlobalUniqueDeclaration);return ok}
func sourceMemberUnique(d PDeclaration)bool{_,ok:=d.(PMemberUniqueDeclaration);return ok}
func sourceScopeUnique(d PDeclaration)bool{_,ok:=d.(PScopeUniqueDeclaration);return ok}
func(x *sourceDeclarationMap)checkUnique(decl PDeclaration,canUnique bool)(sourceoption.Option[PDeclaration],bool){
    no:=sourceoption.None[PDeclaration]()
    if !x.known()||!sourcePNodeOwned(decl){return no,false}
    name:=decl.Idndef().Name()
    uniq,known:=sourceDeclarationMapGet(x.unique,name);if !known{return no,false}
    if !uniq.IsEmpty(){
        p:=uniq.Get()
        if p==nil||!sourcePNodeOwned(p.declaration){return no,false}
    }
    uniqGlobal:=sourceDeclarationUniqueMap(uniq,sourceGlobalUnique)
    uniqMember:=uniqGlobal||sourceDeclarationUniqueMap(uniq,sourceMemberUnique)
    uniqScope:=uniqMember||sourceDeclarationUniqueMap(uniq,sourceScopeUnique)
    update:=func()bool{return x.unique.AddOne(name,&sourceDeclarationUniquePair{canUnique,decl})}
    // Original Scala guarded patterns fall through independently.
    if sourceGlobalUnique(decl)&&canUnique{
        if !update(){return no,false}
    }else if sourceMemberUnique(decl)&&!uniqGlobal&&canUnique{
        if !update(){return no,false}
    }else if sourceScopeUnique(decl)&&!uniqMember&&canUnique{
        if !update(){return no,false}
    }else if uniqScope{
    }else{
        if !update(){return no,false}
        return no,true
    }
    // Independent original uniq.map(_._2) after selected update.
    if uniq.IsEmpty(){return no,true}
    return sourceoption.Some(uniq.Get().declaration),true
}
func(x *sourceDeclarationMap)newDecl(decl PDeclaration)bool{
    if !x.known()||!sourcePNodeOwned(decl){return false}
    name:=decl.Idndef().Name()
    if _,backward:=decl.(PBackwardDeclaration);backward{
        refs,known:=sourceDeclarationMapGet(x.refs,name);if !known{return false}
        if !refs.IsEmpty(){
            if !refs.Get().foreach(func(r PIdnUseName)bool{return sourceIdnUseNewDecl(r,decl)}){return false}
        }
    }
    buf,known:=x.decls.GetOrElseUpdate(name,func()(*sourceResolverBuffer[PDeclaration],bool){return sourceResolverEmptyBuffer[PDeclaration](),true})
    if !known||!buf.known(){return false}
    if _,override:=decl.(POverridesDeclaration);override{
        if !buf.clear(){return false}
    }
    return buf.addOne(decl)
}
func(x *sourceDeclarationMap)newRef(ref PIdnUseName)bool{
    if !x.known(){return false}
    if _,known:=sourceIdnUseFields(ref);!known{return false}
    declarations,known:=sourceDeclarationMapGet(x.decls,ref.Name());if !known{return false}
    // Original Option.toSeq is immutable List then original strict
    // flatten of selected ArrayBuffer, independent foreach afterwards.
    optional:=sourcewriterlist.Nil[*sourceResolverBuffer[PDeclaration]]()
    if !declarations.IsEmpty(){optional=sourcewriterlist.Literal(declarations.Get())}
    if !sourcewriterlist.Forall(optional,func(b *sourceResolverBuffer[PDeclaration])bool{return b.known()}){return false}
    flat:=sourcewriterlist.FlatMapProjected(optional,func(b *sourceResolverBuffer[PDeclaration])[]PDeclaration{return b.data[:b.size]})
    if !sourcewriterlist.Forall(flat,func(d PDeclaration)bool{return sourceIdnUseNewDecl(ref,d)}){return false}
    // Independent second name getter before by-name default.
    refs,known:=x.refs.GetOrElseUpdate(ref.Name(),func()(*sourceResolverBuffer[PIdnUseName],bool){return sourceResolverEmptyBuffer[PIdnUseName](),true})
    return known&&refs.addOne(ref)
}
func(x *sourceDeclarationMap)clear()bool{
    if !x.known(){return false}
    x.decls.Clear();x.unique.Clear();x.refs.Clear()
    return true
}
