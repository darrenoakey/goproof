// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala903–922 actual ordered independent merge tail.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceDeclarationClash struct{inner,outer PDeclaration}
func(x *sourceDeclarationMap)merge(inner *sourceDeclarationMap)(sourcewriterlist.List[*sourceDeclarationClash],bool){
    var no sourcewriterlist.List[*sourceDeclarationClash]
    if !x.known()||!inner.known()||x==inner{return no,false}
    // Complete original pair-producing mutable HashMap and all
    // filtered outer declarations first.
    if !x.mergeOuterRefs(inner){return no,false}
    // Actual independent map.decls.values.foreach, original class
    // checks in left-to-right short-circuit demand.
    values,k:=inner.decls.ValuesView();if !k{return no,false}
    if !values.ForEach(func(buf *sourceResolverBuffer[PDeclaration])bool{
        return buf.foreach(func(d PDeclaration)bool{
            if !sourcePNodeOwned(d){return false}
            if _,local:=d.(PLocalDeclaration);local{return true}
            if _,member:=d.(PMemberDeclaration);member&&inner.isMember{return true}
            if _,global:=d.(PGlobalDeclaration);global&&inner.isGlobal{return true}
            return x.newDecl(d)
        })
    }){return no,false}
    // Original map.refs.foreach fresh tuple then destination
    // by-name Buffer.empty and actual ArrayBuffer.addAll.
    if !inner.refs.ForEachPair(func(p *scalachamp.SourceMutableMapPair[string,*sourceResolverBuffer[PIdnUseName]])bool{
        key,rs:=p.Key(),p.Value()
        dest,k:=x.refs.GetOrElseUpdate(key,func()(*sourceResolverBuffer[PIdnUseName],bool){return sourceResolverEmptyBuffer[PIdnUseName](),true})
        return k&&dest.addAll(rs)
    }){return no,false}
    // Actual independent values.flatMap over collection AbstractIterable.
    // Its Iterable factory is immutable List, View.FlatMap knownSize0
    // fast path and then .toSeq retains the actual List result.
    unique,k:=inner.unique.ValuesView();if !k{return no,false}
    size,k:=unique.KnownSize();if !k{return no,false}
    if size==0{return sourcewriterlist.Nil[*sourceDeclarationClash](),true}
    i,k:=unique.Iterator();if !k{return no,false}
    return sourcewriterlist.FlatMapOptionIterator(i.Next,func(p *sourceDeclarationUniquePair)(sourceoption.Option[*sourceDeclarationClash],bool){
        no:=sourceoption.None[*sourceDeclarationClash]()
        if p==nil||!sourcePNodeOwned(p.declaration){return no,false}
        inScope,d:=p.inScope,p.declaration
        canUnique:=(sourceGlobalUnique(d)&&!inner.isGlobal)||(sourceMemberUnique(d)&&!inner.isMember)
        clash,k:=x.checkUnique(d,inScope&&canUnique);if !k{return no,false}
        // Original independent Option.map((d,_)) creates same
        // retained inner/outer values in fresh Tuple2 and Some.
        if clash.IsEmpty(){return no,true}
        return sourceoption.Some(&sourceDeclarationClash{d,clash.Get()}),true
    })
}
