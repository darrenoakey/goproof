// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala896–902 actual first merge map pair-builder,
// mutable ArrayBuffer source key value law and completed filtered refs.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceResolverDeclarationBufferHash(b *sourceResolverBuffer[PDeclaration])(uint32,bool){
    if !b.known(){return 0,false}
    // Actual Seq.hashCode -> MurmurHash3.indexedSeqHash. Length
    // captured before all ordered indexed hash demands.
    n:=b.size
    hashes:=make([]uint32,n)
    for i:=0;i<n;i++{
        h,k:=sourceResolverDeclarationHash(b.data[i]);if !k{return 0,false}
        hashes[i]=h
    }
    return scalavalue.ScalaStrictSeqValueHash(hashes),true
}
func sourceResolverDeclarationBufferEqual(a,b *sourceResolverBuffer[PDeclaration])(bool,bool){
    if !a.known()||!b.known(){return false,false}
    // Original Seq.equals self and Seq.sameElements knownSize guard.
    if a==b{return true,true}
    n,m:=a.size,b.size
    if n!=m{return false,true}
    if n==0{return true,true}
    expectedA,expectedB:=a.mutation,b.mutation
    for i:=0;i<n;i++{
        if a.mutation!=expectedA||b.mutation!=expectedB{return false,false}
        // Original Iterator.sameElements advances left then right
        // before query-first source case product comparison.
        x,y:=a.data[i],b.data[i]
        same,k:=sourceResolverDeclarationEqual(x,y);if !k||!same{return same,k}
    }
    if a.mutation!=expectedA||b.mutation!=expectedB{return false,false}
    return true,true
}
type sourceDeclarationRefPair struct{
    declarations *sourceResolverBuffer[PDeclaration]
    refs *sourceResolverBuffer[PIdnUseName]
}
func(x *sourceDeclarationMap)mergeOuterRefs(inner *sourceDeclarationMap)bool{
    if !x.known()||!inner.known()||x==inner{return false}
    // Original HashMap.flatMap(pair-producing overload) actually
    // creates a mutable HashMap keyed by ArrayBuffer value, not
    // a List of pairs; equal buffers collide/replace in source order.
    ops,k:=scalachamp.NewOps(sourceResolverDeclarationBufferHash,sourceResolverDeclarationBufferEqual,func(a,b *sourceResolverBuffer[PDeclaration])(bool,bool){return false,false})
    if !k{return false}
    pairs,k:=scalachamp.NewSourceMutableLookupMap[*sourceResolverBuffer[PDeclaration],*sourceResolverBuffer[PIdnUseName]](ops);if !k{return false}
    // StrictOptimizedMapOps.flatMap -> iterator then builder.addAll
    // for each actual Option. Complete all callbacks before foreach.
    if !inner.refs.IteratePairs(func(r *scalachamp.SourceMutableMapPair[string,*sourceResolverBuffer[PIdnUseName]])bool{
        ds,k:=sourceDeclarationMapGet(x.decls,r.Key());if !k{return false}
        result:=sourceoption.None[*sourceDeclarationRefPair]()
        if !ds.IsEmpty(){
            decls,refs:=ds.Get(),r.Value()
            if !decls.known()||!refs.known(){return false}
            result=sourceoption.Some(&sourceDeclarationRefPair{decls,refs})
        }
        if result.IsEmpty(){return true}
        p:=result.Get()
        return pairs.AddOne(p.declarations,p.refs)
    }){return false}
    // Actual HashMap.foreach fresh Tuple2, complete strict ArrayBuffer
    // filter before any selected prepend and independent ds.toSeq.
    return pairs.ForEachPair(func(pair *scalachamp.SourceMutableMapPair[*sourceResolverBuffer[PDeclaration],*sourceResolverBuffer[PIdnUseName]])bool{
        ds,rs:=pair.Key(),pair.Value()
        selected,k:=rs.filter(func(r PIdnUseName)(bool,bool){
            declared,k:=sourceIdnUseDecls(r);if !k{return false,false}
            return sourcewriterlist.Forall(declared,func(d PDeclarationInner)bool{
                _,overrides:=d.(POverridesDeclaration);return !overrides
            }),true
        });if !k{return false}
        return selected.foreach(func(r PIdnUseName)bool{
            dsSeq,k:=ds.toSeq();if !k{return false}
            widened,k:=sourcewriterlist.CovariantView[PDeclaration,PDeclarationInner](dsSeq)
            return k&&sourceIdnUsePrepend(r,widened)
        })
    })
}
