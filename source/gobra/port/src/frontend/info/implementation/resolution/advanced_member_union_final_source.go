// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Gobra AdvancedMemberSet.scala union at
// baa53cceb32035d0edf36bad9f132a92a16d8d06; Scala 2.13.18 Map.from,
// Set.concat and IterableOps.flatten/Option.option2Iterable.
// Private prepared collection carrier, never an ordinary AdvancedMemberSet.
package resolution

import (
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
)

// PrepareAdvancedMemberSetUnion is the admitted source AdvancedMemberSet
// union, using the one retained name/record domain of both operands.
// Each actual member and embedded path must have a reviewed product law;
// unsupported product, alias comparison or collection operation is unknown,
// not a successful union or a source duplicate diagnostic.
func PrepareAdvancedMemberSetUnion[M st.TypeMember](left,right *PreparedAdvancedMemberSet[M],
    admitMember func(M)bool, memberHash func(M)(uint32,bool),memberEqual func(M,M)(bool,bool),
    admitEmbedded func(*st.Embbed)bool, embeddedHash func(*st.Embbed)(uint32,bool),embeddedEqual func(*st.Embbed,*st.Embbed)(bool,bool),
) (*PreparedAdvancedMemberSet[M],bool) {
    law:=preparedMemberUnionProductLaw[M]{admitMember:admitMember,memberHash:memberHash,memberEqual:memberEqual,
        admitEmbedded:admitEmbedded,embeddedHash:embeddedHash,embeddedEqual:embeddedEqual}
    unzipped,ok:=preparedMemberUnionMapUnzip(left,right,law)
    if !ok{return nil,false}
    domain:=left.domain

    // newMap.toMap is evaluated before the duplicate expression, in actual
    // binding Set iteration order. Its generic immutable Map factory is
    // independent of the input Set factory. The boxed records themselves
    // remain exactly the selected source Tuple3 references.
    builder,ok:=scalachamp.NewMapBuilder(domain.records,scalachamp.SmallMapFactory)
    if !ok||!unzipped.bindings.Each(func(b *preparedMemberUnionBinding[M])bool{
        return builder.Add(b.name,b.record)
    }){return nil,false}
    internal:=builder.Result()

    // Left-associated duplicates ++ other.duplicates ++ newDups.flatten:
    // finish the first concat before flatten. Flatten uses the options Set's
    // actual factory; Scala Option.option2Iterable gives empty or a single
    // retained source name, not an invented name or reconstructed key.
    prior,_,ok:=scalachamp.Concat(left.duplicates,right.duplicates)
    if !ok{return nil,false}
    newDuplicates,ok:=scalachamp.FlatMap(unzipped.options,domain.names,
        func(o *preparedMemberUnionSome)(scalachamp.Batch[MemberNameReference],bool){
            if o==nil{return scalachamp.Values[MemberNameReference](nil),true}
            return scalachamp.Values([]MemberNameReference{o.name}),true
        })
    if !ok{return nil,false}
    duplicates,_,ok:=scalachamp.Concat(prior,newDuplicates)
    if !ok{return nil,false}
    return &PreparedAdvancedMemberSet[M]{internal:internal,duplicates:duplicates,domain:domain},true
}
