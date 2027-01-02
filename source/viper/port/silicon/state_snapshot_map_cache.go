// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/state/SnapshotMapCache.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// SnapshotMapCacheObjT: object SnapshotMapCache
type SnapshotMapCacheObjT struct{ _ byte }

var SnapshotMapCacheObj = &SnapshotMapCacheObjT{}

// Empty: def empty: SnapshotMapCache = SnapshotMapCache(HashMap.empty)
func (*SnapshotMapCacheObjT) Empty() *SnapshotMapCache {
	return NewSnapshotMapCache(rt.EmptyMap[rt.Tuple2[silver.Resource, []QuantifiedBasicChunk], rt.Tuple3[*SnapshotMapDefinition, Term, rt.Option[Term]]]())
}

// SnapshotMapCache: case class SnapshotMapCache private (private val cache: HashMap[InternalKey, InternalValue])
type SnapshotMapCache struct {
	cache rt.Map[rt.Tuple2[silver.Resource, []QuantifiedBasicChunk], rt.Tuple3[*SnapshotMapDefinition, Term, rt.Option[Term]]]
}

func NewSnapshotMapCache(cache rt.Map[rt.Tuple2[silver.Resource, []QuantifiedBasicChunk], rt.Tuple3[*SnapshotMapDefinition, Term, rt.Option[Term]]]) *SnapshotMapCache {
	return &SnapshotMapCache{cache: cache}
}

func (x *SnapshotMapCache) Cache() rt.Map[rt.Tuple2[silver.Resource, []QuantifiedBasicChunk], rt.Tuple3[*SnapshotMapDefinition, Term, rt.Option[Term]]] {
	return x.cache
}

// Get: def get(resource, relevantChunks, optSmDomainDefinitionCondition): Option[SnapshotMapCache.Value]
func (x *SnapshotMapCache) Get(resource silver.Resource, relevantChunks []QuantifiedBasicChunk, optSmDomainDefinitionCondition rt.Option[Term]) rt.Option[rt.Tuple2[*SnapshotMapDefinition, Term]] {
	return x.Get2(rt.Tuple2[silver.Resource, []QuantifiedBasicChunk]{F1: resource, F2: relevantChunks}, optSmDomainDefinitionCondition)
}

// Get2: def get(key: SnapshotMapCache.Key, optSmDomainDefinitionCondition: Option[Term] = None): Option[SnapshotMapCache.Value]
func (x *SnapshotMapCache) Get2(key rt.Tuple2[silver.Resource, []QuantifiedBasicChunk], optSmDomainDefinitionCondition rt.Option[Term]) rt.Option[rt.Tuple2[*SnapshotMapDefinition, Term]] {
	if v, ok := x.cache.Lookup(key); ok {
		smDef, totalPermissions, cachedSmDomainDefinitionCondition := v.F1, v.F2, v.F3
		sameCondition := rt.Equal(cachedSmDomainDefinitionCondition, optSmDomainDefinitionCondition)
		cachedAlwaysTrue := cachedSmDomainDefinitionCondition.IsDefined() && rt.Equal(cachedSmDomainDefinitionCondition.Get(), Term(TrueObj)) && optSmDomainDefinitionCondition.IsEmpty()
		if sameCondition || cachedAlwaysTrue {
			return rt.Some(rt.Tuple2[*SnapshotMapDefinition, Term]{F1: smDef, F2: totalPermissions})
		}
	}
	return rt.None[rt.Tuple2[*SnapshotMapDefinition, Term]]()
}

// Plus: def +(key: SnapshotMapCache.Key, value: SnapshotMapCache.Value, optSmDomainDefinitionCondition: Option[Term] = None): SnapshotMapCache
func (x *SnapshotMapCache) Plus(key rt.Tuple2[silver.Resource, []QuantifiedBasicChunk], value rt.Tuple2[*SnapshotMapDefinition, Term], optSmDomainDefinitionCondition rt.Option[Term]) *SnapshotMapCache {
	smDef, totalPermissions := value.F1, value.F2
	return x.Plus2(key, rt.Tuple3[*SnapshotMapDefinition, Term, rt.Option[Term]]{F1: smDef, F2: totalPermissions, F3: optSmDomainDefinitionCondition})
}

// Plus2: def +(key: SnapshotMapCache.InternalKey, value: SnapshotMapCache.InternalValue): SnapshotMapCache = copy(cache = cache + (key -> value))
func (x *SnapshotMapCache) Plus2(key rt.Tuple2[silver.Resource, []QuantifiedBasicChunk], value rt.Tuple3[*SnapshotMapDefinition, Term, rt.Option[Term]]) *SnapshotMapCache {
	return NewSnapshotMapCache(x.cache.Updated(key, value))
}

// Union: def union(other: SnapshotMapCache): SnapshotMapCache = SnapshotMapCache(cache ++ other.cache)
func (x *SnapshotMapCache) Union(other *SnapshotMapCache) *SnapshotMapCache {
	m := x.cache
	for _, e := range other.cache.Entries() {
		m = m.Updated(e.F1, e.F2)
	}
	return NewSnapshotMapCache(m)
}

// ProductPrefix / ProductElements: case class members.
func (*SnapshotMapCache) ProductPrefix() string { return "SnapshotMapCache" }
func (x *SnapshotMapCache) ProductElements() []any {
	return []any{x.cache}
}
