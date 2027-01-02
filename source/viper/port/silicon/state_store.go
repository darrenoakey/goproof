// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/state/Store.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// Store: trait Store
type Store interface {
	Values() rt.Map[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]
	TermValues() rt.Map[silver.AbstractLocalVar, Term]
	ExpValues() rt.Map[silver.AbstractLocalVar, rt.Option[silver.Exp]]
	Apply(key silver.AbstractLocalVar) Term
	Get(key silver.AbstractLocalVar) rt.Option[Term]
	GetExp(key silver.AbstractLocalVar) rt.Option[silver.Exp]
	Plus(kv rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]) Store
	Plus2(other Store) Store
}

// StoreFactory: trait StoreFactory[ST <: Store]
type StoreFactory[ST Store] interface {
	Apply() ST
	Apply2(bindings rt.Map[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]) ST
	Apply3(pair rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]) ST
	Apply4(pairs []rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]) ST
}

// StoreObjT: object Store extends StoreFactory[MapBackedStore]
type StoreObjT struct{ _ byte;sourceStateEmpty *sourceStateEmptyOwnersWitness;sourceNativeAccess bool }

var StoreObj = &StoreObjT{}

// Apply: def apply() = new MapBackedStore(Map.empty)
func (o *StoreObjT) Apply() Store {
    o.requireOrdinaryStateStoreModule()
	return NewMapBackedStore(rt.EmptyMap[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]())
}

// Apply5: def apply(pair: (AbstractLocalVar, (Term, Option[ast.Exp])))
func (o *StoreObjT) Apply5(pair rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]) Store {
    o.requireOrdinaryStateStoreModule()
	return NewMapBackedStore(rt.MapOf(pair))
}

// Apply6: def apply(bindings: Map[AbstractLocalVar, (Term, Option[ast.Exp])])
func (o *StoreObjT) Apply6(bindings rt.Map[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]) Store {
    o.requireOrdinaryStateStoreModule()
	return NewMapBackedStore(toMapEntries(bindings))
}

// Apply7: def apply(bindings: Iterable[(AbstractLocalVar, (Term, Option[ast.Exp]))])
func (o *StoreObjT) Apply7(bindings []rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]) Store {
    o.requireOrdinaryStateStoreModule()
	return NewMapBackedStore(rt.MapOf(bindings...))
}

// Apply2, Apply3 and Apply4 implement the members of StoreFactory, which Apply6, Apply5 and Apply7 override upstream.
func (o *StoreObjT) Apply2(bindings rt.Map[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]) Store {
	return o.Apply6(bindings)
}
func (o *StoreObjT) Apply3(pair rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]) Store {
	return o.Apply5(pair)
}
func (o *StoreObjT) Apply4(pairs []rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]) Store {
	return o.Apply7(pairs)
}

// toMapEntries: toMap(bindings) for an already-ordered Map (TreeSeqMap preserves insertion order).
func toMapEntries(bindings rt.Map[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]) rt.Map[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]] {
	return rt.MapOf(bindings.Entries()...)
}

// MapBackedStore: final class MapBackedStore private[state] (map: Map[ast.AbstractLocalVar, (Term, Option[ast.Exp])]) extends Store
type MapBackedStore struct {
 sourceStore *sourceStateStoreOwner
	map_ rt.Map[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]
}

func NewMapBackedStore(m rt.Map[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]) *MapBackedStore {
	return &MapBackedStore{map_: m}
}

// Values: val values = map
func (x *MapBackedStore) Values() rt.Map[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]] {
    x.requireOrdinaryStateStore()
	return x.map_
}

// TermValues: def termValues = values.map{case (localVar, pair) => localVar -> pair._1}
func (x *MapBackedStore) TermValues() rt.Map[silver.AbstractLocalVar, Term] {
    x.requireOrdinaryStateStore()
	return x.Values().MapValues(func(p rt.Tuple2[Term, rt.Option[silver.Exp]]) Term { return p.F1 })
}

// ExpValues: def expValues = values.map{case (localVar, pair) => localVar -> pair._2}
func (x *MapBackedStore) ExpValues() rt.Map[silver.AbstractLocalVar, rt.Option[silver.Exp]] {
    x.requireOrdinaryStateStore()
	return x.Values().MapValues(func(p rt.Tuple2[Term, rt.Option[silver.Exp]]) rt.Option[silver.Exp] { return p.F2 })
}

// Apply: def apply(key: ast.AbstractLocalVar) = map(key)._1
func (x *MapBackedStore) Apply(key silver.AbstractLocalVar) Term {
    x.requireOrdinaryStateStore()
	return x.map_.Apply(key).F1
}

// Get: def get(key: ast.AbstractLocalVar) = map.get(key).map(_._1)
func (x *MapBackedStore) Get(key silver.AbstractLocalVar) rt.Option[Term] {
    x.requireOrdinaryStateStore()
	return x.map_.Get(key).Map(func(p rt.Tuple2[Term, rt.Option[silver.Exp]]) Term { return p.F1 })
}

// GetExp: def getExp(key: ast.AbstractLocalVar) = map.get(key).flatMap(_._2)
func (x *MapBackedStore) GetExp(key silver.AbstractLocalVar) rt.Option[silver.Exp] {
    x.requireOrdinaryStateStore()
	return x.map_.Get(key).FlatMap(func(p rt.Tuple2[Term, rt.Option[silver.Exp]]) rt.Option[silver.Exp] { return p.F2 })
}

// Plus: def +(entry: (ast.AbstractLocalVar, (Term, Option[ast.Exp]))) = new MapBackedStore(map + entry)
func (x *MapBackedStore) Plus(entry rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]) Store {
    x.requireOrdinaryStateStore()
	return NewMapBackedStore(x.map_.Updated(entry.F1, entry.F2))
}

// Plus2: def +(other: Store) = new MapBackedStore(map ++ other.values)
func (x *MapBackedStore) Plus2(other Store) Store {
    x.requireOrdinaryStateStore()
    if o,k:=other.(*MapBackedStore);k&&o!=nil{o.requireOrdinaryStateStore()}
	m := x.map_
	for _, e := range other.Values().Entries() {
		m = m.Updated(e.F1, e.F2)
	}
	return NewMapBackedStore(m)
}
