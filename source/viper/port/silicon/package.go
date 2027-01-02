// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/package.scala

package silicon

import "gobra-direct/viper/rt"

// SiliconPkgT is the package object viper.silicon.
//
// Its type aliases are expanded at their use sites:
//
//	TriggerSet[T]  = Seq[T]                                []T
//	TriggerSets[T] = Seq[TriggerSet[T]]                    [][]T
//	Map[K, +V]     = immutable.TreeSeqMap[K, V]            rt.Map[K, V]
//	Stack[+E]      = Seq[E]                                []E
//	MList[A]       = mutable.ListBuffer[A]                 *rt.Buffer[A]
//	MSet[A]        = mutable.LinkedHashSet[A]              *rt.MutSet[A]
//	MMap[K, V]     = mutable.LinkedHashMap[K, V]           *rt.MutMap[K, V]
//	MStack[A]      = immutable.List[A]                     []A
//
// The vals of the same names (Map, Stack, MList, MSet, MMap, MStack) alias the companion objects of these collections. A
// companion is no value in Go; the methods below are its factory `apply`, which includes `empty`.
type SiliconPkgT struct{ _ byte }

var SiliconPkg = &SiliconPkgT{}

/* Immutable collections with a deterministic iteration order */

// Map is `val Map = scala.collection.immutable.TreeSeqMap`.
func (*SiliconPkgT) Map[K, V any](elems ...rt.Tuple2[K, V]) rt.Map[K, V] { return rt.MapOf(elems...) }

func (p *SiliconPkgT) ToMap[K, V any](it []rt.Tuple2[K, V]) rt.Map[K, V] {
	m := rt.EmptyMap[K, V]()
	for _, kv := range it {
		m = m.Updated(kv.F1, kv.F2)
	}
	return m
}

// Stack is `val Stack = List`.
func (*SiliconPkgT) Stack[E any](elems ...E) []E { return rt.Concat(elems) }

/* Mutable collections with a deterministic iteration order */

// MList is `val MList = collection.mutable.ListBuffer`.
func (*SiliconPkgT) MList[A any](elems ...A) *rt.Buffer[A] { return rt.NewBuffer(elems...) }

// MSet is `val MSet = collection.mutable.LinkedHashSet`.
func (*SiliconPkgT) MSet[A any](elems ...A) *rt.MutSet[A] { return rt.NewMutSet(elems...) }

// MMap is `val MMap = collection.mutable.LinkedHashMap`.
func (*SiliconPkgT) MMap[K, V any](elems ...rt.Tuple2[K, V]) *rt.MutMap[K, V] {
	return rt.NewMutMap(elems...)
}

// MStack is `val MStack = collection.immutable.List`.
func (*SiliconPkgT) MStack[A any](elems ...A) []A { return rt.Concat(elems) }

/* Implicits converting from Predef.Map/Set to the Map/Set types defined above */

// ImplicitsT is the object viper.silicon.implicits.
type ImplicitsT struct{ _ byte }

var Implicits = &ImplicitsT{}

func (*ImplicitsT) PredefMapToMap[K, V any](m rt.Map[K, V]) rt.Map[K, V] {
	return rt.EmptyMap[K, V]().PlusPlus(m)
}
