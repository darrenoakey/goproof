// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon-common common/src/main/scala/collections/immutable/MultiMap.scala

package silicon

import "gobra-direct/viper/rt"

// MultiMap is the implicit value class adding binding operations to an immutable Map[A, Set[B]].
// Adapted from http://blog.xebia.com/multimap-in-scala/
type MultiMap[A, B any] struct {
	map_ rt.Map[A, rt.Set[B]]
}

func NewMultiMap[A, B any](m rt.Map[A, rt.Set[B]]) *MultiMap[A, B] {
	return &MultiMap[A, B]{m}
}

func (m *MultiMap[A, B]) Map() rt.Map[A, rt.Set[B]] { return m.map_ }

func (m *MultiMap[A, B]) AddBinding(key A, value B) rt.Map[A, rt.Set[B]] {
	return m.map_.Updated(key, m.map_.GetOrElse(key, rt.EmptySet[B]).Plus(value))
}

func (m *MultiMap[A, B]) RemoveBinding(key A, value B) rt.Map[A, rt.Set[B]] {
	set, ok := m.map_.Get(key).Unpack()
	if !ok {
		return m.map_
	}
	return m.map_.Updated(key, set.Minus(value))
}

// MultiMapObjT is the object MultiMap of viper.silicon.common.collections.immutable.
type MultiMapObjT struct{ _ byte }

var MultiMapObj = &MultiMapObjT{}

// MultiMap_MultiMapObjT is the inner object MultiMap.MultiMap.
type MultiMap_MultiMapObjT struct{ _ byte }

var MultiMap_MultiMapObj = &MultiMap_MultiMapObjT{}

// MultiMap_MultiMapObj_Empty creates an empty MultiMap.
func MultiMap_MultiMapObj_Empty[A, B any]() *MultiMap[A, B] {
	return NewMultiMap(rt.EmptyMap[A, rt.Set[B]]())
}
