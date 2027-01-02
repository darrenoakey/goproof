// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon-common common/src/main/scala/collections/mutable/MultiMap.scala

package silicon

import "gobra-direct/viper/rt"

// MMultiMap is a copy of scala.collection.mutable.MultiMap where all internally used sets and maps have been
// replaced by those that guarantee a deterministic traversal order.
type MMultiMap[A, B any] interface {
	Is_MMultiMap()
	AddBinding(key A, value B) MMultiMap[A, B]
	RemoveBinding(key A, value B) MMultiMap[A, B]
	EntryExists(key A, p func(B) bool) bool
}

// MMultiMapBase holds the state of MMultiMap: a deterministic map from keys to insertion-ordered sets.
type MMultiMapBase[A, B any] struct {
	*rt.MutMap[A, *rt.MutSet[B]]
	rt.SelfHolder
}

func (*MMultiMapBase[A, B]) Is_MMultiMap() {}

func (b *MMultiMapBase[A, B]) AddBinding(key A, value B) MMultiMap[A, B] {
	set, ok := b.Get(key).Unpack()
	if !ok {
		set = rt.NewMutSet[B]()
		set.Add(value)
		b.Put(key, set)
	} else {
		set.Add(value)
	}
	return rt.As[MMultiMap[A, B]](b.Self())
}

func (b *MMultiMapBase[A, B]) RemoveBinding(key A, value B) MMultiMap[A, B] {
	set, ok := b.Get(key).Unpack()
	if ok {
		set.Remove(value)
		if set.IsEmpty() {
			b.Remove(key)
		}
	}
	return rt.As[MMultiMap[A, B]](b.Self())
}

func (b *MMultiMapBase[A, B]) EntryExists(key A, p func(B) bool) bool {
	set, ok := b.Get(key).Unpack()
	if !ok {
		return false
	}
	return rt.Exists(set.ToSeq(), p)
}
