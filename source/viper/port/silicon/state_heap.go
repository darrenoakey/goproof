// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/state/Heap.scala

package silicon

import (
	"sort"

	"gobra-direct/viper/rt"
)

// Heap: trait Heap
type Heap interface {
	Is_Heap()
	Values() []Chunk
	Plus(chunk Chunk) Heap
	Plus2(other Heap) Heap
	Minus(chunk Chunk) Heap
	// Naively orders chunks to check equality of heap values
	EqualChunks(other Heap) bool
}

// Heap_EqualChunks: default implementation of Heap.equalChunks.
func Heap_EqualChunks(self Heap, other Heap) bool {
	chunkOrd := func(c Chunk) string { return rt.Str(c) }
	this := append([]Chunk{}, self.Values()...)
	that := append([]Chunk{}, other.Values()...)
	sort.SliceStable(this, func(i, j int) bool { return chunkOrd(this[i]) < chunkOrd(this[j]) })
	sort.SliceStable(that, func(i, j int) bool { return chunkOrd(that[i]) < chunkOrd(that[j]) })
	if len(this) != len(that) {
		return false
	}
	for i := range this {
		if !rt.Equal(this[i], that[i]) {
			return false
		}
	}
	return true
}

// HeapFactory: trait HeapFactory[H <: Heap]
type HeapFactory interface {
	Is_HeapFactory()
	Apply() Heap
	Apply2(chunks []Chunk) Heap
}

// HeapObjT: object Heap extends HeapFactory[ListBackedHeap]
type HeapObjT struct{ _ byte }

var HeapObj = &HeapObjT{}

func (*HeapObjT) Is_HeapFactory() {}

// Apply: def apply() = new ListBackedHeap(Vector.empty)
func (*HeapObjT) Apply() Heap {
	return NewListBackedHeap([]Chunk{})
}

// Apply2: def apply(chunks: Iterable[Chunk]) = new ListBackedHeap(chunks.toVector)
func (*HeapObjT) Apply2(chunks []Chunk) Heap {
	return NewListBackedHeap(chunks)
}

// ListBackedHeap: final class ListBackedHeap private[state] (chunks: Vector[Chunk]) extends Heap
type ListBackedHeap struct {
	chunks []Chunk
}

func NewListBackedHeap(chunks []Chunk) *ListBackedHeap {
	return &ListBackedHeap{chunks: chunks}
}

func (*ListBackedHeap) Is_Heap() {}

// Values: def values = chunks
func (x *ListBackedHeap) Values() []Chunk { return x.chunks }

// Plus: def +(ch: Chunk) = new ListBackedHeap(chunks :+ ch)
func (x *ListBackedHeap) Plus(ch Chunk) Heap {
	return NewListBackedHeap(append(append([]Chunk{}, x.chunks...), ch))
}

// Plus2: def +(h: Heap) = new ListBackedHeap(chunks ++ h.values)
func (x *ListBackedHeap) Plus2(h Heap) Heap {
	return NewListBackedHeap(append(append([]Chunk{}, x.chunks...), h.Values()...))
}

// Minus: def -(ch: Chunk)
func (x *ListBackedHeap) Minus(ch Chunk) Heap {
	prefix, suffix := rt.Span(x.chunks, func(c Chunk) bool { return !rt.Equal(c, ch) })

	return NewListBackedHeap(rt.Concat(prefix, rt.Tail(suffix)))
}

// EqualChunks: def equalChunks(other: Heap): Boolean
func (x *ListBackedHeap) EqualChunks(other Heap) bool { return Heap_EqualChunks(x, other) }
