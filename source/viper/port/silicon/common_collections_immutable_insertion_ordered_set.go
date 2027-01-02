// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon-common common/src/main/scala/collections/immutable/InsertionOrderedSet.scala

package silicon

import "gobra-direct/viper/rt"

// InsertionOrderedSet is an immutable set that iterates over its elements in insertion order (as Scala's ListSet),
// but with effectively constant-time contains, incl and excl (ListSet needs linear time for each of them).
// Re-inserting an element that is already contained does not change its position.
type InsertionOrderedSet[E any] struct {
	elements rt.Set[E]
}

// NewInsertionOrderedSet is the private constructor of InsertionOrderedSet.
func NewInsertionOrderedSet[E any](elements rt.Set[E]) *InsertionOrderedSet[E] {
	return &InsertionOrderedSet[E]{elements}
}

func (*InsertionOrderedSet[E]) Is_InsertionOrderedSet() {}

// IterableFactory returns the companion object.
func (*InsertionOrderedSet[E]) IterableFactory() *InsertionOrderedSetObjT {
	return InsertionOrderedSetObj
}

func (s *InsertionOrderedSet[E]) Contains(elem E) bool { return s.elements.Contains(elem) }

func (s *InsertionOrderedSet[E]) Incl(elem E) *InsertionOrderedSet[E] {
	if s.elements.Contains(elem) {
		return s
	}
	return NewInsertionOrderedSet(s.elements.Plus(elem))
}

func (s *InsertionOrderedSet[E]) Excl(elem E) *InsertionOrderedSet[E] {
	if s.elements.Contains(elem) {
		return NewInsertionOrderedSet(s.elements.Minus(elem))
	}
	return s
}

func (s *InsertionOrderedSet[E]) Iterator() []E { return s.elements.ToSeq() }

func (s *InsertionOrderedSet[E]) Size() int      { return s.elements.Len() }
func (s *InsertionOrderedSet[E]) KnownSize() int { return s.elements.Len() }
func (s *InsertionOrderedSet[E]) IsEmpty() bool  { return s.elements.IsEmpty() }

func (*InsertionOrderedSet[E]) ClassName() string { return "InsertionOrderedSet" }

// The members below are inherited from scala.collection.immutable.AbstractSet. Len, AnyContains and AnyElems
// implement rt.AnySet, which makes the set an Iterable for rt.AsIterable and comparable with every other set.

func (s *InsertionOrderedSet[E]) Len() int               { return s.elements.Len() }
func (s *InsertionOrderedSet[E]) NonEmpty() bool         { return s.elements.NonEmpty() }
func (s *InsertionOrderedSet[E]) ToSeq() []E             { return s.elements.ToSeq() }
func (s *InsertionOrderedSet[E]) AnyContains(x any) bool { return s.elements.AnyContains(x) }
func (s *InsertionOrderedSet[E]) AnyElems() []any        { return s.elements.AnyElems() }

// Equals is Set.equals: the same elements, in any order.
func (s *InsertionOrderedSet[E]) Equals(other any) bool { return s.elements.Equals(other) }

// HashCode is Set.hashCode: independent of the element order.
func (s *InsertionOrderedSet[E]) HashCode() int32 { return s.elements.HashCode() }

// String is Iterable.toString: className + "(" + elements + ")".
func (s *InsertionOrderedSet[E]) String() string {
	return rt.MkString(s.elements.ToSeq(), s.ClassName()+"(", ", ", ")")
}

// InsertionOrderedSetObjT is the companion object of InsertionOrderedSet.
type InsertionOrderedSetObjT struct {
	emptySet *InsertionOrderedSet[any]
}

var InsertionOrderedSetObj = &InsertionOrderedSetObjT{
	emptySet: NewInsertionOrderedSet[any](rt.EmptySet[any]()),
}

// InsertionOrderedSetObj_Empty: Scala's cached empty set is cast to E; here a fresh empty set of type E is returned.
func InsertionOrderedSetObj_Empty[E any]() *InsertionOrderedSet[E] {
	return NewInsertionOrderedSet(rt.EmptySet[E]())
}

// InsertionOrderedSetObj_From: source is either an InsertionOrderedSet[E] or a collection of E.
func InsertionOrderedSetObj_From[E any](source any) *InsertionOrderedSet[E] {
	if set, ok := source.(*InsertionOrderedSet[E]); ok {
		return set
	}
	xs, ok := rt.AsIterable(source)
	if !ok {
		panic(rt.NewMatchError(source))
	}
	return InsertionOrderedSetObj_NewBuilderFrom(rt.CastSeq[E](xs))
}

// InsertionOrderedSetObj_NewBuilder returns a builder for InsertionOrderedSet.
func InsertionOrderedSetObj_NewBuilder[E any]() *insertionOrderedSetBuilder[E] {
	return &insertionOrderedSetBuilder[E]{}
}

// InsertionOrderedSetObj_NewBuilderFrom adds all elements of source (++=) and returns the result.
func InsertionOrderedSetObj_NewBuilderFrom[E any](source []E) *InsertionOrderedSet[E] {
	b := InsertionOrderedSetObj_NewBuilder[E]()
	for _, e := range source {
		b.AddOne(e)
	}
	return b.Result()
}

// InsertionOrderedSetObj_Apply is apply[E]().
func InsertionOrderedSetObj_Apply[E any]() *InsertionOrderedSet[E] {
	return InsertionOrderedSetObj_Empty[E]()
}

// InsertionOrderedSetObj_Apply2 is apply[E](e: E).
func InsertionOrderedSetObj_Apply2[E any](e E) *InsertionOrderedSet[E] {
	return InsertionOrderedSetObj_Empty[E]().Incl(e)
}

// InsertionOrderedSetObj_Apply3 is apply[E](es: InsertionOrderedSet[E]).
func InsertionOrderedSetObj_Apply3[E any](es *InsertionOrderedSet[E]) *InsertionOrderedSet[E] {
	return es
}

// InsertionOrderedSetObj_Apply4 is apply[E](es: Iterable[E]).
func InsertionOrderedSetObj_Apply4[E any](es []E) *InsertionOrderedSet[E] {
	return InsertionOrderedSetObj_NewBuilderFrom(es)
}

// insertionOrderedSetBuilder is the mutable.Builder returned by newBuilder.
type insertionOrderedSetBuilder[E any] struct {
	elements rt.Set[E]
}

func (b *insertionOrderedSetBuilder[E]) AddOne(elem E) *insertionOrderedSetBuilder[E] {
	if !b.elements.Contains(elem) {
		b.elements = b.elements.Plus(elem)
	}
	return b
}

func (b *insertionOrderedSetBuilder[E]) Clear() { b.elements = rt.EmptySet[E]() }

func (b *insertionOrderedSetBuilder[E]) Result() *InsertionOrderedSet[E] {
	if b.elements.IsEmpty() {
		return InsertionOrderedSetObj_Empty[E]()
	}
	return NewInsertionOrderedSet(b.elements)
}
