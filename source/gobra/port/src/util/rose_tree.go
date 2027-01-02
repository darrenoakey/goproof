// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/util/RoseTree.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package util

// RoseTree is a simple rose tree.
type RoseTree[T any] struct {
	Head     T
	children []RoseTree[T]
}

func NewRoseTree[T any](head T, children ...RoseTree[T]) RoseTree[T] {
	return RoseTree[T]{Head: head, children: append([]RoseTree[T](nil), children...)}
}

func (t RoseTree[T]) Children() []RoseTree[T] {
	return append([]RoseTree[T](nil), t.children...)
}

// Same type-changing map as Scala; Go does not allow generic methods.
func MapRoseTree[T, R any](t RoseTree[T], f func(T) R) RoseTree[R] {
	head := f(t.Head)
	children := make([]RoseTree[R], len(t.children))
	for i, child := range t.children {
		children[i] = MapRoseTree(child, f)
	}
	return NewRoseTree(head, children...)
}

func FoldRoseTree[T, R any](t RoseTree[T], f func(T, []R) R) R {
	children := make([]R, len(t.children))
	for i, child := range t.children {
		children[i] = FoldRoseTree(child, f)
	}
	return f(t.Head, children)
}

func (t RoseTree[T]) ToVector() []T {
	return FoldRoseTree(t, func(head T, children [][]T) []T {
		vec := []T{head}
		for _, child := range children {
			vec = append(vec, child...)
		}
		return vec
	})
}
