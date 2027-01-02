// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/util/Computation.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package util

import (
	"sync"

	"gobra-direct/frontend/sourcebase"
)

type Computation[A, R any] interface {
	Compute(A) R
	Apply(A) R
}

type ComputationBody[A, R any] struct{ Function func(A) R }

func (c ComputationBody[A, R]) Compute(n A) R { return c.Function(n) }
func (c ComputationBody[A, R]) Apply(n A) R   { return c.Compute(n) }

// Memoization corresponds to Kiama Attribution.attr(super.apply).
type Memoization[A comparable, R any] struct {
	Computation[A, R]
	once  sync.Once
	store func(A) R
}

func NewMemoization[A comparable, R any](c Computation[A, R]) *Memoization[A, R] {
	return &Memoization[A, R]{Computation: c}
}
func (m *Memoization[A, R]) Store() func(A) R {
	m.once.Do(func() { m.store = sourcebase.Attr(m.Computation.Apply).Apply })
	return m.store
}
func (m *Memoization[A, R]) Apply(v A) R { return m.Store()(v) }

type Safety[A, R any] struct {
	Computation[A, R]
	Safe   func(A) bool
	Unsafe func() R
}

func (s Safety[A, R]) Apply(n A) R {
	if s.Safe(n) {
		return s.Computation.Apply(n)
	}
	return s.Unsafe()
}

type Validity[A, R any] struct {
	Computation[A, R]
	Invalid func(R) bool
}

func (v Validity[A, R]) Valid(n A) bool { return !v.Invalid(v.Apply(n)) }

func CachedComputation[A comparable, R any](f func(A) R) func(A) R {
	return NewMemoization(ComputationBody[A, R]{Function: f}).Apply
}
