// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/util/Registrator.scala.
//
package util

import (
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// Registrator collects members to be emitted at finalization.
type Registrator[T vpr.Member] struct {
	gens rt.Set[T]
}

// NewRegistrator creates an empty Registrator.
func NewRegistrator[T vpr.Member]() *Registrator[T] {
	return &Registrator[T]{}
}

// Finalize finalizes translation. addMemberFn is called with any member that is part of the encoding.
func (r *Registrator[T]) Finalize(addMemberFn func(vpr.Member)) {
	for _, g := range r.gens.ToSeq() {
		addMemberFn(g)
	}
	r.Clean()
}

// Clean removes all registered members. Scala: def clean(): Unit = gens = Set.empty.
func (r *Registrator[T]) Clean() {
	r.gens = rt.EmptySet[T]()
}

// Register records x and returns it unchanged. Scala: def register(x: T): T.
func (r *Registrator[T]) Register(x T) T {
	r.gens = r.gens.Plus(x)
	return x
}
