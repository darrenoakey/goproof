// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

// Source: src/main/scala/viper/gobra/util/PluginAwareChopper.scala at
// baa53cceb32035d0edf36bad9f132a92a16d8d06.
package chopper

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// PluginAwareChop is `PluginAwareChopper.chop`. The pinned Silver source declares the same PluginAwareChopper object and
// PluginAwareEdges trait as Gobra. The Silver port selects that dependency rule inside its chopper and offers no hook
// to pass another one, hence its PluginAwareChopper is used.
func PluginAwareChop(program *silver.Program, selection rt.Option[func(silver.Member) bool], bound rt.Option[int], penalty silver.Penalty[silver.Vertex]) []*silver.Program {
	return silver.PluginAwareChopper.Chop(program, selection, bound, penalty)
}

// PluginAwareDependencies is `PluginAwareEdges.dependencies`: it adds artificial dependencies for domains ending in
// 'WellFoundedOrder', their axioms, and subexpressions. They ensure that the chopper retains these axioms, which define
// well-founded orders via "bounded" and "decreasing" functions, even when the termination plugin has not run yet and
// the decreases measures thus do not explicitly depend on these functions.
func PluginAwareDependencies(member silver.Member) []rt.Tuple2[silver.Vertex, silver.Vertex] {
	return silver.PluginAwareChopper.Dependencies(member)
}
