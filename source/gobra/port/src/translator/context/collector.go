// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/context/Collector.scala.
//
// Dependencies: gobra-direct/translator/library (bound: port/src/translator/library/generator.go,
// Generator.Finalize(func(ast.Member))). Silver member types (vpr.Domain, vpr.Field,
// vpr.Predicate, vpr.Function, vpr.Method, vpr.ExtensionMember) are those of the flat package
// gobra-direct/viper/silver; the case classes are pointers, ExtensionMember is an interface.
package context

import (
	"gobra-direct/translator/library"
	vpr "gobra-direct/viper/silver"
)

// Collector mirrors the Scala trait viper.gobra.translator.context.Collector.
type Collector interface {
	// Finalize invokes finalize on the generator.
	Finalize(generator library.Generator)

	Domains() []*vpr.Domain

	Fields() []*vpr.Field

	Predicate() []*vpr.Predicate

	Functions() []*vpr.Function

	Methods() []*vpr.Method

	Extensions() []vpr.ExtensionMember
}
