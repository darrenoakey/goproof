// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/util/DomainGenerator.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - vpr is the flat Go package of the Viper port, gobra-direct/viper/silver; nodes are pointers.
//   - vpr.DomainType(domain, map) is the companion apply, vpr.DomainTypeObj.Apply.
//   - genMap is an rt.Map, whose keys compare with Scala == (rt.Equal), as in the Scala Map[T, _].
//     Pointer key types without Equals or Product methods still compare by identity.
package context

import (
	"gobra-direct/translator/library"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// domainGeneratorState holds the mutable state of a DomainGenerator.
type domainGeneratorState[T any] struct {
	// generated holds domains in creation order; Finalize emits them newest first,
	// mirroring Scala's `generatedMember ::= newDomain` list prepend.
	generated []*vpr.Domain
	genMap    rt.Map[T, *vpr.Domain]
}

// DomainGenerator mirrors `trait DomainGenerator[T] extends Generator`. The abstract
// method `genDomain` is supplied at construction time.
type DomainGenerator[T any] struct {
	state     *domainGeneratorState[T]
	genDomain func(x T, ctx Context) *vpr.Domain
}

var _ library.Generator = DomainGenerator[int]{}

// NewDomainGenerator constructs a DomainGenerator whose domains are produced by genDomain.
func NewDomainGenerator[T any](genDomain func(x T, ctx Context) *vpr.Domain) DomainGenerator[T] {
	return DomainGenerator[T]{
		state:     &domainGeneratorState[T]{genMap: rt.EmptyMap[T, *vpr.Domain]()},
		genDomain: genDomain,
	}
}

// Finalize emits every generated domain to addMemberFn (Scala `generatedMember foreach addMemberFn`).
func (g DomainGenerator[T]) Finalize(addMemberFn func(vpr.Member)) {
	for i := len(g.state.generated) - 1; i >= 0; i-- {
		addMemberFn(g.state.generated[i])
	}
}

// Apply returns the domain type for x, instantiated with args for the domain's type variables.
// The Scala signature `apply(args, x)(ctx)` is curried in Go: the context is supplied in the
// returned closure, and the domain is generated on first use.
func (g DomainGenerator[T]) Apply(args []vpr.Type, x T) func(ctx Context) *vpr.DomainType {
	return func(ctx Context) *vpr.DomainType {
		domain, ok := g.state.genMap.Lookup(x)
		if !ok {
			domain = g.genDomain(x, ctx)
			g.state.genMap = g.state.genMap.Updated(x, domain)
			g.state.generated = append(g.state.generated, domain)
		}
		// Scala: domain.typVars.zip(args).toMap, which truncates to the shorter sequence.
		typVars := domain.TypVars()
		n := len(typVars)
		if len(args) < n {
			n = len(args)
		}
		pairs := make([]rt.Tuple2[*vpr.TypeVar, vpr.Type], 0, n)
		for i := 0; i < n; i++ {
			pairs = append(pairs, rt.T2(typVars[i], args[i]))
		}
		return vpr.DomainTypeObj.Apply(domain, rt.MapOf(pairs...))
	}
}
