// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/context/CollectorImpl.scala.
//
// CollectorImpl.scala14–19,28–35 owns six immutable Scala Lists.
// Actual source List.:: creates one cons with the old list as tail;
// the existing Go accessors are ordered read-only slice projections.
//
// Dependencies: see collector.go. Silver nodes are pointers of the flat package gobra-direct/viper/silver.
package context

import (
	"gobra-direct/translator/library"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
    "gobra-direct/viper/deps/sourcewriterlist"
)

// Actual List owner relocated unchanged to shared lower package so
// selected Program constructor can consume the same List occurrence.
// CollectorImpl mirrors class viper.gobra.translator.context.CollectorImpl.
type CollectorImpl struct {
	visitedGenerators map[library.Generator]struct{}
	domains           sourcewriterlist.List[*vpr.Domain]
	fields            sourcewriterlist.List[*vpr.Field]
	predicates        sourcewriterlist.List[*vpr.Predicate]
	functions         sourcewriterlist.List[*vpr.Function]
	methods           sourcewriterlist.List[*vpr.Method]
	extensions        sourcewriterlist.List[vpr.ExtensionMember]
}

// NewCollectorImpl creates an empty collector, matching the Scala initial values.
func NewCollectorImpl() *CollectorImpl {
	return &CollectorImpl{visitedGenerators: map[library.Generator]struct{}{},
        domains:sourcewriterlist.Nil[*vpr.Domain](),fields:sourcewriterlist.Nil[*vpr.Field](),
        predicates:sourcewriterlist.Nil[*vpr.Predicate](),functions:sourcewriterlist.Nil[*vpr.Function](),
        methods:sourcewriterlist.Nil[*vpr.Method](),extensions:sourcewriterlist.Nil[vpr.ExtensionMember](),
    }
}

// Finalize invokes finalize on the generator at most once per collector.
func (c *CollectorImpl) Finalize(generator library.Generator) {
	if _, seen := c.visitedGenerators[generator]; !seen {
		c.visitedGenerators[generator] = struct{}{}
		generator.Finalize(c.addMember)
	}
}

// addMember prepends each member to the collection matching its kind (Scala `::=`).
func (c *CollectorImpl) addMember(m vpr.Member) {
	switch x := m.(type) {
	case *vpr.Domain:
		c.domains = sourcewriterlist.Cons[*vpr.Domain](x,c.domains)
	case *vpr.Field:
		c.fields = sourcewriterlist.Cons[*vpr.Field](x,c.fields)
	case *vpr.Predicate:
		c.predicates = sourcewriterlist.Cons[*vpr.Predicate](x,c.predicates)
	case *vpr.Function:
		c.functions = sourcewriterlist.Cons[*vpr.Function](x,c.functions)
	case *vpr.Method:
		c.methods = sourcewriterlist.Cons[*vpr.Method](x,c.methods)
	case vpr.ExtensionMember:
		c.extensions = sourcewriterlist.Cons[vpr.ExtensionMember](x,c.extensions)
	default:
		// the Scala match has no default case
		panic(rt.NewMatchError(m))
	}
}

// Domains returns the collected domains.
func (c *CollectorImpl) Domains() []*vpr.Domain { return c.domains.Values() }

// Fields returns the collected fields.
func (c *CollectorImpl) Fields() []*vpr.Field { return c.fields.Values() }

// Predicate returns the collected predicates.
func (c *CollectorImpl) Predicate() []*vpr.Predicate { return c.predicates.Values() }

// Functions returns the collected functions.
func (c *CollectorImpl) Functions() []*vpr.Function { return c.functions.Values() }

// Methods returns the collected methods.
func (c *CollectorImpl) Methods() []*vpr.Method { return c.methods.Values() }

// Extensions returns the collected extension members.
func (c *CollectorImpl) Extensions() []vpr.ExtensionMember { return c.extensions.Values() }

func(c *CollectorImpl)SourceDomains()sourcewriterlist.List[*vpr.Domain]{return c.domains}

func(c *CollectorImpl)SourceFields()sourcewriterlist.List[*vpr.Field]{return c.fields}

func(c *CollectorImpl)SourcePredicate()sourcewriterlist.List[*vpr.Predicate]{return c.predicates}

func(c *CollectorImpl)SourceFunctions()sourcewriterlist.List[*vpr.Function]{return c.functions}

func(c *CollectorImpl)SourceMethods()sourcewriterlist.List[*vpr.Method]{return c.methods}

func(c *CollectorImpl)SourceExtensions()sourcewriterlist.List[vpr.ExtensionMember]{return c.extensions}
