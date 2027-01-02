// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/DefaultMapsContributor.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DefaultMapsContributor is the contributor for the builtin $Map domain.
type DefaultMapsContributor struct {
	BuiltinDomainsContributorBase
	domainTranslator DomainsTranslator[Term]
	config           *Config
}

func (*DefaultMapsContributor) Is_BuiltinDomainsContributor() {}

func NewDefaultMapsContributor(domainTranslator DomainsTranslator[Term], config *Config) *DefaultMapsContributor {
	x := &DefaultMapsContributor{domainTranslator: domainTranslator, config: config}
	x.InitBuiltinDomainsContributor(x)
	return x
}

func (x *DefaultMapsContributor) DomainTranslator() DomainsTranslator[Term] {
	return x.domainTranslator
}

// BuiltinDomainTypeTag is classTag[ast.MapType].
func (x *DefaultMapsContributor) BuiltinDomainTypeTag() func(any) (silver.GenericType, bool) {
	return func(a any) (silver.GenericType, bool) {
		if t, ok := a.(*silver.MapType); ok {
			return t, true
		}
		return nil, false
	}
}

func (x *DefaultMapsContributor) DefaultSourceResource() string { return "/dafny_axioms/maps.vpr" }

func (x *DefaultMapsContributor) UserProvidedSourceFilepath() rt.Option[string] {
	return x.config.MapAxiomatizationFile().ToOption()
}

func (x *DefaultMapsContributor) SourceDomainName() string { return "$Map" }

func (x *DefaultMapsContributor) TargetSortFactory(argumentSorts []Sort) Sort {
	rt.Assert(len(argumentSorts) == 2, nil)
	return NewMap(argumentSorts[0], argumentSorts[1])
}
