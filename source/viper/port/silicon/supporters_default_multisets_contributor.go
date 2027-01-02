// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/DefaultMultisetsContributor.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DefaultMultisetsContributor is the contributor for the builtin $Multiset domain.
type DefaultMultisetsContributor struct {
	BuiltinDomainsContributorBase
	domainTranslator     DomainsTranslator[Term]
	config               *Config
	defaultSourceRes     rt.Lazy[string]
	userProvidedFilepath rt.Option[string]
	sourceDomain         string
}

func (*DefaultMultisetsContributor) Is_BuiltinDomainsContributor() {}

func NewDefaultMultisetsContributor(domainTranslator DomainsTranslator[Term], config *Config) *DefaultMultisetsContributor {
	x := &DefaultMultisetsContributor{domainTranslator: domainTranslator, config: config}
	x.InitBuiltinDomainsContributor(x)
	x.userProvidedFilepath = config.MultisetAxiomatizationFile().ToOption()
	x.sourceDomain = "$Multiset"
	return x
}

func (x *DefaultMultisetsContributor) DomainTranslator() DomainsTranslator[Term] {
	return x.domainTranslator
}

// BuiltinDomainTypeTag is classTag[ast.MultisetType].
func (x *DefaultMultisetsContributor) BuiltinDomainTypeTag() func(any) (silver.GenericType, bool) {
	return func(a any) (silver.GenericType, bool) {
		if t, ok := a.(*silver.MultisetType); ok {
			return t, true
		}
		return nil, false
	}
}

func (x *DefaultMultisetsContributor) DefaultSourceResource() string {
	return x.defaultSourceRes.Get(func() string {
		if VerifierObj.Config().UseOldAxiomatization().Apply() {
			return "/dafny_axioms/multisets_old.vpr"
		}
		return "/dafny_axioms/multisets.vpr"
	})
}

func (x *DefaultMultisetsContributor) UserProvidedSourceFilepath() rt.Option[string] {
	return x.userProvidedFilepath
}

func (x *DefaultMultisetsContributor) SourceDomainName() string { return x.sourceDomain }

func (x *DefaultMultisetsContributor) TargetSortFactory(argumentSorts []Sort) Sort {
	rt.Assert(len(argumentSorts) == 1, nil)
	return NewMultiset(argumentSorts[0])
}
