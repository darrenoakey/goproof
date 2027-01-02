// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/DefaultSequencesContributor.scala

package silicon

import (
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DefaultSequencesContributor is the contributor for the builtin $Seq domain.
type DefaultSequencesContributor struct {
	BuiltinDomainsContributorBase
    sourceConcrete *sourceBuiltinConcreteOwner
	domainTranslator     DomainsTranslator[Term]
	config               *Config
	defaultSourceRes     rt.Lazy[string]
	userProvidedFilepath rt.Option[string]
	sourceDomain         string
}

func (*DefaultSequencesContributor) Is_BuiltinDomainsContributor() {}

func NewDefaultSequencesContributor(domainTranslator DomainsTranslator[Term], config *Config) *DefaultSequencesContributor {
	x := &DefaultSequencesContributor{domainTranslator: domainTranslator, config: config}
	x.InitBuiltinDomainsContributor(x)
	x.userProvidedFilepath = config.SequenceAxiomatizationFile().ToOption()
	x.sourceDomain = "$Seq"
	return x
}

func (x *DefaultSequencesContributor) DomainTranslator() DomainsTranslator[Term] {
    x.requireOrdinaryBuiltinDomains()
    
	return x.domainTranslator
}

// BuiltinDomainTypeTag is classTag[ast.SeqType].
func (x *DefaultSequencesContributor) BuiltinDomainTypeTag() func(any) (silver.GenericType, bool) {
    x.requireOrdinaryBuiltinDomains()
    
	return func(a any) (silver.GenericType, bool) {
		if t, ok := a.(*silver.SeqType); ok {
			return t, true
		}
		return nil, false
	}
}

func (x *DefaultSequencesContributor) DefaultSourceResource() string {
    x.requireOrdinaryBuiltinDomains()
    
	return x.defaultSourceRes.Get(func() string {
		if VerifierObj.Config().UseOldAxiomatization().Apply() {
			return "/dafny_axioms/sequences_old.vpr"
		}
		return "/dafny_axioms/sequences.vpr"
	})
}

func (x *DefaultSequencesContributor) UserProvidedSourceFilepath() rt.Option[string] {
    x.requireOrdinaryBuiltinDomains()
    
	return x.userProvidedFilepath
}

func (x *DefaultSequencesContributor) SourceDomainName() string {
    x.requireOrdinaryBuiltinDomains()
     return x.sourceDomain }

// TransformSourceDomainInstance overrides BuiltinDomainsContributorBase.transformSourceDomainInstance.
func (x *DefaultSequencesContributor) TransformSourceDomainInstance(sequenceDomainInstance *silver.Domain, typ *silver.DomainType) *silver.Domain {
    x.requireOrdinaryBuiltinDomains()
    
	// sequences.vpr (val sourceResource) contains functions and axioms for generic sequences (Seq[E]), and those
	// for integer sequences (Seq[Int]): currently, function Seq_range and corresponding axioms.
	// Since the function isn't generic but nevertheless included in each sequence domain instance Silicon emits
	// (e.g. part of Seq[Int] and of Seq[Ref]), the function would be declared multiple times on the SMT level,
	// which isn't allowed. In order to prevent this, non-generic functions and axioms are removed from all sequence
	// domain instances but Seq[Int].

	if rt.Equal(typ.TypVarsMap().Entries()[0].F2, silver.Int) {
		return sequenceDomainInstance
	}
	// TODO: Generalise code once more functions (and/or axioms) are affected
	functions := rt.FilterNot(sequenceDomainInstance.Functions(), func(f *silver.DomainFunc) bool {
		return f.Name() == "Seq_range"
	})
	axioms := rt.FilterNot(sequenceDomainInstance.Axioms(), func(a silver.DomainAxiom) bool {
		named, ok := a.(*silver.NamedDomainAxiom)
		return ok && strings.HasPrefix(named.Name(), "Seq_range_")
	})

	return silver.NewDomain(sequenceDomainInstance.Name(), functions, axioms, sequenceDomainInstance.TypVars(),
		sequenceDomainInstance.Interpretations(), sequenceDomainInstance.Pos(), sequenceDomainInstance.Info(), sequenceDomainInstance.ErrT())
}

func (x *DefaultSequencesContributor) TargetSortFactory(argumentSorts []Sort) Sort {
    x.requireOrdinaryBuiltinDomains()
    
	rt.Assert(len(argumentSorts) == 1, nil)
	return NewSeq(argumentSorts[0])
}
