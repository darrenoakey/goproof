// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/DefaultSetsContributor.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DefaultSetsContributor is the contributor for the builtin $Set domain.
type DefaultSetsContributor struct {
	BuiltinDomainsContributorBase
    sourceConcrete *sourceBuiltinConcreteOwner
	domainTranslator     DomainsTranslator[Term]
	config               *Config
	defaultSourceRes     rt.Lazy[string]
	userProvidedFilepath rt.Option[string]
	sourceDomain         string
}

func (*DefaultSetsContributor) Is_BuiltinDomainsContributor() {}

func NewDefaultSetsContributor(domainTranslator DomainsTranslator[Term], config *Config) *DefaultSetsContributor {
	x := &DefaultSetsContributor{domainTranslator: domainTranslator, config: config}
	x.InitBuiltinDomainsContributor(x)
	x.userProvidedFilepath = config.SetAxiomatizationFile().ToOption()
	x.sourceDomain = "$Set"
	return x
}

func (x *DefaultSetsContributor) DomainTranslator() DomainsTranslator[Term] {
    x.requireOrdinaryBuiltinDomains()
    
	return x.domainTranslator
}

// BuiltinDomainTypeTag is classTag[ast.SetType].
func (x *DefaultSetsContributor) BuiltinDomainTypeTag() func(any) (silver.GenericType, bool) {
    x.requireOrdinaryBuiltinDomains()
    
	return func(a any) (silver.GenericType, bool) {
		if t, ok := a.(*silver.SetType); ok {
			return t, true
		}
		return nil, false
	}
}

func (x *DefaultSetsContributor) DefaultSourceResource() string {
    x.requireOrdinaryBuiltinDomains()
    
	return x.defaultSourceRes.Get(func() string {
		if VerifierObj.Config().UseOldAxiomatization().Apply() {
			return "/dafny_axioms/sets_old.vpr"
		}
		return "/dafny_axioms/sets.vpr"
	})
}

func (x *DefaultSetsContributor) UserProvidedSourceFilepath() rt.Option[string] {
    x.requireOrdinaryBuiltinDomains()
    
	return x.userProvidedFilepath
}

func (x *DefaultSetsContributor) SourceDomainName() string {
    x.requireOrdinaryBuiltinDomains()
     return x.sourceDomain }

// ComputeGroundTypeInstances overrides BuiltinDomainsContributorBase.computeGroundTypeInstances.
func (x *DefaultSetsContributor) ComputeGroundTypeInstances(program *silver.Program) *InsertionOrderedSet[silver.GenericType] {
    x.requireOrdinaryBuiltinDomains()
    
	setTypeInstances := x.BuiltinDomainsContributorBase.ComputeGroundTypeInstances(program)

	/* Axioms generated for quantified permissions depend on sets.
	 * Hence, we add the appropriate set types iff quantified permissions are used in the program.
	 *
	 * TODO: It shouldn't be the responsibility of the sets contributor to add set types
	 *       required by QPs. Rather, this should be done by DefaultFieldValueFunctionContributor
	 *       and DefaultPredicateAndWandSnapFunctionsContributor.
	 *       However, it is currently not (easily) possible for the latter to contribute instances
	 *       of set axioms.
	 */
	containsResourceAccess := func(triggers []*silver.Trigger) bool {
		return rt.Exists(rt.FlatMap(triggers, func(t *silver.Trigger) []silver.Exp { return t.Exps() }), func(e silver.Exp) bool {
			return silver.Node_ExistsDefined[struct{}](e, func(n silver.Node) (struct{}, bool) {
				_, ok := n.(silver.ResourceAccess)
				return struct{}{}, ok
			})
		})
	}
	used := silver.Node_ExistsDefined[struct{}](program, func(n silver.Node) (struct{}, bool) {
		if f, ok := n.(*silver.Forall); ok && containsResourceAccess(f.Triggers()) {
			return struct{}{}, true
		}
		if q, ok := n.(*silver.Exists); ok && containsResourceAccess(q.Triggers()) {
			return struct{}{}, true
		}
		if q, ok := n.(silver.QuantifiedExp); ok && !q.IsPure() {
			return struct{}{}, true
		}
		return struct{}{}, false
	})

	if used {
		for _, f := range program.Fields() {
			setTypeInstances = setTypeInstances.Incl(silver.NewSetType(f.Typ()))
		}

		setTypeInstances = setTypeInstances.Incl(silver.NewSetType(silver.Ref)) /* $FVF.domain_f is of type Set[Ref] */

		/* $PSF.domain_p is of type Set[Snap], and a corresponding instantiation of the set axioms
		 * is thus needed. Currently, such an instantiation is supported only for Viper types.
		 * Hence, we use an embedding of Silicon's sorts.Snap into Viper's type system, via a Viper
		 * extension type. */
		setTypeInstances = setTypeInstances.Incl(silver.NewSetType(NewViperEmbedding(Snap)))
	}

	/* The domain of maps depend on sets, for representing the domain and codomain/range of any map.
	 * Hence, for every instance of a map type found in the program, we add the appropriate set types.
	 *
	 * TODO: It should not be the responsibility of the set contributor to add set types required for maps.
	 *       However, there currently doesn't seem to be a good way to do this elsewhere.
	 */
	for _, t := range program.GroundTypeInstances().ToSeq() {
		if mt, ok := t.(*silver.MapType); ok {
			setTypeInstances = setTypeInstances.Incl(silver.NewSetType(mt.KeyType()))
			setTypeInstances = setTypeInstances.Incl(silver.NewSetType(mt.ValueType()))
		}
	}

	return setTypeInstances
}

func (x *DefaultSetsContributor) TargetSortFactory(argumentSorts []Sort) Sort {
    x.requireOrdinaryBuiltinDomains()
    
	rt.Assert(len(argumentSorts) == 1, nil)
	return NewSet(argumentSorts[0])
}
