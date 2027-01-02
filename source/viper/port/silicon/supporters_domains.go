// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/Domains.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DomainsContributor is trait DomainsContributor[SO, SY, AX, UA].
type DomainsContributor[SO, SY, AX, UA any] interface {
	PreambleContributor[SO, SY, AX]
	Is_DomainsContributor()
	UniquenessAssumptionsAfterAnalysis() []UA
	EmitUniquenessAssumptionsAfterAnalysis(sink ProverLike)
}

// DefaultDomainsContributor is class DefaultDomainsContributor(symbolConverter, domainTranslator).
type DefaultDomainsContributor struct {
    sourceUserDomain *sourceUserDomainOwner
	rt.SelfHolder
	symbolConverter    SymbolConverter
	domainTranslator   DomainsTranslator[Term]
	collectedSorts     *InsertionOrderedSet[Sort]
	collectedFunctions *InsertionOrderedSet[*DomainFun]
	collectedAxioms    *InsertionOrderedSet[rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]]
	uniqueSymbols      *MultiMap[Sort, *DomainFun]
}

func NewDefaultDomainsContributor(symbolConverter SymbolConverter, domainTranslator DomainsTranslator[Term]) *DefaultDomainsContributor {
    if c,k:=symbolConverter.(*DefaultSymbolConverterImpl);k&&c!=nil&&c.sourceConverter!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source DefaultDomainsContributor native constructor held"})}
    if c,k:=symbolConverter.(*BuiltinDomainAwareSymbolConverter);k&&c!=nil&&c.sourceBuiltinAware!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source DefaultDomainsContributor native constructor held"})}
    if d,k:=domainTranslator.(*DefaultDomainsTranslator);k&&d!=nil&&d.sourceDomainsTranslator!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source DefaultDomainsContributor native constructor held"})}
	x := &DefaultDomainsContributor{symbolConverter: symbolConverter, domainTranslator: domainTranslator}
	x.InitSelf(x)
	x.collectedSorts = InsertionOrderedSetObj_Empty[Sort]()
	x.collectedFunctions = InsertionOrderedSetObj_Empty[*DomainFun]()
	x.collectedAxioms = InsertionOrderedSetObj_Empty[rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]]()
	x.uniqueSymbols = MultiMap_MultiMapObj_Empty[Sort, *DomainFun]()
	return x
}

func (*DefaultDomainsContributor) Is_PreambleContributor() {}
func (*DefaultDomainsContributor) Is_DomainsContributor()  {}

/* Lifetime */

func (x *DefaultDomainsContributor) Reset() {
    x.requireOrdinaryUserDomain()
	x.collectedSorts = InsertionOrderedSetObj_Empty[Sort]()
	x.collectedFunctions = InsertionOrderedSetObj_Empty[*DomainFun]()
	x.collectedAxioms = InsertionOrderedSetObj_Empty[rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]]()
	x.uniqueSymbols = MultiMap_MultiMapObj_Empty[Sort, *DomainFun]()
}

func (x *DefaultDomainsContributor) Start() {}
func (x *DefaultDomainsContributor) Stop()  {}

/* Functionality */

func (x *DefaultDomainsContributor) Analyze(program *silver.Program) {
    x.requireOrdinaryUserDomain()
	/* Compute necessary instances of all user-declared Viper domains */
	necessaryDomainTypes := []*silver.DomainType{}
	for _, t := range program.GroundTypeInstances().ToSeq() {
		if d, ok := t.(*silver.DomainType); ok {
			necessaryDomainTypes = append(necessaryDomainTypes, d)
		}
	}

	/* A map from domain names to domain nodes */
	domainNameMap := rt.EmptyMap[string, *silver.Domain]()
	for _, d := range program.Domains() {
		domainNameMap = domainNameMap.Updated(d.Name(), d)
	}

	/* For each necessary domain type, instantiate the corresponding domain */
	instantiatedDomains := rt.EmptySet[*silver.Domain]()
	for _, cdt := range necessaryDomainTypes {
		instantiatedDomains = instantiatedDomains.Plus(domainNameMap.Apply(cdt.DomainName()).Instantiate(cdt, program))
	}

	x.collectDomainSorts(necessaryDomainTypes)
	x.collectDomainMembers(instantiatedDomains, program)
}

func (x *DefaultDomainsContributor) collectDomainSorts(domainTypes []*silver.DomainType) {
    x.requireOrdinaryUserDomain()
	rt.Assert(rt.Forall(domainTypes, func(d *silver.DomainType) bool { return d.IsConcrete() }), func() string {
		return "Expected only concrete domain types"
	})

	for _, domainType := range domainTypes {
		domainSort := x.symbolConverter.ToSort(domainType)
		x.collectedSorts = x.collectedSorts.Incl(domainSort)
	}
}

func (x *DefaultDomainsContributor) collectDomainMembers(instantiatedDomains rt.Set[*silver.Domain], program *silver.Program) {
    x.requireOrdinaryUserDomain()
	/* Since domain member instances come with Silver types, but the corresponding prover
	 * declarations work with Silicon sorts, it can happen that two instances with different types
	 * result in the same function declaration because the types are mapped to the same sort(s).
	 *
	 * Another source of potential declaration duplication is, that the set of domain member
	 * instances can contain two function instances where the type variable mapping of one
	 * instance is a subset of the mapping of the other. For example:
	 *   function foo(a: A): Int    with (A -> Int)
	 *   function foo(a: A): Int    with (A -> Int, B -> Ref)
	 * This can happen if the declaring domain contains more type variables than are used by the
	 * function.
	 */

	instantiatedDomains.Foreach(func(domain *silver.Domain) {
		for _, function := range domain.Functions() {
			if function.Interpretation().IsEmpty() {
				fct := rt.As[*DomainFun](x.symbolConverter.ToFunction(function, program))

				x.collectedFunctions = x.collectedFunctions.Incl(fct)

				if function.Unique() {
					rt.Assert(len(function.FormalArgs()) == 0, func() string {
						return "Expected unique domain functions to not take arguments, but found " + rt.Str(function)
					})

					x.uniqueSymbols = NewMultiMap(x.uniqueSymbols.AddBinding(fct.ResultSort(), fct))
				}
			}
		}

		isAnalysisForDomainEnabled := DependencyAnalyzerObj.ExtractEnableAnalysisFromInfo(domain.Info()).GetOrElse(func() bool { return true })

		for _, axiom := range domain.Axioms() {
			tAx := x.domainTranslator.TranslateAxiom(axiom, x.symbolConverter.ToSort, false)
			tAxPres := FunctionPreconditionTransformer.Transform(tAx, program)
			enableAnalysis := VerifierObj.Config().IsDependencyAnalysisEnabled() &&
				DependencyAnalyzerObj.ExtractEnableAnalysisFromInfo(axiom.Info()).GetOrElse(func() bool { return isAnalysisForDomainEnabled })
			analysisInfos := AnalysisInfosObj.Default(enableAnalysis).AddInfo(axiom.Exp().Info(), axiom.Exp())
			x.collectedAxioms = x.collectedAxioms.Incl(rt.T2[Term, *DependencyAnalysisAxiomInfo](
				AndObj.Apply(tAxPres, tAx), NewDependencyAnalysisAxiomInfo(analysisInfos, domain.Name())))
		}
	})
}

func (x *DefaultDomainsContributor) SortsAfterAnalysis() []Sort {
    x.requireOrdinaryUserDomain()
	return x.collectedSorts.Iterator()
}

func (x *DefaultDomainsContributor) DeclareSortsAfterAnalysis(sink ProverLike) {
    x.requireOrdinaryUserDomain()
	for _, s := range x.collectedSorts.Iterator() {
		sink.Declare(SortDeclObj.Apply(s))
	}
}

func (x *DefaultDomainsContributor) SymbolsAfterAnalysis() []*DomainFun {
    x.requireOrdinaryUserDomain()
	return x.collectedFunctions.Iterator()
}

func (x *DefaultDomainsContributor) DeclareSymbolsAfterAnalysis(sink ProverLike) {
    x.requireOrdinaryUserDomain()
	for _, f := range x.collectedFunctions.Iterator() {
		sink.Declare(FunctionDeclObj.Apply(f))
	}
}

func (x *DefaultDomainsContributor) AxiomsAfterAnalysis() []Term {
    x.requireOrdinaryUserDomain()
	return rt.Map1(x.collectedAxioms.Iterator(), func(t rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]) Term { return t.F1 })
}

func (x *DefaultDomainsContributor) EmitAxiomsAfterAnalysis(sink ProverLike) {
    x.requireOrdinaryUserDomain()
	sink.AssumeAxiomsWithAnalysisInfo(x.collectedAxioms, "Domain axioms")
}

func (x *DefaultDomainsContributor) UniquenessAssumptionsAfterAnalysis() []Term {
    x.requireOrdinaryUserDomain()
	return rt.Map1(x.uniqueSymbols.Map().Values(), func(set rt.Set[*DomainFun]) Term {
		return DistinctObj.Apply(set)
	})
}

func (x *DefaultDomainsContributor) EmitUniquenessAssumptionsAfterAnalysis(sink ProverLike) {
    x.requireOrdinaryUserDomain()
	sink.AssumeAxioms(InsertionOrderedSetObj_Apply4[Term](x.UniquenessAssumptionsAfterAnalysis()), "Uniqueness axioms")
}

func (x *DefaultDomainsContributor) UpdateGlobalStateAfterAnalysis() { /* Nothing to contribute*/ }

// DomainsTranslator is trait DomainsTranslator[R].
type DomainsTranslator[R any] interface {
	Is_DomainsTranslator()
	TranslateAxiom(ax silver.DomainAxiom, toSort func(silver.Type) Sort, builtin bool) R
}

// DefaultDomainsTranslator is class DefaultDomainsTranslator() extends DomainsTranslator[Term] with ExpressionTranslator.
type DefaultDomainsTranslator struct {
	ExpressionTranslatorBase
}

func NewDefaultDomainsTranslator() *DefaultDomainsTranslator {
	x := &DefaultDomainsTranslator{}
	x.InitExpressionTranslator(x)
	return x
}

func (*DefaultDomainsTranslator) Is_DomainsTranslator() {}

// TranslateAxiom: the default argument is builtin = false.
func (x *DefaultDomainsTranslator) TranslateAxiom(ax silver.DomainAxiom, toSort func(silver.Type) Sort, builtin bool) Term {
	x.SetIsBuiltin(builtin)
	res := x.Self().(ExpressionTranslator).Translate(toSort, ax.Exp())
	if q, ok := res.(*Quantification); ok && q.Name() == "" {
		var qid string
		if named, ok := ax.(*silver.NamedDomainAxiom); ok {
			qid = "prog." + named.Name()
		} else {
			qid = ""
		}
		// apply(q, vars, body, triggers, name, weight): isGlobal is not carried over
		res = QuantificationObj.Apply4(q.Q(), q.Vars(), q.Body(), q.Triggers(), qid, q.Weight())
	}
	x.SetIsBuiltin(false)
	return res
}
