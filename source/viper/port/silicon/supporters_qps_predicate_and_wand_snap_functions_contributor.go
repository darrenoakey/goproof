// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

/* TODO: Large parts of this code are identical or at least very similar to the code that
 *       implements the support for quantified permissions to fields - merge it
 */

// Source: Silicon src/main/scala/supporters/qps/PredicateAndWandSnapFunctionsContributor.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type PredicateSnapFunctionsContributor[SO, SY, AX any] interface {
	PreambleContributor[SO, SY, AX]
	Is_PredicateSnapFunctionsContributor()
}

/** Creates background definitions for n-tuples of predicate and wand arguments. Currently,
 * snapshot trees are used to built n-tuples.
 *
 * TODO: Using snapshot trees to encode n-tuples of statically known size feels like a dirty
 *       hack. Consider predeclaring and using SMT datatypes instead.
 * TODO: It would be cleaner to have different tuple, trigger etc. classes for predicates and
 *       wands, including: this class, PredicateSnapFunction, PredicateTrigger, and others.
 * TODO: Previously, the functionality of this class was implemented via two classes,
 *       DefaultPredicateSnapFunctionsContributor and DefaultMagicWandSnapFunctionsContributor.
 *       Both needed to declare the same sort ($PSF<Snap>), but Silicon's architecture currently
 *       doesn't directly support filtering out such duplicates.
 *       This should be supported, however.
 *
 * @param preambleReader Used to read parametric preamble files with necessary background definitions.
 * @param termConverter Convert Silicon AST to prover's language, to contribute to its preamble.
 * @param predicateSnapGenerator Determines snapshot sort for predicate. TODO: Get rid of.
 * @param config Config to use.
 */
// DefaultPredicateAndWandSnapFunctionsContributor is the class of the same name.
type DefaultPredicateAndWandSnapFunctionsContributor struct {
 sourceQP *sourceQPPreambleOwner
	rt.SelfHolder
	preambleReader           PreambleReader[string, string]
	termConverter            TermConverter[string, string, string]
	predicateSnapGenerator   *PredicateSnapGenerator
	config                   *Config
	collectedPredicates      *InsertionOrderedSet[*silver.Predicate]
	collectedWandIdentifiers rt.Set[*MagicWandIdentifier]
	collectedSorts           *InsertionOrderedSet[Sort]
	collectedFunctionDecls   []pawPreambleBlock
	collectedAxioms          []pawPreambleBlock
	symbolsAfterAnalysis     []string
	axiomsAfterAnalysis      []string
}

/* PreambleBlock = Comment x Lines */
type pawPreambleBlock = rt.Tuple2[string, []string]

func NewDefaultPredicateAndWandSnapFunctionsContributor(preambleReader PreambleReader[string, string],
	termConverter TermConverter[string, string, string],
	predicateSnapGenerator *PredicateSnapGenerator,
	config *Config) *DefaultPredicateAndWandSnapFunctionsContributor {
 if r,k:=preambleReader.(*SMTLib2PreambleReader);k&&r.sourcePreamble!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected preamble reader native contributor held"})};if c,k:=termConverter.(*TermToSMTLib2Converter);k&&c.sourceSMT!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected term converter native contributor held"})};if predicateSnapGenerator!=nil&&predicateSnapGenerator.sourceSnap!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected PredicateSnapGenerator native contributor held"})}
	x := &DefaultPredicateAndWandSnapFunctionsContributor{
		preambleReader:         preambleReader,
		termConverter:          termConverter,
		predicateSnapGenerator: predicateSnapGenerator,
		config:                 config,
	}
	x.InitSelf(x)
	x.collectedPredicates = InsertionOrderedSetObj_Empty[*silver.Predicate]()
	x.collectedWandIdentifiers = rt.EmptySet[*MagicWandIdentifier]()
	x.collectedSorts = InsertionOrderedSetObj_Empty[Sort]()
	x.collectedFunctionDecls = []pawPreambleBlock{}
	x.collectedAxioms = []pawPreambleBlock{}
	// `val symbolsAfterAnalysis` and `val axiomsAfterAnalysis` are evaluated once, at construction time.
	x.symbolsAfterAnalysis = x.extractPreambleLines(x.collectedFunctionDecls)
	x.axiomsAfterAnalysis = x.extractPreambleLines(x.collectedAxioms)
	return x
}

func (*DefaultPredicateAndWandSnapFunctionsContributor) Is_PreambleContributor()               {}
func (*DefaultPredicateAndWandSnapFunctionsContributor) Is_PredicateSnapFunctionsContributor() {}

/* Lifetime */

func (x *DefaultPredicateAndWandSnapFunctionsContributor) Reset() {
 if x.sourceQP!=nil{if !sourceQPPreambleReset(x,x.sourceQP){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble reset held"})};return}
	x.collectedPredicates = InsertionOrderedSetObj_Empty[*silver.Predicate]()
	x.collectedWandIdentifiers = rt.EmptySet[*MagicWandIdentifier]()
	x.collectedSorts = InsertionOrderedSetObj_Empty[Sort]()
	x.collectedFunctionDecls = []pawPreambleBlock{}
	x.collectedAxioms = []pawPreambleBlock{}
}

func (x *DefaultPredicateAndWandSnapFunctionsContributor) Stop()  {}
func (x *DefaultPredicateAndWandSnapFunctionsContributor) Start() {}

/* Functionality */

func (x *DefaultPredicateAndWandSnapFunctionsContributor) Analyze(program *silver.Program) { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	// TODO: Use next snippet instead?
	//   collectedPredicates =
	//     ast.utility.QuantifiedPermissions.quantifiedPredicates(program, program).toSet
	program.VisitOpt(func(n silver.Node) bool {
		if forall, ok := n.(*silver.Forall); ok {
			if m, ok := silver.QuantifiedPermissionAssertion.Unapply(forall).Unpack(); ok {
				if acc, ok := m.F3.(*silver.PredicateAccessPredicate); ok {
					predicate := program.FindPredicate(rt.As[*silver.PredicateAccess](acc.Loc()).PredicateName())
					x.collectedPredicates = x.collectedPredicates.Incl(predicate)
					return true
				}
			}
			addTriggerPredicateAccesses(forall.Triggers(), program, x)
			return true
		}
		if exists, ok := n.(*silver.Exists); ok {
			addTriggerPredicateAccesses(exists.Triggers(), program, x)
		}
		return true
	})

	x.collectedWandIdentifiers =
		silver.QuantifiedPermissions.QuantifiedMagicWands(program, program).
			Map(func(w *silver.MagicWand) *MagicWandIdentifier { return MagicWandIdentifierObj.Apply(w, program) })

	// WARNING: DefaultSetsContributor contributes a sort that is due to QPs over predicates and wands

	var sorts rt.Set[Sort] = rt.EmptySet[Sort]()
	for _, predicate := range x.collectedPredicates.Iterator() {
		sup := x.predicateSnapGenerator.GetSnap(predicate)
		sorts = sorts.Plus(NewPredicateSnapFunction(sup.F1, predicate.Name()))
	}
	for _, identifier := range x.collectedWandIdentifiers.ToSeq() {
		sorts = sorts.Plus(NewPredicateSnapFunction(MagicWandSnapFunction, identifier.String()))
	}
	x.collectedSorts = InsertionOrderedSetObj_Apply4[Sort](sorts.ToSeq())

	x.collectedFunctionDecls = x.GenerateFunctionDecls()
	x.collectedAxioms = x.GenerateAxioms()
}

// addTriggerPredicateAccesses is the second/third case of the visit in analyze
// (collects PredicateAccess nodes nested in the trigger expressions).
func addTriggerPredicateAccesses(triggers []*silver.Trigger, program *silver.Program, x *DefaultPredicateAndWandSnapFunctionsContributor) {
	for _, tr := range triggers {
		for _, e := range tr.Exps() {
			collected := silver.Node_DeepCollect(e, rt.PF[silver.Node, *silver.PredicateAccess](func(n silver.Node) (*silver.PredicateAccess, bool) {
				pa, ok := n.(*silver.PredicateAccess)
				return pa, ok
			}))
			for _, pa := range collected {
				x.collectedPredicates = x.collectedPredicates.Incl(rt.As[*silver.Predicate](pa.Loc(program)))
			}
		}
	}
}

func (x *DefaultPredicateAndWandSnapFunctionsContributor) extractPreambleLines(from ...[]pawPreambleBlock) []string { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	var out []string
	for _, blocks := range from {
		for _, b := range blocks {
			out = rt.Concat(out, b.F2)
		}
	}
	return out
}

func (x *DefaultPredicateAndWandSnapFunctionsContributor) emitPreambleLines(sink ProverLike, from ...[]pawPreambleBlock) { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	for _, blocks := range from {
		for _, b := range blocks {
			comment := b.F1
			declarations := b.F2
			sink.Comment(func() string { return comment })
			sink.Emit2(declarations)
		}
	}
}

func (x *DefaultPredicateAndWandSnapFunctionsContributor) GenerateFunctionDecls() []pawPreambleBlock { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	snapsTemplateFile := "/predicate_snap_functions_declarations.smt2"

	var predicatesPreamble []pawPreambleBlock
	for _, p := range x.collectedPredicates.Iterator() {
		snapSort := x.predicateSnapGenerator.GetSnap(p).F1
		id := p.Name()
		substitutions := rt.MapOf(
			rt.T2("$PRD$", id),
			rt.T2("$S$", x.termConverter.Convert2(snapSort)),
		)
		declarations := x.preambleReader.ReadParametricPreamble(snapsTemplateFile, substitutions)

		predicatesPreamble = append(predicatesPreamble, rt.T2[string, []string](fmt.Sprintf("%s [%s: %s]", snapsTemplateFile, id, rt.Str(snapSort)), declarations))
	}

	var wandsPreamble []pawPreambleBlock
	for _, wandIdentifier := range x.collectedWandIdentifiers.ToSeq() {
		snapSort := MagicWandSnapFunction
		id := wandIdentifier.String()
		substitutions := rt.MapOf(
			rt.T2("$PRD$", id),
			rt.T2("$S$", x.termConverter.Convert2(snapSort)),
		)
		declarations := x.preambleReader.ReadParametricPreamble(snapsTemplateFile, substitutions)

		wandsPreamble = append(wandsPreamble, rt.T2[string, []string](fmt.Sprintf("%s [%s: %s]", snapsTemplateFile, rt.Str(wandIdentifier.GhostFreeWand()), rt.Str(snapSort)), declarations))
	}

	// Both operands are sets of (comment, lines) pairs, hence duplicates are dropped.
	return rt.Distinct(rt.Concat(predicatesPreamble, wandsPreamble))
}

func (x *DefaultPredicateAndWandSnapFunctionsContributor) GenerateAxioms() []pawPreambleBlock { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	templateFile := "/predicate_snap_functions_axioms.smt2"
	if x.config.DisableISCTriggers().Apply() {
		templateFile = "/predicate_snap_functions_axioms_no_triggers.smt2"
	}

	var predicatesPreamble []pawPreambleBlock
	for _, p := range x.collectedPredicates.Iterator() {
		sort_ := x.predicateSnapGenerator.GetSnap(p).F1
		id := p.Name()
		substitutions := rt.MapOf(
			rt.T2("$PRD$", id),
			rt.T2("$S$", x.termConverter.Convert2(sort_)),
		)
		declarations := x.preambleReader.ReadParametricPreamble(templateFile, substitutions)

		predicatesPreamble = append(predicatesPreamble, rt.T2[string, []string](fmt.Sprintf("%s [%s: %s]", templateFile, id, rt.Str(sort_)), declarations))
	}

	var wandsPreamble []pawPreambleBlock
	for _, wandIdentifier := range x.collectedWandIdentifiers.ToSeq() {
		sort_ := MagicWandSnapFunction // predicateSnapGenerator.getSnap(wandIdentifier)._1
		id := wandIdentifier.String()
		substitutions := rt.MapOf(
			rt.T2("$PRD$", id),
			rt.T2("$S$", x.termConverter.Convert2(sort_)),
		)
		declarations := x.preambleReader.ReadParametricPreamble(templateFile, substitutions)

		wandsPreamble = append(wandsPreamble, rt.T2[string, []string](fmt.Sprintf("%s [%s: %s]", templateFile, id, rt.Str(sort_)), declarations))
	}

	// Both operands are sets of (comment, lines) pairs, hence duplicates are dropped.
	return rt.Distinct(rt.Concat(predicatesPreamble, wandsPreamble))
}

func (x *DefaultPredicateAndWandSnapFunctionsContributor) SortsAfterAnalysis() []Sort { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	return x.collectedSorts.Iterator()
}

func (x *DefaultPredicateAndWandSnapFunctionsContributor) DeclareSortsAfterAnalysis(sink ProverLike) { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	for _, s := range x.SortsAfterAnalysis() {
		sink.Declare(SortDeclObj.Apply(s))
	}
}

func (x *DefaultPredicateAndWandSnapFunctionsContributor) SymbolsAfterAnalysis() []string { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	return x.symbolsAfterAnalysis
}

func (x *DefaultPredicateAndWandSnapFunctionsContributor) DeclareSymbolsAfterAnalysis(sink ProverLike) { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	x.emitPreambleLines(sink, x.collectedFunctionDecls)
}

func (x *DefaultPredicateAndWandSnapFunctionsContributor) AxiomsAfterAnalysis() []string { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	return x.axiomsAfterAnalysis
}

func (x *DefaultPredicateAndWandSnapFunctionsContributor) EmitAxiomsAfterAnalysis(sink ProverLike) { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	x.emitPreambleLines(sink, x.collectedAxioms)
}

func (x *DefaultPredicateAndWandSnapFunctionsContributor) UpdateGlobalStateAfterAnalysis() { /* Nothing to contribute*/
}
