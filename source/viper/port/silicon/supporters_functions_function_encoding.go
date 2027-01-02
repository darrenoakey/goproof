// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/functions/FunctionEncoding.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

/** Encapsulates how heap-dependent functions are axiomatised: which state parameters
 * function symbols take, how their definitional axioms are triggered, and which
 * auxiliary symbols and axioms accompany them. The default encoding passes a single
 * snapshot argument; alternative heap encodings may e.g. pass heap arguments instead.
 */
type FunctionEncoding interface {
	Is_FunctionEncoding()
	/** The formal state parameters of a heap-dependent function, prepended to its value
	 *  parameters, and quantified over in the function's axioms. */
	StateArgs(function *silver.Function, program *silver.Program, identifierFactory IdentifierFactory) []*Var
	/** Post-processes a generated axiom, e.g. to replace state-argument placeholders
	 *  in recorded terms with the formal state parameters. */
	AdaptAxiom(t Term, data *FunctionData) Term
	/** Additional function symbols to declare for a function (e.g. frame functions). */
	AuxiliaryFunctions(data *FunctionData) []*Fun
	/** Additional axioms to emit after a function's well-definedness check
	 *  (e.g. frame axioms). */
	AuxiliaryAxioms(data *FunctionData) []Term
	/** Additional declarations recorded when a function's well-definedness phase
	 *  completes (e.g. auxiliary functions introduced while computing frames). */
	DeclsAfterWellDefinedness(data *FunctionData) []Decl
	/** The state argument of a predicate-trigger application occurring in a
	 *  function's axioms. */
	PredicateTriggerStateArg(data *FunctionData, predAcc *silver.PredicateAccess, translator *HeapAccessReplacingExpressionTranslator) Term
	/** The definitional axiom of a function, given the axiom's body and the
	 *  (already filtered) predicate-trigger applications. */
	DefinitionalAxiom(data *FunctionData, body Term, predicateTriggers []*App) Term
	/** The translation of a heap-dependent function application occurring inside
	 *  another function, given the applicable to use, the application's recorded
	 *  snapshot and its translated value arguments. */
	TranslateFunctionApp(fun Applicable, snap Term, args []Term, func_ *silver.Function, program *silver.Program) Term
}

// FunctionEncodingBase carries the default implementations of trait FunctionEncoding.
type FunctionEncodingBase struct {
	rt.SelfHolder
 sourceDefaultEncoding *sourceDefaultFunctionEncodingOwner
}

func (*FunctionEncodingBase) Is_FunctionEncoding() {}

// AdaptAxiom is `def adaptAxiom(t: Term, data: FunctionData): Term = t // TODO ake: track this in the dependency analysis?`.
func (*FunctionEncodingBase) AdaptAxiom(t Term, data *FunctionData) Term { return t }

/** Additional function symbols to declare for a function (e.g. frame functions). */
func (b *FunctionEncodingBase) AuxiliaryFunctions(data *FunctionData) []*Fun { b.requireOrdinaryDefaultEncoding(); return []*Fun{} }

/** Additional axioms to emit after a function's well-definedness check
 *  (e.g. frame axioms). */
func (b *FunctionEncodingBase) AuxiliaryAxioms(data *FunctionData) []Term { b.requireOrdinaryDefaultEncoding(); return []Term{} }

/** Additional declarations recorded when a function's well-definedness phase
 *  completes (e.g. auxiliary functions introduced while computing frames). */
func (b *FunctionEncodingBase) DeclsAfterWellDefinedness(data *FunctionData) []Decl { b.requireOrdinaryDefaultEncoding(); return []Decl{} }

// DefaultFunctionEncoding is class DefaultFunctionEncoding extends FunctionEncoding.
type DefaultFunctionEncoding struct {
	FunctionEncodingBase
}

func NewDefaultFunctionEncoding() *DefaultFunctionEncoding {
	x := &DefaultFunctionEncoding{}
	x.InitSelf(x)
	return x
}

func (x *DefaultFunctionEncoding) StateArgs(function *silver.Function, program *silver.Program, identifierFactory IdentifierFactory) []*Var {
 x.requireOrdinaryDefaultEncoding()
	return []*Var{Predef.Qs()}
}

func (x *DefaultFunctionEncoding) PredicateTriggerStateArg(data *FunctionData, predAcc *silver.PredicateAccess, translator *HeapAccessReplacingExpressionTranslator) Term {
 x.requireOrdinaryDefaultEncoding()
	ptype := rt.None[silver.PType]()
	if VerifierObj.Config().EnableDebugging().Apply() {
		ptype = rt.Some[silver.PType](silver.NewPUnknown())
	}
	return translator.GetOrFail[silver.LocationAccess](data.locToSnap, predAcc, []ExpContext{}, Snap, ptype)
}

func (x *DefaultFunctionEncoding) DefinitionalAxiom(data *FunctionData, body Term, predicateTriggers []*App) Term {
 x.requireOrdinaryDefaultEncoding()
	var actualPredicateTriggers []*Trigger
	for _, pt := range predicateTriggers {
		actualPredicateTriggers = append(actualPredicateTriggers, NewTrigger([]Term{data.triggerFunctionApplication, pt}))
	}
	allTriggers := rt.Concat([]*Trigger{NewTrigger([]Term{data.functionApplication})}, actualPredicateTriggers)

	return Forall.Apply10(data.arguments, body, allTriggers)
}

func (x *DefaultFunctionEncoding) TranslateFunctionApp(fun Applicable, snap Term, args []Term, func_ *silver.Function, program *silver.Program) Term {
 x.requireOrdinaryDefaultEncoding()
	return AppObj.Apply2(fun, rt.Prepend(snap, args))
}
