// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/QuantifiedChunkSupport.scala

package silicon

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// InverseFunctionsFields holds exactly the constructor parameters of InverseFunctions.
type InverseFunctionsFields struct {
	condition                  Term
	invertibles                []Term
	invertibleExps             rt.Option[[]silver.Exp]
	additionalArguments        []Term
	axiomInversesOfInvertibles *Quantification
	axiomInvertiblesOfInverses *Quantification
	qvarExps                   rt.Option[[]*silver.LocalVarDecl]
	qvarsToInverses            rt.Map[*Var, Function]
	qvarsToImages              rt.Map[*Var, Function]
}

/* InverseFunctions: Inverse functions of a single quantified permission assertion.
 *
 * A quantified chunk stores a sequence of these (see [[viper.silicon.state.QuantifiedBasicChunk]]):
 * a freshly created chunk has exactly one instance, but merging chunks during state consolidation
 * (possible in the greedy QP modes, see the state consolidator) combines chunks that originate
 * from different quantified permission assertions, and the merged chunk retains the inverse
 * functions of all of its origin chunks. This is necessary for completeness: the inverse
 * functions act as triggers for the chunk (in the definitional axioms, permission-upper-bound
 * assumptions, and the chunk matching heuristics), and all of them must remain available after
 * a merge.
 */
type InverseFunctions struct {
	InverseFunctionsFields
	inverses           []Function
	images             []Function
	definitionalAxioms []*Quantification
	toString           rt.Lazy[string]
}

func NewInverseFunctions(condition Term,
	invertibles []Term,
	invertibleExps rt.Option[[]silver.Exp],
	additionalArguments []Term,
	axiomInversesOfInvertibles *Quantification,
	axiomInvertiblesOfInverses *Quantification,
	qvarExps rt.Option[[]*silver.LocalVarDecl],
	qvarsToInverses rt.Map[*Var, Function],
	qvarsToImages rt.Map[*Var, Function]) *InverseFunctions {

	return newInverseFunctionsFrom(InverseFunctionsFields{
		condition:                  condition,
		invertibles:                invertibles,
		invertibleExps:             invertibleExps,
		additionalArguments:        additionalArguments,
		axiomInversesOfInvertibles: axiomInversesOfInvertibles,
		axiomInvertiblesOfInverses: axiomInvertiblesOfInverses,
		qvarExps:                   qvarExps,
		qvarsToInverses:            qvarsToInverses,
		qvarsToImages:              qvarsToImages,
	})
}

// newInverseFunctionsFrom runs the class body, i.e. computes every derived val.
func newInverseFunctionsFrom(f InverseFunctionsFields) *InverseFunctions {
	x := &InverseFunctions{InverseFunctionsFields: f}
	x.inverses = f.qvarsToInverses.Values()
	x.images = f.qvarsToImages.Values()
	x.definitionalAxioms = []*Quantification{f.axiomInversesOfInvertibles, f.axiomInvertiblesOfInverses}
	return x
}

// Copy is the copy(...) of the case class.
func (x *InverseFunctions) Copy(set func(c *InverseFunctionsFields)) *InverseFunctions {
	c := x.InverseFunctionsFields
	set(&c)
	return newInverseFunctionsFrom(c)
}

func (x *InverseFunctions) Condition() Term                         { return x.condition }
func (x *InverseFunctions) Invertibles() []Term                     { return x.invertibles }
func (x *InverseFunctions) InvertibleExps() rt.Option[[]silver.Exp] { return x.invertibleExps }
func (x *InverseFunctions) AdditionalArguments() []Term             { return x.additionalArguments }
func (x *InverseFunctions) AxiomInversesOfInvertibles() *Quantification {
	return x.axiomInversesOfInvertibles
}
func (x *InverseFunctions) AxiomInvertiblesOfInverses() *Quantification {
	return x.axiomInvertiblesOfInverses
}
func (x *InverseFunctions) QvarExps() rt.Option[[]*silver.LocalVarDecl] { return x.qvarExps }
func (x *InverseFunctions) QvarsToInverses() rt.Map[*Var, Function]     { return x.qvarsToInverses }
func (x *InverseFunctions) QvarsToImages() rt.Map[*Var, Function]       { return x.qvarsToImages }

func (x *InverseFunctions) Inverses() []Function { return x.inverses }

func (x *InverseFunctions) Images() []Function { return x.images }

func (x *InverseFunctions) DefinitionalAxioms() []*Quantification { return x.definitionalAxioms }

// InversesOf: def inversesOf(argument: Term): Seq[App]
func (x *InverseFunctions) InversesOf(argument Term) []*App {
	return x.InversesOf2([]Term{argument})
}

// InversesOf2: def inversesOf(arguments: Seq[Term]): Seq[App]
func (x *InverseFunctions) InversesOf2(arguments []Term) []*App {
	/* TODO: Memoisation might be worthwhile, e.g. because often used with `?r` */
	return rt.Map1(x.qvarsToInverses.Values(), func(inv Function) *App {
		return AppObj.Apply2(inv, rt.Concat(x.additionalArguments, arguments))
	})
}

// QvarsToInversesOf: def qvarsToInversesOf(argument: Term): Map[Var, App]
func (x *InverseFunctions) QvarsToInversesOf(argument Term) rt.Map[*Var, *App] {
	return x.QvarsToInversesOf2([]Term{argument})
}

// QvarsToInversesOf2: def qvarsToInversesOf(arguments: Seq[Term]): Map[Var, App]
func (x *InverseFunctions) QvarsToInversesOf2(arguments []Term) rt.Map[*Var, *App] {
	/* TODO: Memoisation might be worthwhile, e.g. because often used with `?r` */
	return x.qvarsToInverses.MapValues(func(inv Function) *App {
		return AppObj.Apply2(inv, rt.Concat(x.additionalArguments, arguments))
	})
}

// String: override lazy val toString
func (x *InverseFunctions) String() string {
	return x.toString.Get(func() string { return x.IndentedToString("") })
}

func (x *InverseFunctions) IndentedToString(linePrefix string) string {
	lines := []string{
		fmt.Sprintf("%s%s@%d", linePrefix, x.ProductPrefix(), systemIdentityHashCode(&x.toString)), // a field address, as the hash of x itself is structural
		fmt.Sprintf("%s  condition: %s", linePrefix, rt.Str(x.condition)),
		fmt.Sprintf("%s  invertibles: %s", linePrefix, rt.Str(x.invertibles)),
		fmt.Sprintf("%s  additionalArguments: %s", linePrefix, rt.MkString(x.additionalArguments, "Vector(", ", ", ")")), // a Vector in Scala
		fmt.Sprintf("%s  axiomInversesOfInvertibles:", linePrefix),
		fmt.Sprintf("%s    %s", linePrefix, x.axiomInversesOfInvertibles.StringRepresentationWithTriggers()),
		fmt.Sprintf("%s  axiomInvertiblesOfInverses", linePrefix),
		fmt.Sprintf("%s    %s", linePrefix, x.axiomInvertiblesOfInverses.StringRepresentationWithTriggers()),
		fmt.Sprintf("%s  qvarsToInverses: %s", linePrefix, rt.Str(x.qvarsToInverses)),
		fmt.Sprintf("%s  qvarsToImages: %s", linePrefix, rt.Str(x.qvarsToImages)),
		"       ",
	}
	return strings.Join(lines, "\n")
}

func (x *InverseFunctions) Substitute(terms rt.Map[Term, Term]) *InverseFunctions {
	replace := func(t Term) Term { return t.Replace3(terms) }
	return x.Copy(func(c *InverseFunctionsFields) {
		c.condition = x.condition.Replace3(terms)
		c.invertibles = rt.Map1(x.invertibles, replace)
		c.additionalArguments = rt.Map1(x.additionalArguments, replace)
		c.axiomInversesOfInvertibles = x.axiomInversesOfInvertibles.Replace3(terms).(*Quantification)
		c.axiomInvertiblesOfInverses = x.axiomInvertiblesOfInverses.Replace3(terms).(*Quantification)
	})
}

// ProductPrefix / ProductElements of the case class.
func (*InverseFunctions) ProductPrefix() string { return "InverseFunctions" }
func (x *InverseFunctions) ProductElements() []any {
	return []any{x.condition, x.invertibles, x.invertibleExps, x.additionalArguments, x.axiomInversesOfInvertibles,
		x.axiomInvertiblesOfInverses, x.qvarExps, x.qvarsToInverses, x.qvarsToImages}
}

// SnapshotMapDefinition is a case class.
type SnapshotMapDefinition struct {
	resource          silver.Resource
	sm                Term
	valueDefinitions  []Term
	domainDefinitions []Term
	toString          rt.Lazy[string]
}

func NewSnapshotMapDefinition(resource silver.Resource,
	sm Term,
	valueDefinitions []Term,
	domainDefinitions []Term) *SnapshotMapDefinition {

	return &SnapshotMapDefinition{resource: resource, sm: sm, valueDefinitions: valueDefinitions,
		domainDefinitions: domainDefinitions}
}

func (x *SnapshotMapDefinition) Resource() silver.Resource { return x.resource }
func (x *SnapshotMapDefinition) Sm() Term                  { return x.sm }
func (x *SnapshotMapDefinition) ValueDefinitions() []Term  { return x.valueDefinitions }
func (x *SnapshotMapDefinition) DomainDefinitions() []Term { return x.domainDefinitions }

// String: override lazy val toString
func (x *SnapshotMapDefinition) String() string {
	return x.toString.Get(func() string {
		resourceRepr := Ast.ToUnambiguousShortString(x.resource)

		return fmt.Sprintf("SnapshotMapDefinition(%s, %s, %s, %s)", resourceRepr, rt.Str(x.sm), rt.Str(x.valueDefinitions), rt.Str(x.domainDefinitions))
	})
}

// ProductPrefix / ProductElements of the case class.
func (*SnapshotMapDefinition) ProductPrefix() string { return "SnapshotMapDefinition" }
func (x *SnapshotMapDefinition) ProductElements() []any {
	return []any{x.resource, x.sm, x.valueDefinitions, x.domainDefinitions}
}

// PermMapDefinition is a case class.
type PermMapDefinition struct {
	resource         silver.Resource
	pm               Term
	valueDefinitions []Term
}

func NewPermMapDefinition(resource silver.Resource, pm Term, valueDefinitions []Term) *PermMapDefinition {
	return &PermMapDefinition{resource: resource, pm: pm, valueDefinitions: valueDefinitions}
}

func (x *PermMapDefinition) Resource() silver.Resource { return x.resource }
func (x *PermMapDefinition) Pm() Term                  { return x.pm }
func (x *PermMapDefinition) ValueDefinitions() []Term  { return x.valueDefinitions }

// ProductPrefix / ProductElements of the case class.
func (*PermMapDefinition) ProductPrefix() string { return "PermMapDefinition" }
func (x *PermMapDefinition) ProductElements() []any {
	return []any{x.resource, x.pm, x.valueDefinitions}
}

type QuantifiedChunkSupport interface {
	SymbolicExecutionRules
	Is_QuantifiedChunkSupport()

	// TODO: Update documentation
	/** Creates `n` fresh (partial) inverse functions `inv_i` that invert an `n`-ary
	 * function `fct`, where `n == qvars.length`, and returns the inverse functions as
	 * well as the definitional axioms.
	 * If the types of the quantified variables could be finite, additionally creates n fresh
	 * boolean functions `img_i` denoting the domain of the respective inverse functions.
	 *
	 * Let
	 *   - `x_1: T_1`, ..., `x_n: T_n` denote the quantified variables (argument `qvars`)
	 *     and their types
	 *   - `fct(x_1, ..., x_n)` the invertible function (argument `invertible`),
	 *     and `R` the function's return type
	 *   - `c(x_1, ..., x_n)` a boolean condition (argument `condition`) determining when
	 *     the partial inverses are defined
	 *
	 * The following definitional axioms will be returned, in addition to the fresh
	 * inverse functions `inv_1`, ..., `inv_n` and the respective image functions:
	 *
	 *   forall x_1: T_1, ..., x_n: T_n :: {fct(x_1, ..., x_n)}
	 *     c(x_1, ..., x_n) ==>
	 *          inv_1(fct(x_1, ..., x_n)) == x_1 && img_1(fct(x_1, ..., x_n))
	 *       && ...
	 *       && inv_n(fct(x_1, ..., x_n)) == x_n && img_n(fct(x_1, ..., x_n))
	 *
	 *   forall r: R :: {inv_1(r), ..., inv_n(r)}
	 *     c(inv_1(r), ..., inv_n(r)) && img_1(r) && ... && img_n(r) ==>
	 *       fct(inv_1(r), ..., inv_n(r)) == r
	 *
	 *  For all i where x_i is of type Ref or Int, we do not generate the img_i constraints in
	 *  either axiom, since those types are known to have the same cardinality as Ref.
	 *
	 * @param qvars Quantified variables that occur in the invertible function and for
	 *              which partial inverse functions are to be defined..
	 * @param condition A condition (containing the quantified variables) determining
	 *                  when the partial inverses are defined.
	 * @param invertibles A term containing the quantified variables, i.e. a term that can
	 *                   be understood as the application of an invertible function to the
	 *                   quantified variables.
	 * @param additionalInvArgs Additional arguments on which `inv` depends (typically
	 *                          quantified variables bound by some surrounding scope).
	 *                          Currently omitted from the axioms shown above.
	 * @param stateQVars Quantified variables in the current state that the inverse functions may depend on.
	 * @return The generated partial inverse functions and corresponding definitional axioms, and
	 *         the images of the given codomain variables (returned separately, since nothing else
	 *         in the returned InverseFunctions object references or contains the codomain
	 *         variables, and thus they only have meaning for the caller).
	 */
	GetFreshInverseFunctions(qvars []*Var,
		qvarExps rt.Option[[]*silver.LocalVarDecl],
		condition Term,
		invertibles []Term,
		invertibleExps rt.Option[[]silver.Exp],
		codomainQVars []*Var,
		codomainQVarExps rt.Option[[]*silver.LocalVarDecl],
		additionalInvArgs []*Var,
		additionalInvArgExps rt.Option[[]silver.AbstractLocalVar],
		stateQVars []*Var,
		userProvidedTriggers rt.Option[[]*Trigger],
		qidPrefix string,
		v Verifier) (*InverseFunctions, []Term)

	InjectivityAxiom(qvars []*Var,
		condition Term,
		perms Term,
		arguments []Term,
		triggers []*Trigger,
		qidPrefix string,
		program *silver.Program) *Quantification

	CreateSingletonQuantifiedChunk(codomainQVars []*Var,
		codomainQVarsExp rt.Option[[]*silver.LocalVarDecl],
		resource silver.Resource,
		arguments []Term,
		argumentsExp rt.Option[[]silver.Exp],
		permissions Term,
		permissionsExp rt.Option[silver.Exp],
		sm Term,
		tag rt.Option[int],
		program *silver.Program,
		v Verifier,
		analysisInfos *AnalysisInfosForChunks) QuantifiedBasicChunk

	/** Creates a quantified chunk corresponding to the assertion
	 * `forall xs :: c(xs) ==> acc(..., p(xs))`.
	 *
	 * @param qvars The quantified variables `xs`.
	 * @param condition The condition `c(xs)`.
	 * @param resource The location identifier (a field, predicate, ...).
	 * @param arguments The arguments `e_1(xs), ..., e_n(xs)` that, together with the
	 *                  provided `location`, identify the resources to which the
	 *                  new chunk provides permissions.
	 * @param permissions Permission amount per resource.
	 * @param sm The snapshot map that is to be stored in the new chunk.
	 * @param additionalInvArgs See the homonymous parameter of [[getFreshInverseFunctions()]].
	 * @param stateQVars See the homonymous parameter of [[getFreshInverseFunctions()]].
	 * @param v A verifier.
	 * @return A tuple of
	 *           1. the newly created quantified chunk
	 *           2. the inverse functions used for the newly created chunk,
	 *              see [[getFreshInverseFunctions]].
	 */
	CreateQuantifiedChunk(qvars []*Var,
		qvarExps rt.Option[[]*silver.LocalVarDecl],
		condition Term,
		conditionExp rt.Option[silver.Exp],
		resource silver.Resource,
		arguments []Term,
		argumentExps rt.Option[[]silver.Exp],
		permissions Term,
		permissionExps rt.Option[silver.Exp],
		codomainQVars []*Var,
		codomainQVarExps rt.Option[[]*silver.LocalVarDecl],
		sm Term,
		additionalInvArgs []*Var,
		additionalInvArgExps rt.Option[[]silver.AbstractLocalVar],
		stateQVars []*Var,
		userProvidedTriggers rt.Option[[]*Trigger],
		qidPrefix string,
		tag rt.Option[int],
		v Verifier,
		program *silver.Program,
		analysisInfos *AnalysisInfosForChunks) (QuantifiedBasicChunk, *InverseFunctions)

	// SplitHeap: the type parameter CH is erased to its upper bound QuantifiedBasicChunk; callers that
	// instantiate it with a subtype select the chunks of that subtype from the first result.
	SplitHeap(h Heap, id ChunkIdentifer) ([]QuantifiedBasicChunk, []Chunk)

	ExtractHints(cond rt.Option[Term], arguments []Term) []Term

	HintBasedChunkOrderHeuristic(hints []Term) func([]QuantifiedBasicChunk) []QuantifiedBasicChunk

	FindChunk(chunks []Chunk, chunk QuantifiedChunk, v Verifier, analysisInfos AnalysisInfos) rt.Option[QuantifiedChunk]

	/** Merge the snapshots of two quantified heap chunks that denote the same field locations
	 *
	 * @param fr The functionRecorder to use when new snapshot maps are generated.
	 * @param field The name of the field.
	 * @param fqvars Arguments of the current function if we are currently verifying one, i.e., functionRecorderQVars.
	 * @param t1 The first chunk's snapshot map.
	 * @param t2 The second chunk's snapshot map.
	 * @param p1 The first chunk's permission amount, should be constrained by the domain.
	 * @param p2 The second chunk's permission amount, should be constrained by the domain.
	 * @param v The verifier to use.
	 * @return A tuple (fr, sm, def) of functionRecorder, a snapshot map sm and a term def constraining sm.
	 */
	CombineFieldSnapshotMaps(fr FunctionRecorder, field string, fqvars []*Var, t1 Term, t2 Term, p1 Term, p2 Term, v Verifier) (FunctionRecorder, Term, Term)

	/** Merge the snapshots of two quantified heap chunks that denote the same predicate
	 *
	 * @param fr The functionRecorder to use when new snapshot maps are generated.
	 * @param predicate The name of the predicate.
	 * @param qVars The variables over which p1 and p2 are defined
	 * @param fqvars Arguments of the current function if we are currently verifying one, i.e., functionRecorderQVars.
	 * @param t1 The first chunk's snapshot map.
	 * @param t2 The second chunk's snapshot map.
	 * @param p1 The first chunk's permission amount, should be constrained by the domain.
	 * @param p2 The second chunk's permission amount, should be constrained by the domain.
	 * @param v The verifier to use.
	 * @return A tuple (fr, sm, def) of functionRecorder, a snapshot map sm and a term def constraining sm.
	 */
	CombinePredicateSnapshotMaps(fr FunctionRecorder, predicate string, qVars []*Var, fqvars []*Var,
		t1 Term, t2 Term, p1 Term, p2 Term, v Verifier) (FunctionRecorder, Term, Term)
}

// QuantifiedChunkSupporterT: object quantifiedChunkSupporter extends QuantifiedChunkSupport
type QuantifiedChunkSupporterT struct {
	SymbolicExecutionRulesBase
}

var QuantifiedChunkSupporter = newQuantifiedChunkSupporter()

func newQuantifiedChunkSupporter() *QuantifiedChunkSupporterT {
	x := &QuantifiedChunkSupporterT{}
	x.InitSelf(x)
	x.InitSymbolicExecutionRules()
	return x
}

func (*QuantifiedChunkSupporterT) Is_QuantifiedChunkSupport() {}

// qcsDebugExp is Option.when(debugOn)(e); e is evaluated only if debugging is on.
func (q *QuantifiedChunkSupporterT) qcsDebugExp(e func() DebugExp) rt.Option[DebugExp] {
	if q.DebugOn() {
		return rt.Some[DebugExp](e())
	}
	return rt.None[DebugExp]()
}

// qcsInternalDebugExp is Option.when(debugOn)(DebugExp.createInstance(description, isInternal_ = true)).
func (q *QuantifiedChunkSupporterT) qcsInternalDebugExp(description string) rt.Option[DebugExp] {
	return q.qcsDebugExp(func() DebugExp { return DebugExpObj.CreateInstance5(description, true) })
}

// qcsVars is vars.map(_._1) for the quantified variables of a state.
func qcsVars(vars []rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) []*Var {
	return rt.Map1(vars, func(p rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) *Var { return p.F1 })
}

// qcsReplacements widens a Map[Var, App] to the Map[Term, Term] taken by Term.replace.
func qcsReplacements(m rt.Map[*Var, *App]) rt.Map[Term, Term] {
	return rt.MapOf(rt.Map1(m.Entries(), func(e rt.Tuple2[*Var, *App]) rt.Tuple2[Term, Term] {
		return rt.T2[Term, Term](e.F1, e.F2)
	})...)
}

/* Chunk creation */

func (q *QuantifiedChunkSupporterT) CreateSingletonQuantifiedChunk(codomainQVars []*Var,
	codomainQVarsExp rt.Option[[]*silver.LocalVarDecl],
	resource silver.Resource,
	arguments []Term,
	argumentsExp rt.Option[[]silver.Exp],
	permissions Term,
	permissionsExp rt.Option[silver.Exp],
	sm Term,
	tag rt.Option[int],
	program *silver.Program,
	v Verifier,
	analysisInfos *AnalysisInfosForChunks) QuantifiedBasicChunk {

	condition := AndObj.Apply2(
		rt.Map1(rt.Zip(codomainQVars, arguments), func(p rt.Tuple2[*Var, Term]) Term {
			return p.F1.EqEqEq(p.F2)
		}))

	conditionExp := codomainQVarsExp.Map(func(vars []*silver.LocalVarDecl) silver.Exp {
		return Ast.BigAnd(rt.Map1(rt.Zip(vars, argumentsExp.Get()), func(p rt.Tuple2[*silver.LocalVarDecl, silver.Exp]) silver.Exp {
			return silver.NewEqCmp(p.F1.LocalVar(), p.F2, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
	})

	hints := q.ExtractHints(rt.None[Term](), arguments)

	return q.genericQuantifiedChunk(
		codomainQVars,
		codomainQVarsExp,
		resource,
		arguments,
		sm,
		condition,
		conditionExp,
		permissions,
		permissionsExp,
		[]*InverseFunctions{},
		rt.Some(arguments),
		argumentsExp,
		tag,
		hints,
		program,
		v,
		analysisInfos)
}

/** @inheritdoc [[QuantifiedChunkSupport.createQuantifiedChunk]] */
func (q *QuantifiedChunkSupporterT) CreateQuantifiedChunk(qvars []*Var,
	qvarExps rt.Option[[]*silver.LocalVarDecl],
	condition Term,
	conditionExp rt.Option[silver.Exp],
	resource silver.Resource,
	arguments []Term,
	argumentExps rt.Option[[]silver.Exp],
	permissions Term,
	permissionExps rt.Option[silver.Exp],
	codomainQVars []*Var,
	codomainQVarExps rt.Option[[]*silver.LocalVarDecl],
	sm Term,
	additionalInvArgs []*Var,
	additionalInvArgExps rt.Option[[]silver.AbstractLocalVar],
	stateQVars []*Var,
	userProvidedTriggers rt.Option[[]*Trigger],
	qidPrefix string,
	tag rt.Option[int],
	v Verifier,
	program *silver.Program,
	analysisInfos *AnalysisInfosForChunks) (QuantifiedBasicChunk, *InverseFunctions) {

	inverseFunctions, imagesOfCodomain := q.GetFreshInverseFunctions(
		qvars,
		qvarExps,
		AndObj.Apply(condition, Perms.IsPositive(permissions)),
		arguments,
		argumentExps,
		codomainQVars,
		codomainQVarExps,
		additionalInvArgs,
		additionalInvArgExps,
		stateQVars,
		userProvidedTriggers,
		qidPrefix,
		v)

	qvarsToInversesOfCodomain := qcsReplacements(inverseFunctions.QvarsToInversesOf2(rt.Up[Term](codomainQVars)))

	cond := AndObj.Apply(AndObj.Apply2(imagesOfCodomain), condition.Replace3(qvarsToInversesOfCodomain))
	perms := permissions.Replace3(qvarsToInversesOfCodomain)
	hints := q.ExtractHints(rt.Some(condition), arguments)
	ch := q.genericQuantifiedChunk(
		codomainQVars,
		codomainQVarExps,
		resource,
		arguments,
		sm,
		cond,
		conditionExp,
		perms,
		permissionExps,
		[]*InverseFunctions{inverseFunctions},
		rt.None[[]Term](),
		rt.None[[]silver.Exp](),
		tag,
		hints,
		program,
		v,
		analysisInfos)

	return ch, inverseFunctions
}

/* State queries */

// SplitHeap: see the interface QuantifiedChunkSupport for the erased type parameter CH.
func (q *QuantifiedChunkSupporterT) SplitHeap(h Heap, id ChunkIdentifer) ([]QuantifiedBasicChunk, []Chunk) {
	relevantChunks := []QuantifiedBasicChunk{}
	otherChunks := []Chunk{}

	for _, c := range h.Values() {
		if ch, ok := c.(QuantifiedBasicChunk); ok && rt.Equal(ch.Id(), id) {
			relevantChunks = rt.Prepend(ch, relevantChunks)
		} else if ch, ok := c.(NonQuantifiedChunk); ok && rt.Equal(ch.Id(), id) {
			panic(rt.NewRuntimeException(
				fmt.Sprintf("I did not expect non-quantified chunks on the heap for resource %s, ", rt.Str(id)) +
					fmt.Sprintf("but found %s", rt.Str(ch))))
		} else {
			otherChunks = rt.Prepend(c, otherChunks)
		}
	}

	return relevantChunks, otherChunks
}

// TODO: Remove once QuantifiedChunk generic
func (q *QuantifiedChunkSupporterT) genericQuantifiedChunk(codomainQVars []*Var,
	codomainQVarExps rt.Option[[]*silver.LocalVarDecl],
	resource silver.Resource,
	arguments []Term,
	sm Term,
	condition Term,
	conditionExp rt.Option[silver.Exp],
	permissions Term,
	permissionsExp rt.Option[silver.Exp],
	inverseFunctions []*InverseFunctions,
	optSingletonArguments rt.Option[[]Term],
	optSingletonArgumentsExp rt.Option[[]silver.Exp],
	tag rt.Option[int],
	hints []Term,
	program *silver.Program,
	v Verifier,
	analysisInfos *AnalysisInfosForChunks) QuantifiedBasicChunk {

	switch r := resource.(type) {
	case *silver.Field:
		rt.Assert(len(arguments) == 1, nil)
		rt.Assert(optSingletonArguments.Forall(func(ts []Term) bool { return len(ts) == 1 }), nil)
		rt.Assert(optSingletonArgumentsExp.Forall(func(es []silver.Exp) bool { return len(es) == 1 }), nil)

		return v.ChunkFactory().CreateQuantifiedFieldChunk(
			NewBasicChunkIdentifier(r.Name()),
			sm,
			condition,
			condition,
			conditionExp,
			permissions,
			permissionsExp,
			inverseFunctions,
			optSingletonArguments.Map(func(ts []Term) Term { return ts[0] }),
			optSingletonArgumentsExp.Map(func(es []silver.Exp) silver.Exp { return es[0] }),
			tag,
			hints,
			analysisInfos)

	case *silver.Predicate:
		return v.ChunkFactory().CreateQuantifiedPredicateChunk(
			NewBasicChunkIdentifier(r.Name()),
			codomainQVars,
			codomainQVarExps,
			sm,
			condition,
			condition,
			conditionExp,
			permissions,
			permissionsExp,
			inverseFunctions,
			optSingletonArguments,
			optSingletonArgumentsExp,
			tag,
			hints,
			analysisInfos)

	case *silver.MagicWand:
		conditionalizedPermissions := IteObj.Apply(rt.T3[Term, Term, Term](condition, permissions, NoPerm))
		conditionalizedPermissionsExp := conditionExp.Map(func(ce silver.Exp) silver.Exp {
			return silver.NewCondExp(ce, permissionsExp.Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), ce.Pos(), ce.Info(), ce.ErrT())
		})
		return v.ChunkFactory().CreateQuantifiedMagicWandChunk(
			MagicWandIdentifierObj.Apply(r, program),
			codomainQVars,
			codomainQVarExps,
			sm,
			condition, //TODO: Is that correct?
			conditionalizedPermissions,
			conditionalizedPermissionsExp,
			inverseFunctions,
			optSingletonArguments,
			optSingletonArgumentsExp,
			tag,
			hints,
			analysisInfos)

	default:
		simpleName := fmt.Sprintf("%T", r)
		simpleName = simpleName[strings.LastIndex(simpleName, ".")+1:]
		panic(rt.NewRuntimeException(fmt.Sprintf("Found yet unsupported resource %s (%s)", rt.Str(r), simpleName)))
	}
}

/** Summarises the values of heap locations by axiomatising a fresh snapshot map.
 *
 * @param s The current state.
 * @param relevantChunks Chunks relevant for the summarisation, i.e. chunks that correspond
 *                       to the given `resource`.
 * @param codomainQVars Quantified variables, typically from a quantified permission assertion,
 *                      but ranging over codomain types.
 * @param resource A particular resource (e.g. a field) to summarise the heap for.
 * @param optSmDomainDefinitionCondition A constraint, potentially mentioning the
 *                                       `codomainQVars`. If provided, a domain definition is
 *                                       returned that is conditionally defined w.r.t. this
 *                                       constraint.
 * @param v The current verifier.
 * @return A triple `(snapshotMap, valueDefinitions, optDomainDefinition)`.
 *         The domain definition is `None` iff the provided `optSmDomainDefinitionCondition` is
 *         `None`.
 */
func (q *QuantifiedChunkSupporterT) Summarise(s *State,
	relevantChunks []QuantifiedBasicChunk,
	codomainQVars []*Var, /* rs := r_1, ..., r_m. May be empty. */
	resource silver.Resource,
	optSmDomainDefinitionCondition rt.Option[Term], /* c(rs) */
	v Verifier) (Term, []*Quantification, []Term) {

	// TODO: Consider if axioms can be simplified in case codomainQVars is empty

	snapshotMaps := rt.Map1(relevantChunks, func(ch QuantifiedBasicChunk) Term { return ch.SnapshotMap() })
	// packagingWandSnapshots are always relevant; regular quantified variables only if they occur.
	relevantQvars := rt.Concat(qcsVars(s.PackagingWandSnapshots()), rt.Filter(qcsVars(s.QuantifiedVariables()), func(qvar *Var) bool {
		return rt.Exists(snapshotMaps, func(sm Term) bool { return sm.Contains(qvar) }) ||
			optSmDomainDefinitionCondition.Exists(func(c Term) bool { return c.Contains(qvar) })
	}))
	additionalFvfArgs := rt.Concat(qcsVars(s.FunctionRecorderQuantifiedVariables()), relevantQvars)
	sm := q.FreshSnapshotMap(s, resource, rt.Up[Term](additionalFvfArgs), v)
	isGlobal := len(relevantQvars) == 0

	var qvar *Var
	var smDomainDefinitionCondition rt.Option[Term]
	var permIsPositive func(ch QuantifiedBasicChunk) Term
	switch resource.(type) {
	case *silver.Field:
		qvar = codomainQVars[0]
		smDomainDefinitionCondition = optSmDomainDefinitionCondition
		permIsPositive = func(ch QuantifiedBasicChunk) Term { return Perms.IsPositive(ch.Perm()) }
	default:
		ptype := rt.None[silver.PType]()
		if q.DebugOn() {
			ptype = rt.Some[silver.PType](silver.NewPUnknown())
		}
		qvar = v.Decider().Fresh("s", Snap, ptype) /* Quantified snapshot s */

		// Create a replacement map for rewriting e(r_1, r_2, ...) to e(first(s), second(s), ...),
		// including necessary sort wrapper applications
		codomainTerms := rt.Up[Term](codomainQVars)
		snapToCodomainTermsSubstitution := rt.MapOf(rt.Zip(codomainTerms, FromSnapTree.Apply(qvar, codomainTerms))...)

		// Rewrite c(r_1, r_2, ...) to c(first(s), second(s), ...)
		transformedOptSmDomainDefinitionCondition := optSmDomainDefinitionCondition.Map(func(c Term) Term {
			return c.Replace3(snapToCodomainTermsSubstitution)
		})

		smDomainDefinitionCondition = transformedOptSmDomainDefinitionCondition
		permIsPositive = func(ch QuantifiedBasicChunk) Term {
			return Perms.IsPositive(ch.Perm()).Replace3(snapToCodomainTermsSubstitution)
		}
	}

	var domainTerm, hasDomain Term
	switch r := resource.(type) {
	case *silver.Field:
		domainTerm = DomainObj.Apply(rt.T2[string, Term](r.Name(), sm))
		hasDomain = HasDomainObj.Apply(rt.T3[string, Term, bool](r.Name(), sm, isGlobal))
	case *silver.Predicate:
		domainTerm = PredicateDomainObj.Apply(rt.T2[string, Term](r.Name(), sm))
		hasDomain = HasPredicateDomainObj.Apply(rt.T3[string, Term, bool](r.Name(), sm, isGlobal))
	case *silver.MagicWand:
		mwi := MagicWandIdentifierObj.Apply(r, s.Program()).String()
		domainTerm = PredicateDomainObj.Apply(rt.T2[string, Term](mwi, sm))
		hasDomain = HasPredicateDomainObj.Apply(rt.T3[string, Term, bool](mwi, sm, isGlobal))
	default:
		panic(rt.NewMatchError(resource))
	}

	qvarInDomainOfSummarisingSm := SetInObj.Apply(rt.T2[Term, Term](qvar, domainTerm))

	valueDefinitions := rt.Map1(relevantChunks, func(chunk QuantifiedBasicChunk) *Quantification {
		lookupSummary := ResourceLookup.Apply(resource, sm, []Term{qvar}, s.Program())
		lookupChunk := ResourceLookup.Apply(resource, chunk.SnapshotMap(), []Term{qvar}, s.Program())

		var snapshotNotUnit Term
		if _, isField := resource.(*silver.Field); isField {
			snapshotNotUnit = TrueObj
		} else if len(codomainQVars) > 0 {
			// This is justified even for vacuous predicates (e.g. with body "true") and wands because
			// qvar is the tuple of predicate arguments, and thus unrelated to the actual body
			snapshotNotUnit = qvar.BangEqEq(UnitObj)
		} else {
			snapshotNotUnit = qvar.EqEqEq(UnitObj)
		}

		effectiveCondition := AndObj.Apply(
			smDomainDefinitionCondition.GetOrElse(func() Term { return TrueObj }), /* Alternatively: qvarInDomainOfSummarisingSm */
			permIsPositive(chunk))

		body := ImpliesObj.Apply(rt.T2[Term, Term](effectiveCondition,
			AndObj.Apply(snapshotNotUnit, BuiltinEqualsObj.Apply(rt.T2[Term, Term](lookupSummary, lookupChunk)))))
		triggers := []*Trigger{}
		if !VerifierObj.Config().DisableISCTriggers().Apply() {
			triggers = []*Trigger{TriggerObj.Apply2(lookupSummary), TriggerObj.Apply2(lookupChunk)}
		}
		return Forall.Apply6(
			qvar,
			body,
			triggers,
			fmt.Sprintf("qp.psmValDef%d", v.Counter(q).Next()),
			isGlobal)
	})

	resourceAndValueDefinitions := valueDefinitions
	if s.IsUsedAsTrigger(resource) {
		resourceTriggerDefinition := Forall.Apply3(
			qvar,
			AndObj.Apply2(rt.Map1(relevantChunks, func(chunk QuantifiedBasicChunk) Term {
				return ResourceTriggerFunction.Apply(resource, chunk.SnapshotMap(), []Term{qvar}, s.Program())
			})),
			TriggerObj.Apply2(ResourceLookup.Apply(resource, sm, []Term{qvar}, s.Program())),
			fmt.Sprintf("qp.psmResTrgDef%d", v.Counter(q).Next()),
			isGlobal)
		resourceAndValueDefinitions = rt.Append(valueDefinitions, resourceTriggerDefinition)
	}

	optDomainDefinition := rt.FlatMap(smDomainDefinitionCondition.ToSeq(), func(condition Term) []Term {
		triggers := []*Trigger{}
		if !VerifierObj.Config().DisableISCTriggers().Apply() {
			triggers = []*Trigger{TriggerObj.Apply2(qvarInDomainOfSummarisingSm)}
		}
		return []Term{
			Forall.Apply6(
				qvar,
				IffObj.Apply(rt.T2[Term, Term](
					qvarInDomainOfSummarisingSm,
					condition)),
				triggers,
				fmt.Sprintf("qp.psmDomDef%d", v.Counter(q).Next()),
				isGlobal),
			hasDomain,
		}
	})

	return sm, resourceAndValueDefinitions, optDomainDefinition
}

func (q *QuantifiedChunkSupporterT) summarisePerm(s *State,
	relevantChunks []QuantifiedBasicChunk,
	codomainQVars []*Var,
	resource silver.Resource,
	smDef *SnapshotMapDefinition,
	v Verifier) (Term, []*Quantification) {

	pm := q.FreshPermMap(resource, []Term{}, v)
	codomainTerms := rt.Up[Term](codomainQVars)

	permSummary := ResourcePermissionLookup.Apply(resource, pm, codomainTerms, s.Program())

	valueDefinitions := Forall.Apply9(
		codomainQVars,
		permSummary.EqEqEq(Perms.BigPermSum(rt.Map1(relevantChunks, func(ch QuantifiedBasicChunk) Term { return ch.Perm() }), func(t Term) Term { return t })),
		TriggerObj.Apply2(permSummary),
		fmt.Sprintf("qp.resPrmSumDef%d", v.Counter(q).Next()),
		true)

	var resourceAndValueDefinitions []*Quantification
	if s.IsUsedAsTrigger(resource) {
		resourceTriggerFunction := ResourceTriggerFunction.Apply(resource, smDef.Sm(), codomainTerms, s.Program())

		// TODO: Quantify over snapshot if resource is predicate.
		//       Also check other places where a similar quantifier is constructed.
		resourceTriggerDefinition := Forall.Apply9(
			codomainQVars,
			AndObj.Apply2(rt.Prepend(resourceTriggerFunction,
				rt.Map1(relevantChunks, func(chunk QuantifiedBasicChunk) Term {
					return ResourceTriggerFunction.Apply(resource, chunk.SnapshotMap(), codomainTerms, s.Program())
				}))),
			TriggerObj.Apply2(ResourcePermissionLookup.Apply(resource, pm, codomainTerms, s.Program())),
			fmt.Sprintf("qp.resTrgDef%d", v.Counter(q).Next()),
			true)

		resourceAndValueDefinitions = []*Quantification{valueDefinitions, resourceTriggerDefinition}
	} else {
		resourceAndValueDefinitions = []*Quantification{valueDefinitions}
	}

	return pm, resourceAndValueDefinitions
}

// SummarisingPermissionMap: smDef is nil when called from PermSummarisingMaps (null in Scala).
func (q *QuantifiedChunkSupporterT) SummarisingPermissionMap(s *State,
	resource silver.Resource,
	formalQVars []*Var,
	relevantChunks []QuantifiedBasicChunk,
	smDef *SnapshotMapDefinition,
	v Verifier) (*PermMapDefinition, StatePmCache) {

	analysisInfos := v.Decider().DefaultAnalysisInfos().WithInfo2(silver.StringDependencyAnalysisSourceInfoObj.CreateUniqueDefault("summarizing heap"), silver.OriginTypeObj.Internal())
	key := rt.T2[any, []any](resource, rt.Up[any](relevantChunks))
	if cached, ok := VerifierObj.Config().MapCache(s.PmCache().Get(key)).Unpack(); ok {
		pmDef := cached.(*PermMapDefinition)
		v.Decider().Assume4(pmDef.ValueDefinitions(), q.qcsInternalDebugExp("value definitions"),
			false, analysisInfos)
		return pmDef, s.PmCache()
	}
	pm, valueDef := q.summarisePerm(s, relevantChunks, formalQVars, resource, smDef, v)
	pmDef := NewPermMapDefinition(resource, pm, rt.Up[Term](valueDef))
	v.Decider().Assume4(rt.Up[Term](valueDef), q.qcsInternalDebugExp("value definitions"),
		false, analysisInfos)
	return pmDef, s.PmCache().Updated(key, pmDef)
}

/* Snapshots */

func (q *QuantifiedChunkSupporterT) SingletonSnapshotMap(s *State,
	resource silver.Resource,
	arguments []Term,
	value Term,
	v Verifier) (Term, Term) {

	additionalSmArgs := rt.Concat(qcsVars(s.PackagingWandSnapshots()), qcsVars(s.RelevantQuantifiedVariables2(arguments)))
	sm := q.FreshSnapshotMap(s, resource, rt.Up[Term](additionalSmArgs), v)
	smValueDef := BuiltinEqualsObj.Apply(rt.T2[Term, Term](ResourceLookup.Apply(resource, sm, arguments, s.Program()), value))

	return sm, smValueDef
}

// SummarisingSnapshotMap: the defaults of optSmDomainDefinitionCondition and optQVarsInstantiations
// are None; callers pass them explicitly.
func (q *QuantifiedChunkSupporterT) SummarisingSnapshotMap(s *State,
	resource silver.Resource,
	codomainQVars []*Var,
	relevantChunks []QuantifiedBasicChunk,
	v Verifier,
	optSmDomainDefinitionCondition rt.Option[Term],
	optQVarsInstantiations rt.Option[[]Term]) (*SnapshotMapDefinition, *SnapshotMapCache) {

	analysisInfos := v.Decider().DefaultAnalysisInfos().WithInfo2(silver.StringDependencyAnalysisSourceInfoObj.CreateUniqueDefault("summarizing heap"),
		silver.OriginTypeObj.Internal())

	// TODO: Avoid pattern matching on resource
	instantiationsFor := func(instantiations []Term) []Term {
		switch resource.(type) {
		case *silver.Predicate, *silver.MagicWand:
			return []Term{ToSnapTree.Apply(instantiations)}
		case *silver.Field:
			return instantiations
		}
		panic(rt.NewMatchError(resource))
	}

	// TODO: Avoid cast to Quantification
	instantiateAll := func(definitions []Term, instantiations []Term) []Term {
		return rt.Map1(definitions, func(d Term) Term { return d.(*Quantification).Instantiate(instantiations) })
	}

	emitSnapshotMapDefinition := func(s *State,
		smDef *SnapshotMapDefinition,
		v Verifier,
		optQVarsInstantiations rt.Option[[]Term]) {

		givenInstantiations, hasInstantiations := optQVarsInstantiations.Unpack()

		if s.SmDomainNeeded() {
			if !hasInstantiations {
				comment := "Definitional axioms for snapshot map domain"
				v.Decider().Prover().Comment(func() string { return comment })
				v.Decider().Assume4(smDef.DomainDefinitions(), q.qcsInternalDebugExp(comment),
					false, analysisInfos)
			} else {
				instantiations := instantiationsFor(givenInstantiations)

				comment := "Definitional axioms for snapshot map domain (instantiated)"
				v.Decider().Prover().Comment(func() string { return comment })
				v.Decider().Assume4(instantiateAll(smDef.DomainDefinitions(), instantiations),
					q.qcsInternalDebugExp(comment), false, analysisInfos)
			}
		}

		if !hasInstantiations {
			comment := "Definitional axioms for snapshot map values"
			v.Decider().Prover().Comment(func() string { return comment })
			v.Decider().Assume4(smDef.ValueDefinitions(), q.qcsInternalDebugExp(comment),
				false, analysisInfos)
		} else {
			instantiations := instantiationsFor(givenInstantiations)

			comment := "Definitional axioms for snapshot map values (instantiated)"
			v.Decider().Prover().Comment(func() string { return comment })
			v.Decider().Assume4(instantiateAll(smDef.ValueDefinitions(), instantiations),
				q.qcsInternalDebugExp(comment), false, analysisInfos)
		}
	}

	var smDef *SnapshotMapDefinition
	var smCache *SnapshotMapCache
	cached, ok := VerifierObj.Config().MapCache(s.SmCache().Get(resource, relevantChunks, optSmDomainDefinitionCondition)).Unpack()
	if ok && !s.ExhaleExt() { // Cache hit (and not in extended-exhale mode)
		smDef = cached.F1
		smCache = s.SmCache()
	} else {
		sm, valueDefs, optDomainDefinition := q.Summarise(
			s, relevantChunks, codomainQVars, resource, optSmDomainDefinitionCondition, v)
		smDef = NewSnapshotMapDefinition(resource, sm, rt.Up[Term](valueDefs), optDomainDefinition)
		totalPermissions := Perms.BigPermSum(rt.Map1(relevantChunks, func(ch QuantifiedBasicChunk) Term { return ch.Perm() }), func(t Term) Term { return t })

		if VerifierObj.Config().DisableValueMapCaching().Apply() {
			smCache = s.SmCache()
		} else {
			/* TODO: smCache records total permissions, pmCache seems to do the same - why? */
			key := rt.T2[silver.Resource, []QuantifiedBasicChunk](resource, relevantChunks)
			value := rt.T3[*SnapshotMapDefinition, Term, rt.Option[Term]](smDef, totalPermissions, optSmDomainDefinitionCondition)
			smCache = s.SmCache().Plus2(key, value)
		}
	}

	emitSnapshotMapDefinition(s, smDef, v, optQVarsInstantiations)
	return smDef, smCache
}

// HeapSummarisingMaps: the defaults of optSmDomainDefinitionCondition and optQVarsInstantiations
// are None; callers pass them explicitly.
func (q *QuantifiedChunkSupporterT) HeapSummarisingMaps(s *State,
	resource silver.Resource,
	codomainQVars []*Var,
	relevantChunks []QuantifiedBasicChunk,
	v Verifier,
	optSmDomainDefinitionCondition rt.Option[Term],
	optQVarsInstantiations rt.Option[[]Term]) (*State, *SnapshotMapDefinition, *PermMapDefinition) {

	smDef, smCache := q.SummarisingSnapshotMap(
		s, resource, codomainQVars, relevantChunks, v, optSmDomainDefinitionCondition, optQVarsInstantiations)

	s1 := s.Copy(func(c *StateFields) { c.smCache = smCache })

	pmDef, pmCache := q.SummarisingPermissionMap(
		s1, resource, codomainQVars, relevantChunks, smDef, v)

	s2 := s1.Copy(func(c *StateFields) {
		c.pmCache = pmCache
		c.functionRecorder = s1.FunctionRecorder().RecordFvfAndDomain(smDef).RecordPermMap(pmDef)
	})
	return s2, smDef, pmDef
}

/*
 * Like heapSummarisingMaps, but does not define any snapshot maps.
 */
func (q *QuantifiedChunkSupporterT) PermSummarisingMaps(s *State,
	resource silver.Resource,
	codomainQVars []*Var,
	relevantChunks []QuantifiedBasicChunk,
	v Verifier) (*State, *PermMapDefinition) {

	s1 := s
	pmDef, pmCache := q.SummarisingPermissionMap(
		s1, resource, codomainQVars, relevantChunks, nil, v)

	s2 := s1.Copy(func(c *StateFields) { c.pmCache = pmCache })
	return s2, pmDef
}

/* Manipulating quantified chunks */

func (q *QuantifiedChunkSupporterT) Produce(s *State,
	forall *silver.Forall,
	resource silver.Resource,
	qvars []*Var,
	qvarExps rt.Option[[]*silver.LocalVarDecl],
	formalQVars []*Var,
	formalQVarExps rt.Option[[]*silver.LocalVarDecl],
	qid string,
	optTrigger rt.Option[[]*silver.Trigger],
	tTriggers []*Trigger,
	auxGlobals []Term,
	auxNonGlobals []*Quantification,
	auxGlobalsExp rt.Option[*InsertionOrderedSet[DebugExp]],
	auxNonGlobalsExp rt.Option[*InsertionOrderedSet[DebugExp]],
	tCond Term,
	eCond rt.Option[silver.Exp],
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	tSnap Term,
	tPerm Term,
	ePerm rt.Option[silver.Exp],
	pve silver.PartialVerificationError,
	negativePermissionReason func() silver.ErrorReason,
	notInjectiveReason func() silver.ErrorReason,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	var gain Term
	location, isLocation := resource.(silver.Location)
	if !VerifierObj.Config().UnsafeWildcardOptimization().Apply() ||
		(isLocation && s.PermLocations().Contains(location)) {
		gain = PermTimesObj.Apply2(tPerm, s.PermissionScalingFactor())
	} else {
		gain = WildcardSimplifyingPermTimes.Apply(tPerm, s.PermissionScalingFactor())
	}
	gainExp := ePerm.Map(func(p silver.Exp) silver.Exp {
		return silver.NewPermMul(p, s.PermissionScalingFactorExp().Get(), p.Pos(), p.Info(), p.ErrT())
	})
	additionalInvArgExps := rt.None[[]silver.AbstractLocalVar]()
	if q.DebugOn() {
		additionalInvArgExps = rt.Some(rt.Map1(s.RelevantQuantifiedVariables2(tArgs), func(p rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) silver.AbstractLocalVar {
			return p.F2.Get()
		}))
	}
	ch, inverseFunctions := q.CreateQuantifiedChunk(
		qvars,    // qvars
		qvarExps, // qvarExps
		tCond,    // condition
		eCond,    // conditionExp
		resource, // resource
		tArgs,    // arguments
		eArgs,    // argumentExps
		gain,     // permissions
		gainExp,  // permissionExps
		formalQVars,    // codomainQVars
		formalQVarExps, // codomainQVarExps
		tSnap,          // sm
		qcsVars(s.RelevantQuantifiedVariables2(tArgs)), // additionalInvArgs
		additionalInvArgExps, // additionalInvArgExps
		rt.Filter(qcsVars(s.QuantifiedVariables()), func(qvar *Var) bool {
			return rt.Exists(rt.Append(tArgs, tCond), func(t Term) bool { return t.Contains(qvar) })
		}), // stateQVars
		optTrigger.Map(func([]*silver.Trigger) []*Trigger { return tTriggers }), // userProvidedTriggers
		qid,                          // qidPrefix
		rt.Some(v.Counter(q).Next()), // tag
		v,                            // v
		s.Program(),                  // program
		analysisInfos.ForChunk())     // analysisInfos

	var effectiveTriggers []*Trigger
	var effectiveTriggersQVars []*Var
	var effectiveTriggersQVarExps rt.Option[[]*silver.LocalVarDecl]
	if optTrigger.IsDefined() {
		/* Explicit triggers were provided */

		trig := make([]*Trigger, 0, len(tTriggers))
		for i := range tTriggers {
			trig = append(trig, TriggerObj.Apply(rt.Map1(tTriggers[i].P(), func(p Term) Term {
				/* TODO: Understand and document why the provided trigger ft/pt is sometimes,
				 *       but not always, replaced.
				 */
				switch t := p.(type) {
				case *FieldTrigger:
					if field, ok := resource.(*silver.Field); ok && t.Field() == field.Name() {
						return FieldTriggerObj.Apply(rt.T3[string, Term, Term](t.Field(), tSnap, t.At()))
					}
					return t
				case *PredicateTrigger:
					switch r := resource.(type) {
					case *silver.Predicate:
						if t.Predname() == r.Name() {
							return PredicateTriggerObj.Apply(rt.T3[string, Term, []Term](t.Predname(), tSnap, t.Args()))
						}
					case *silver.MagicWand:
						if t.Predname() == MagicWandIdentifierObj.Apply(r, s.Program()).String() {
							return PredicateTriggerObj.Apply(rt.T3[string, Term, []Term](t.Predname(), tSnap, t.Args()))
						}
					}
					return t
				default:
					return p
				}
			})))
		}

		effectiveTriggers, effectiveTriggersQVars, effectiveTriggersQVarExps = trig, qvars, qvarExps
	} else {
		/* No explicit triggers were provided and we resort to those from the inverse
		 * function axiom inv-of-rcvr, i.e. from `inv(e(x)) = x`.
		 * Note that the trigger generation code might have added quantified variables
		 * to that axiom.
		 */
		effectiveTriggers = inverseFunctions.AxiomInversesOfInvertibles().Triggers()
		effectiveTriggersQVars = inverseFunctions.AxiomInversesOfInvertibles().Vars()
		effectiveTriggersQVarExps = qvarExps
	}

	if len(effectiveTriggers) == 0 {
		msg := fmt.Sprintf("No triggers available for quantifier at %s", rt.Str(forall.Pos()))
		v.Reporter().Report(silver.NewInternalWarningMessage(msg))
		v.Logger().Warn(msg)
	}

	commentGlobals := "Nested auxiliary terms: globals"
	v.Decider().Prover().Comment(func() string { return commentGlobals })
	analysisInfosGlobals := v.Decider().DefaultAnalysisInfos().
		WithInfo2(silver.NewStringDependencyAnalysisSourceInfo(commentGlobals, silver.NoPosition), silver.OriginTypeObj.Internal()).
		WithMergeInfo(silver.NewNoDependencyAnalysisMerge())
	v.Decider().Assume4(auxGlobals,
		q.qcsDebugExp(func() DebugExp { return DebugExpObj.CreateInstance3(commentGlobals, auxGlobalsExp.Get()) }),
		false, analysisInfosGlobals)

	commentNonGlobals := "Nested auxiliary terms: non-globals"
	v.Decider().Prover().Comment(func() string { return commentNonGlobals })
	v.Decider().Assume4(
		rt.Map1(auxNonGlobals, func(a *Quantification) Term {
			return a.Copy(func(c *QuantificationFields) {
				c.vars = effectiveTriggersQVars
				c.triggers = effectiveTriggers
			})
		}),
		q.qcsDebugExp(func() DebugExp { return DebugExpObj.CreateInstance3(commentNonGlobals, auxNonGlobalsExp.Get()) }),
		false, analysisInfos.OverrideDependencyType2(silver.OriginTypeObj.Internal()))

	nonNegImplication := ImpliesObj.Apply(rt.T2[Term, Term](tCond, Perms.IsNonNegative(tPerm)))
	nonNegImplicationExp := eCond.Map(func(c silver.Exp) silver.Exp {
		return silver.NewImplies(c,
			silver.NewPermGeCmp(ePerm.Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
			c.Pos(), c.Info(), c.ErrT())
	})
	nonNegTerm := Forall.Apply10(qvars,
		ImpliesObj.Apply(rt.T2[Term, Term](FunctionPreconditionTransformer.Transform(nonNegImplication, s.Program()), nonNegImplication)),
		[]*Trigger{})
	// TODO: Replace by QP-analogue of permissionSupporter.assertNotNegative
	return v.Decider().Assert(nonNegTerm, analysisInfos, func(isNonNegative bool) VerificationResult {
		if !isNonNegative {
			failure := q.CreateFailure5(pve.DueTo(negativePermissionReason()), v, s, nonNegImplication, nonNegImplicationExp)
			q.RecordFailedAssertion(s, v, nonNegTerm, nonNegImplicationExp, nonNegImplicationExp, analysisInfos)
			if s.RetryLevel() == 0 && v.ReportFurtherErrors() {
				return failure.Combine(func() VerificationResult { return Q(s, v) }, false)
			}
			return failure
		}

		/* TODO: Can we omit/simplify the injectivity check in certain situations? */
		var receiverInjectivityCheck Term
		if !VerifierObj.Config().AssumeInjectivityOnInhale().Apply() {
			receiverInjectivityCheck = q.InjectivityAxiom(
				qvars, // qvars
				// TODO: Adding ResourceTriggerFunction requires a summarising snapshot map of the current heap
				tCond,       // condition; And(tCond, ResourceTriggerFunction(resource, smDef1.sm, tArgs)),
				tPerm,       // perms
				tArgs,       // arguments
				[]*Trigger{}, // triggers
				qid,         // qidPrefix
				s.Program()) // program
		} else {
			receiverInjectivityCheck = TrueObj
		}
		injectivityComment := "Check receiver injectivity"
		v.Decider().Prover().Comment(func() string { return injectivityComment })
		completeReceiverInjectivityCheck := ImpliesObj.Apply(rt.T2[Term, Term](FunctionPreconditionTransformer.Transform(receiverInjectivityCheck, s.Program()),
			receiverInjectivityCheck))
		return v.Decider().Assert(completeReceiverInjectivityCheck, analysisInfos, func(isInjective bool) VerificationResult {
			if !isInjective {
				failure := q.CreateFailure2(pve.DueTo(notInjectiveReason()), v, s, receiverInjectivityCheck, "QP receiver is injective")
				q.RecordFailedAssertion(s, v, completeReceiverInjectivityCheck, rt.None[silver.Exp](), rt.None[silver.Exp](), analysisInfos)
				if s.RetryLevel() == 0 && v.ReportFurtherErrors() {
					return failure.Combine(func() VerificationResult { return Q(s, v) }, false)
				}
				return failure
			}

			ax := inverseFunctions.AxiomInversesOfInvertibles()
			inv := inverseFunctions.Copy(func(c *InverseFunctionsFields) {
				c.axiomInversesOfInvertibles = Forall.Apply11(ax.Vars(), ax.Body(), effectiveTriggers, fmt.Sprintf("%s-invOfFct", qid))
			})
			comment := "Definitional axioms for inverse functions"
			v.Decider().Prover().Comment(func() string { return comment })
			v.Decider().AssumeDefinition(rt.Map1(inv.DefinitionalAxioms(), func(a *Quantification) Term {
				return FunctionPreconditionTransformer.Transform(a, s.Program())
			}), q.qcsInternalDebugExp(comment), analysisInfos)
			v.Decider().AssumeDefinition(rt.Up[Term](inv.DefinitionalAxioms()),
				q.qcsInternalDebugExp(comment), analysisInfos)

			resourceDescription := Resources.ResourceDescriptions().Apply(ch.ResourceID())
			interpreter := NewQuantifiedPropertyInterpreter()
			for _, property := range resourceDescription.InstanceProperties(s.MayAssumeUpperBounds()) {
				pcs := interpreter.BuildPathConditionForChunk(
					ch,                        // chunk
					property,                  // property
					effectiveTriggersQVars,    // qvars
					effectiveTriggersQVarExps, // qvarsExp
					tArgs,                     // args
					eArgs,                     // argsExp
					gain,                      // perms
					gainExp,                   // permsExp
					tCond,                     // condition
					eCond,                     // conditionExp
					effectiveTriggers,         // triggers
					qid)                       // qidPrefix
				pcsForChunk, pcsForChunkExp := pcs.F1, pcs.F2
				v.Decider().Assume(pcsForChunk, pcsForChunkExp, pcsForChunkExp, analysisInfos.OverrideDependencyType2(silver.OriginTypeObj.Internal()))
			}
			merged := v.StateConsolidator(s).Merge(s.FunctionRecorder(), s, s.H(), HeapObj.Apply2([]Chunk{ch}), v, v.Decider().DefaultAnalysisInfos())
			fr1, h1 := merged.F1, merged.F2

			smCache1, fr2 := s.SmCache(), fr1
			if s.IsUsedAsTrigger(resource) {
				// TODO: Why not formalQVars? Used as codomainVars, see above.
				var codomainVars []*Var
				switch r := resource.(type) {
				case *silver.Field:
					codomainVars = []*Var{Predef.Qr()}
				case *silver.Predicate:
					codomainVars = s.PredicateFormalVarMap().Apply(r.Name())
				case *silver.MagicWand:
					bodyVars := r.SubexpressionsToEvaluate(s.Program())
					codomainVars = make([]*Var, 0, len(bodyVars))
					for i, bodyVar := range bodyVars {
						codomainVars = append(codomainVars, VarObj.Apply(rt.T3[Identifier, Sort, bool](
							IdentifierObj.Apply(fmt.Sprintf("x%d", i)), v.SymbolConverter().ToSort(bodyVar.Typ()), false)))
					}
				default:
					panic(rt.NewMatchError(resource))
				}
				codomainTerms := rt.Up[Term](codomainVars)

				relevantChunks, _ := q.SplitHeap(h1, ch.Id())
				var smDef1 *SnapshotMapDefinition
				smDef1, smCache1 = q.SummarisingSnapshotMap(
					s, resource, codomainVars, relevantChunks, v, rt.None[Term](), rt.None[[]Term]())
				trigger := ResourceTriggerFunction.Apply(resource, smDef1.Sm(), codomainTerms, s.Program())
				qvarsToInv := qcsReplacements(inv.QvarsToInversesOf2(codomainTerms))
				condOfInv := tCond.Replace3(qvarsToInv)
				v.Decider().Assume2(
					Forall.Apply7(codomainVars, ImpliesObj.Apply(rt.T2[Term, Term](condOfInv, trigger)), TriggerObj.Apply(rt.Up[Term](inv.InversesOf2(codomainTerms)))),
					q.qcsInternalDebugExp("Inverse Trigger"), analysisInfos.OverrideDependencyType2(silver.OriginTypeObj.Trigger()))
				fr2 = fr1.RecordFvfAndDomain(smDef1)
			}
			s1 := s.Copy(func(c *StateFields) {
				c.h = h1
				c.functionRecorder = fr2.RecordFieldInv(inv)
				c.smCache = smCache1
			})
			return Q(s1, v)
		})
	})
}

func (q *QuantifiedChunkSupporterT) ProduceSingleLocation(s *State,
	resource silver.Resource,
	formalQVars []*Var,
	formalQVarsExp rt.Option[[]*silver.LocalVarDecl],
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	tSnap Term,
	tPerm Term,
	ePerm rt.Option[silver.Exp],
	resourceTriggerFactory func(Term) Term, /* Trigger with some snapshot */
	mergeAndTrigger bool,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	sm, smValueDef := q.SingletonSnapshotMap(s, resource, tArgs, tSnap, v)
	smDef2 := NewSnapshotMapDefinition(resource, sm, []Term{smValueDef}, []Term{})
	comment := "Definitional axioms for singleton-SM's value"
	v.Decider().Prover().Comment(func() string { return comment })
	v.Decider().AssumeDefinition2(smValueDef, q.qcsInternalDebugExp(comment), analysisInfos)
	ch := q.CreateSingletonQuantifiedChunk(formalQVars, formalQVarsExp, resource, tArgs, eArgs, tPerm, ePerm, sm,
		rt.Some(s.QpTag().GetOrElse(func() int { return v.Counter(q).Next() })), s.Program(), v, analysisInfos.ForChunk())

	var s1 *State
	if mergeAndTrigger {
		merged := v.StateConsolidator(s).Merge(s.FunctionRecorder(), s, s.H(), HeapObj.Apply2([]Chunk{ch}), v, v.Decider().DefaultAnalysisInfos())
		fr1, h1 := merged.F1, merged.F2

		interpreter := NewNonQuantifiedPropertyInterpreter(h1.Values(), v)
		resourceDescription := Resources.ResourceDescriptions().Apply(ch.ResourceID())
		pcs := interpreter.BuildPathConditionsForChunk(ch, resourceDescription.InstanceProperties(s.MayAssumeUpperBounds()))
		for _, p := range pcs {
			v.Decider().Assume2(p.F1, q.qcsDebugExp(func() DebugExp { return DebugExpObj.CreateInstance8(p.F2, p.F2) }), analysisInfos)
		}

		smCache1 := s.SmCache()
		if s.IsUsedAsTrigger(resource) {
			allRelevantChunks, _ := q.SplitHeap(h1, ch.Id())
			// splitHeap[QuantifiedFieldChunk]: its class tag admits field chunks only, whatever the resource is.
			relevantChunks := rt.Filter(allRelevantChunks, func(c QuantifiedBasicChunk) bool {
				_, isFieldChunk := c.(*QuantifiedFieldChunk)
				return isFieldChunk
			})
			var smDef1 *SnapshotMapDefinition
			smDef1, smCache1 = q.SummarisingSnapshotMap(
				s, resource, formalQVars, relevantChunks, v, rt.None[Term](), rt.None[[]Term]())
			v.Decider().Assume2(resourceTriggerFactory(smDef1.Sm()), q.qcsInternalDebugExp("Resource Trigger"),
				analysisInfos.OverrideDependencyType2(silver.OriginTypeObj.Trigger()))
		}

		s1 = s.Copy(func(c *StateFields) {
			c.h = h1
			c.functionRecorder = fr1.RecordFvfAndDomain(smDef2)
			c.smCache = smCache1
		})
	} else {
		s1 = s.Copy(func(c *StateFields) {
			c.h = s.H().Plus(ch)
			c.functionRecorder = s.FunctionRecorder().RecordFvfAndDomain(smDef2)
		})
	}
	return Q(s1, v)
}

// Consume is quantifiedChunkSupporter.consume.
func (q *QuantifiedChunkSupporterT) Consume(s *State,
	h Heap,
	resource silver.Resource,
	qvars []*Var,
	qvarExps rt.Option[[]*silver.LocalVarDecl],
	formalQVars []*Var,
	formalQVarsExp rt.Option[[]*silver.LocalVarDecl],
	qid string,
	optTrigger rt.Option[[]*silver.Trigger],
	tTriggers []*Trigger,
	auxGlobals []Term,
	auxNonGlobals []*Quantification,
	auxGlobalsExp rt.Option[*InsertionOrderedSet[DebugExp]],
	auxNonGlobalsExp rt.Option[*InsertionOrderedSet[DebugExp]],
	tCond Term,
	eCond rt.Option[silver.Exp],
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	tPerm Term,
	ePerm rt.Option[silver.Exp],
	returnSnap bool,
	pve silver.PartialVerificationError,
	negativePermissionReason func() silver.ErrorReason,
	notInjectiveReason func() silver.ErrorReason,
	insufficientPermissionReason func() silver.ErrorReason,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult {

	debugOn := q.DebugOn()

	// tArgs ++ Seq(tCond)
	tArgsAndCond := rt.Append(tArgs, tCond)
	// s.quantifiedVariables.map(_._1).filter(qvar => (tArgs ++ Seq(tCond)).exists(_.contains(qvar)))
	occurringQuantifiedVars := func() []*Var {
		return rt.Filter(quantifiedChunkVarsOf(s.QuantifiedVariables()), func(qvar *Var) bool {
			return rt.Exists(tArgsAndCond, func(t Term) bool { return t.Contains(qvar) })
		})
	}
	optTTriggers := rt.None[[]*Trigger]()
	if optTrigger.IsDefined() {
		optTTriggers = rt.Some(tTriggers)
	}

	additionalInvArgExps := rt.None[[]silver.AbstractLocalVar]()
	if debugOn {
		additionalInvArgExps = rt.Some(quantifiedChunkVarExpsOf(s.RelevantQuantifiedVariables2(tArgs)))
	}
	inverseFunctions, imagesOfFormalQVars := q.GetFreshInverseFunctions(
		qvars,
		qvarExps,
		AndObj.Apply(tCond, Perms.IsPositive(tPerm)),
		tArgs,
		eArgs,
		formalQVars,
		formalQVarsExp,
		quantifiedChunkVarsOf(s.RelevantQuantifiedVariables2(tArgsAndCond)),
		additionalInvArgExps,
		occurringQuantifiedVars(),
		optTTriggers,
		qid,
		v)

	var effectiveTriggers []*Trigger
	var effectiveTriggersQVars []*Var
	if optTrigger.IsDefined() {
		/* Explicit triggers were provided */
		effectiveTriggers, effectiveTriggersQVars = tTriggers, qvars
	} else {
		/* No explicit triggers were provided and we resort to those from the inverse
		 * function axiom inv-of-rcvr, i.e. from `inv(e(x)) = x`.
		 * Note that the trigger generation code might have added quantified variables
		 * to that axiom.
		 */
		effectiveTriggers = inverseFunctions.AxiomInversesOfInvertibles().Triggers()
		effectiveTriggersQVars = inverseFunctions.AxiomInversesOfInvertibles().Vars()
	}

	comment := "Nested auxiliary terms: globals"
	v.Decider().Prover().Comment(func() string { return comment })
	auxGlobalsDebugExp := rt.None[DebugExp]()
	if debugOn {
		auxGlobalsDebugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance3(comment, auxGlobalsExp.Get()))
	}
	v.Decider().Assume4(auxGlobals, auxGlobalsDebugExp, false,
		v.Decider().DefaultAnalysisInfos().
			WithInfo2(silver.StringDependencyAnalysisSourceInfoObj.CreateUniqueDefault(comment), silver.OriginTypeObj.Internal()))

	comment2 := "Nested auxiliary terms: non-globals"
	v.Decider().Prover().Comment(func() string { return comment2 })
	auxNonGlobalsDebugExp := rt.None[DebugExp]()
	if debugOn {
		auxNonGlobalsDebugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance3(comment2, auxNonGlobalsExp.Get()))
	}
	if optTrigger.IsEmpty() {
		/* No explicit triggers provided */
		v.Decider().Assume4(
			rt.Map1(auxNonGlobals, func(a *Quantification) Term {
				return a.Copy(func(c *QuantificationFields) {
					c.vars = effectiveTriggersQVars
					c.triggers = effectiveTriggers
				})
			}),
			auxNonGlobalsDebugExp,
			false, analysisInfos.OverrideDependencyType2(silver.OriginTypeObj.Internal()))
	} else {
		/* Explicit triggers were provided. */
		v.Decider().Assume4(rt.Up[Term](auxNonGlobals), auxNonGlobalsDebugExp,
			false, analysisInfos.OverrideDependencyType2(silver.OriginTypeObj.Internal()))
	}

	nonNegImplication := ImpliesObj.Apply(rt.T2[Term, Term](tCond, Perms.IsNonNegative(tPerm)))
	nonNegImplicationExp := ePerm.Map(func(p silver.Exp) silver.Exp {
		return silver.NewImplies(eCond.Get(),
			silver.NewPermGeCmp(p, silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
			p.Pos(), p.Info(), p.ErrT())
	})
	nonNegTerm := Forall.Apply10(qvars, ImpliesObj.Apply(rt.T2[Term, Term](FunctionPreconditionTransformer.Transform(nonNegImplication, s.Program()), nonNegImplication)), []*Trigger{})
	nonNegExp := qvarExps.Map(func(qv []*silver.LocalVarDecl) silver.Exp {
		return silver.NewForall(qv, []*silver.Trigger{}, nonNegImplicationExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	})
	// TODO: Replace by QP-analogue of permissionSupporter.assertNotNegative
	return v.Decider().Assert(nonNegTerm, analysisInfos, func(nonNegHolds bool) VerificationResult {
		if !nonNegHolds {
			failure := q.CreateFailure5(pve.DueTo(negativePermissionReason()), v, s, nonNegTerm, nonNegExp)
			q.RecordFailedAssertion(s, v, nonNegTerm, nonNegExp, nonNegExp, analysisInfos)
			if s.RetryLevel() == 0 && v.ReportFurtherErrors() {
				snap := q.freshOptimalSnapshot(resource, s, v)
				return failure.Combine(func() VerificationResult {
					optSnap := rt.None[Term]()
					if returnSnap {
						optSnap = rt.Some[Term](snap)
					}
					return Q(s, s.H(), optSnap, v)
				}, false)
			}
			return failure
		}

		hints := q.ExtractHints(rt.Some(tCond), tArgs)
		chunkOrderHeuristics :=
			q.QpAppChunkOrderHeuristics(inverseFunctions.Invertibles(), qvars, hints, v, analysisInfos)
		var loss Term
		location, isLocation := resource.(silver.Location)
		if !VerifierObj.Config().UnsafeWildcardOptimization().Apply() ||
			(isLocation && s.PermLocations().Contains(location)) {
			loss = PermTimesObj.Apply2(tPerm, s.PermissionScalingFactor())
		} else {
			loss = WildcardSimplifyingPermTimes.Apply(tPerm, s.PermissionScalingFactor())
		}
		lossExp := ePerm.Map(func(p silver.Exp) silver.Exp {
			return silver.NewPermMul(p, s.PermissionScalingFactorExp().Get(), p.Pos(), p.Info(), p.ErrT())
		})
		relevantChunks, _ := q.SplitHeap(h, ChunkIdentifier.Apply(resource, s.Program()))

		var newCond Term
		var smCache1 *SnapshotMapCache
		smDef1 := rt.None[*SnapshotMapDefinition]()
		if s.IsUsedAsTrigger(resource) {
			smDef, smCache := q.SummarisingSnapshotMap(
				s, resource, formalQVars, relevantChunks, v, rt.None[Term](), rt.None[[]Term]())
			newCond = AndObj.Apply(tCond, ResourceTriggerFunction.Apply(resource, smDef.Sm(), tArgs, s.Program()))
			smCache1 = smCache
			smDef1 = rt.Some(smDef)
		} else {
			newCond = tCond
			smCache1 = s.SmCache()
		}

		/* TODO: Can we omit/simplify the injectivity check in certain situations? */
		receiverInjectivityCheck := q.InjectivityAxiom(
			qvars,       // qvars
			newCond,     // condition
			tPerm,       // perms
			tArgs,       // arguments
			[]*Trigger{}, // triggers
			qid,         // qidPrefix
			s.Program()) // program
		v.Decider().Prover().Comment(func() string { return "Check receiver injectivity" })
		completeReceiverInjectivityCheck := ImpliesObj.Apply(rt.T2[Term, Term](FunctionPreconditionTransformer.Transform(receiverInjectivityCheck, s.Program()), receiverInjectivityCheck))
		return v.Decider().Assert(completeReceiverInjectivityCheck, analysisInfos, func(injective bool) VerificationResult {
			if !injective {
				failure := q.CreateFailure2(pve.DueTo(notInjectiveReason()), v, s, receiverInjectivityCheck, "QP receiver injective")
				q.RecordFailedAssertion(s, v, receiverInjectivityCheck, rt.None[silver.Exp](), rt.None[silver.Exp](), analysisInfos)
				if s.RetryLevel() == 0 && v.ReportFurtherErrors() {
					snap := q.freshOptimalSnapshot(resource, s, v)
					return failure.Combine(func() VerificationResult {
						optSnap := rt.None[Term]()
						if returnSnap {
							optSnap = rt.Some[Term](snap)
						}
						return Q(s, s.H(), optSnap, v)
					}, false)
				}
				return failure
			}

			formalQVarTerms := rt.Up[Term](formalQVars)
			qvarsToInvOfLoc := quantifiedChunkTermMap(inverseFunctions.QvarsToInversesOf2(formalQVarTerms))
			condOfInvOfLoc := tCond.Replace3(qvarsToInvOfLoc)
			lossOfInvOfLoc := loss.Replace3(qvarsToInvOfLoc)
			argsOfInvOfLoc := rt.Map1(tArgs, func(a Term) Term { return a.Replace3(qvarsToInvOfLoc) })
			// ME: We include the following condition to make sure the arguments are contained in the condition (and
			// can trigger other quantifiers) even if neither tCond not loss term mention the arguments.
			argumentsMatch := AndObj.Apply2(rt.Map1(rt.Zip(formalQVars, argsOfInvOfLoc), func(va rt.Tuple2[*Var, Term]) Term {
				return va.F1.EqEqEq(va.F2)
			}))
			argumentsMatchExp := formalQVarsExp.Map(func(qv []*silver.LocalVarDecl) silver.Exp {
				return Ast.BigAnd(rt.Map1(rt.Zip(qv, eArgs.Get()), func(va rt.Tuple2[*silver.LocalVarDecl, silver.Exp]) silver.Exp {
					return silver.NewEqCmp(va.F1.LocalVar(), va.F2, va.F1.Pos(), va.F1.Info(), va.F1.ErrT())
				}))
			})

			v.Decider().Prover().Comment(func() string { return "Definitional axioms for inverse functions" })

			inverseAxiomsDebugExp := rt.None[DebugExp]()
			if debugOn {
				inverseAxiomsDebugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance5("Inverse Function Axioms", true))
			}
			v.Decider().Assume4(rt.Map1(inverseFunctions.DefinitionalAxioms(), func(a *Quantification) Term {
				return FunctionPreconditionTransformer.Transform(a, s.Program())
			}), inverseAxiomsDebugExp, false, analysisInfos)
			inverseAxiomDebugExp := rt.None[DebugExp]()
			if debugOn {
				inverseAxiomDebugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance5("Inverse function axiom", true))
			}
			v.Decider().Assume4(rt.Up[Term](inverseFunctions.DefinitionalAxioms()), inverseAxiomDebugExp, false, analysisInfos)

			if s.IsUsedAsTrigger(resource) {
				inverseFunctionDebugExp := rt.None[DebugExp]()
				if debugOn {
					inverseFunctionDebugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance5("Inverse Function", true))
				}
				v.Decider().Assume4(
					[]Term{Forall.Apply7(
						formalQVars,
						ImpliesObj.Apply(rt.T2[Term, Term](condOfInvOfLoc, ResourceTriggerFunction.Apply(resource, smDef1.Get().Sm(), formalQVarTerms, s.Program()))),
						TriggerObj.Apply(rt.Up[Term](inverseFunctions.InversesOf2(formalQVarTerms))))},
					inverseFunctionDebugExp, false, analysisInfos)
			}

			consumeQP := func(s1 *State, h0 Heap, v1 Verifier,
				QS func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult {
				/* TODO: Try to unify the upcoming if/else-block, their code is rather similar */
				if s1.ExhaleExt() {
					return MagicWandSupporter_Transfer[QuantifiedBasicChunk](MagicWandSupporter,
						s1.Copy(func(c *StateFields) { c.smCache = smCache1 }),
						lossOfInvOfLoc,
						lossExp,
						q.CreateFailure3(pve.DueTo(insufficientPermissionReason()) /*InsufficientPermission(acc.loc)*/, v1, s1, "consuming QP"),
						formalQVars,
						v1,
						analysisInfos,
						func(s2 *State, heap Heap, rPerm Term, rPermExp rt.Option[silver.Exp], v2 Verifier) rt.Tuple4[ConsumptionResult, *State, Heap, rt.Option[QuantifiedBasicChunk]] {
							relevantChunks, otherChunks := q.SplitHeap(heap, ChunkIdentifier.Apply(resource, s2.Program()))
							result, s3, remainingChunks, untouchedChunks := q.RemovePermissions(
								s2,
								relevantChunks,
								formalQVars,
								formalQVarsExp,
								AndObj.Apply(condOfInvOfLoc, AndObj.Apply2(imagesOfFormalQVars), argumentsMatch),
								eCond.Map(func(c silver.Exp) silver.Exp {
									return silver.NewAnd(c, argumentsMatchExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
								}),
								rt.None[[]Term](),
								resource,
								rPerm,
								rPermExp,
								chunkOrderHeuristics,
								v2,
								analysisInfos)
							optSmDomainDefinitionCondition2 := rt.None[Term]()
							if s3.SmDomainNeeded() {
								optSmDomainDefinitionCondition2 = rt.Some(AndObj.Apply(condOfInvOfLoc, Perms.IsPositive(lossOfInvOfLoc), AndObj.Apply2(imagesOfFormalQVars)))
							}
							smDef2, smCache2 := q.SummarisingSnapshotMap(
								s3, resource, formalQVars, rt.Diff(relevantChunks, untouchedChunks), v2, optSmDomainDefinitionCondition2, rt.None[[]Term]())
							permsTaken, permsTakenExp := quantifiedChunkPermsTaken(result, rPerm, rPermExp)
							newTag := rt.Some(q.MostCommonTag(rt.Up[QuantifiedChunk](rt.Diff(relevantChunks, untouchedChunks))).
								GetOrElse(func() int { return v.Counter(q).Next() }))
							additionalInvArgExps := rt.None[[]silver.AbstractLocalVar]()
							if debugOn {
								additionalInvArgExps = rt.Some(quantifiedChunkVarExpsOf(s3.RelevantQuantifiedVariables2(tArgs)))
							}
							consumedChunk, inverseFunctions := q.CreateQuantifiedChunk(
								qvars,
								qvarExps,
								condOfInvOfLoc,
								eCond,
								resource,
								tArgs,
								eArgs,
								permsTaken,
								permsTakenExp,
								formalQVars,
								formalQVarsExp,
								smDef2.Sm(),
								quantifiedChunkVarsOf(s3.RelevantQuantifiedVariables2(tArgs)),
								additionalInvArgExps,
								occurringQuantifiedVars(),
								optTTriggers,
								qid,
								newTag,
								v2,
								s3.Program(),
								analysisInfos.ForExhaledChunk())
							debugExp := rt.None[DebugExp]()
							if debugOn {
								debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance5("Inverse functions for quantified permission", true))
							}
							v.Decider().Assume2(FunctionPreconditionTransformer.Transform(inverseFunctions.AxiomInvertiblesOfInverses(), s3.Program()), debugExp, analysisInfos)
							v.Decider().Assume2(inverseFunctions.AxiomInvertiblesOfInverses(), debugExp, analysisInfos)
							substitutedAxiomInversesOfInvertibles := Term_Replace2(inverseFunctions.AxiomInversesOfInvertibles(), formalQVarTerms, tArgs)
							v.Decider().Assume2(FunctionPreconditionTransformer.Transform(substitutedAxiomInversesOfInvertibles, s3.Program()), debugExp, analysisInfos)
							v.Decider().Assume2(substitutedAxiomInversesOfInvertibles, debugExp, analysisInfos)
							h2 := HeapObj.Apply2(rt.Concat(rt.Up[Chunk](remainingChunks), rt.Up[Chunk](untouchedChunks), otherChunks))
							s4 := s3.Copy(func(c *StateFields) {
								c.smCache = smCache2
								c.constrainableARPs = s.ConstrainableARPs()
							})
							return rt.T4(result, s4, h2, rt.Some(consumedChunk))
						},
						func(s4 *State, chs []QuantifiedBasicChunk, v3 Verifier) VerificationResult {
							ch, hasLast := rt.LastOption(chs).Unpack()
							switch {
							case hasLast && returnSnap:
								return QS(s4, s4.H(), rt.Some(ch.SnapshotMap().Convert(Snap)), v3)
							case !hasLast && returnSnap:
								return QS(s4, s4.H(), rt.Some[Term](UtilsPkg.FreshSnap(Snap, v3)), v3)
							default:
								return QS(s4, s4.H(), rt.None[Term](), v3)
							}
						})
				}

				v.Decider().ClearModel()
				/* h0 is the partially consumed heap threaded through the enclosing consume; it is
				 * also refreshed by consolidation when retrying in the greedy modes, so the chunks
				 * must be recomputed here rather than captured outside the retryable action. */
				currRelevantChunks, currOtherChunks := q.SplitHeap(h0, ChunkIdentifier.Apply(resource, s1.Program()))
				result, s2, remainingChunks, untouchedChunks := q.RemovePermissions(
					s1.Copy(func(c *StateFields) { c.smCache = smCache1 }),
					currRelevantChunks,
					formalQVars,
					formalQVarsExp,
					AndObj.Apply(condOfInvOfLoc, AndObj.Apply2(imagesOfFormalQVars), argumentsMatch),
					eCond.Map(func(c silver.Exp) silver.Exp {
						return silver.NewAnd(c, argumentsMatchExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
					}),
					rt.None[[]Term](),
					resource,
					lossOfInvOfLoc,
					lossExp,
					chunkOrderHeuristics,
					v1,
					analysisInfos)
				switch result.(type) {
				case *Complete:
					h3 := HeapObj.Apply2(rt.Concat(rt.Up[Chunk](remainingChunks), rt.Up[Chunk](untouchedChunks), currOtherChunks))
					// extract tags from all involved chunks and pick majority
					newTag := rt.Some(q.MostCommonTag(rt.Up[QuantifiedChunk](rt.Diff(currRelevantChunks, untouchedChunks))).
						GetOrElse(func() int { return v.Counter(q).Next() }))
					if returnSnap {
						optSmDomainDefinitionCondition2 := rt.None[Term]()
						if s2.SmDomainNeeded() {
							optSmDomainDefinitionCondition2 = rt.Some(AndObj.Apply(condOfInvOfLoc, Perms.IsPositive(lossOfInvOfLoc), AndObj.Apply(AndObj.Apply2(imagesOfFormalQVars))))
						}
						smDef2, smCache2 := q.SummarisingSnapshotMap(
							s2, resource, formalQVars, rt.Diff(currRelevantChunks, untouchedChunks), v1, optSmDomainDefinitionCondition2, rt.None[[]Term]())
						fr3 := s2.FunctionRecorder().RecordFvfAndDomain(smDef2).
							RecordFieldInv(inverseFunctions)
						if smDef, ok := smDef1.Unpack(); ok {
							fr3 = fr3.RecordFvfAndDomain(smDef)
						}
						s3 := s2.Copy(func(c *StateFields) {
							c.functionRecorder = fr3
							c.partiallyConsumedHeap = rt.Some(h3)
							c.constrainableARPs = s1.ConstrainableARPs()
							c.smCache = smCache2
							c.qpTag = newTag
						})
						return QS(s3, h3, rt.Some(smDef2.Sm().Convert(Snap)), v1)
					}
					return QS(s2, h3, rt.None[Term](), v)
				case *Incomplete:
					failure := q.CreateFailure3(pve.DueTo(insufficientPermissionReason()), v, s2, "QP consume")
					q.RecordFailedFalseAssertion(s2, v, analysisInfos)
					return InfeasiblePath.ContinueAfterFailure(failure, s2, v, func() VerificationResult {
						optSnap := rt.None[Term]()
						if returnSnap {
							optSnap = rt.Some[Term](UnitObj)
						}
						return Q(s2, s2.H(), optSnap, v)
					})
				default:
					panic(rt.NewMatchError(result))
				}
			}
			/* In the greedy QP modes, the consume is wrapped in tryOrFail (whose semantics --
			 * consolidating the state, setting the retrying flag and temporarily switching the
			 * exhale mode -- are implemented in the ExecutionFlowController; this merely adds a
			 * retry point, analogous to e.g. chunkSupporter.consume): the greedy algorithm relies
			 * on failing, merging quantified chunks during the state consolidation, and retrying,
			 * and (for ExhaleMode.MoreCompleteOnDemand) on subsequently falling back to the
			 * complete algorithm. In the standard mode, the extra retry level is not needed and
			 * would compose with the outer retries of the surrounding consume, multiplying the
			 * number of attempts; it is therefore skipped, so that the retry structure is the
			 * same as without this dispatch.
			 * As in Consumer.wrappedConsumeTlc, the consume-heap is temporarily stored in the
			 * state's main heap so that tryOrFail's state consolidation affects it; the main heap
			 * is restored before running the action. */
			if rt.Equal(VerifierObj.Config().ExhaleModeQP(), MoreComplete) {
				return consumeQP(s, h, v, Q)
			}
			return ExecutionFlowController.TryOrFail2(s.Copy(func(c *StateFields) { c.h = h }), v,
				func(s0 *State, v0 Verifier, QS func(*State, any, any, Verifier) VerificationResult) VerificationResult {
					return consumeQP(s0.Copy(func(c *StateFields) { c.h = s.H() }), s0.H(), v0,
						func(s2 *State, h2 Heap, optSnap rt.Option[Term], v2 Verifier) VerificationResult {
							return QS(s2, h2, optSnap, v2)
						})
				},
				func(s2 *State, r1 any, r2 any, v2 Verifier) VerificationResult {
					return Q(s2, rt.As[Heap](r1), rt.As[rt.Option[Term]](r2), v2)
				})
		})
	})
}

// quantifiedChunkVarsOf is Scala's `vars.map(_._1)` for the quantified variables of a state.
func quantifiedChunkVarsOf(vars []rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) []*Var {
	return rt.Map1(vars, func(x rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) *Var { return x.F1 })
}

// quantifiedChunkVarExpsOf is Scala's `vars.map(_._2.get)` for the quantified variables of a state.
func quantifiedChunkVarExpsOf(vars []rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) []silver.AbstractLocalVar {
	return rt.Map1(vars, func(x rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) silver.AbstractLocalVar { return x.F2.Get() })
}

// quantifiedChunkTermMap spells out the covariant use of a Map[Var, App] as the Map[Term, Term] expected by Term.replace.
func quantifiedChunkTermMap[T Term](m rt.Map[*Var, T]) rt.Map[Term, Term] {
	return rt.MapOf(rt.Map1(m.Entries(), func(e rt.Tuple2[*Var, T]) rt.Tuple2[Term, Term] {
		return rt.T2[Term, Term](e.F1, e.F2)
	})...)
}

// quantifiedChunkPermsTaken is the match `result match { case Complete() => ...; case Incomplete(remaining, remainingExp) => ... }`
// that computes the permissions (and their expression) taken by a transfer in consume and consumeSingleLocation.
func quantifiedChunkPermsTaken(result ConsumptionResult, rPerm Term, rPermExp rt.Option[silver.Exp]) (Term, rt.Option[silver.Exp]) {
	switch r := result.(type) {
	case *Complete:
		return rPerm, rPermExp
	case *Incomplete:
		return PermMinusObj.Apply(rt.T2[Term, Term](rPerm, r.PermsNeeded())), rPermExp.Map(func(rp silver.Exp) silver.Exp {
			return silver.NewPermSub(rp, r.PermsNeededExp().Get(), rp.Pos(), rp.Info(), rp.ErrT())
		})
	}
	panic(rt.NewMatchError(result))
}

// freshOptimalSnapshot is
// `v.decider.fresh(v.snapshotSupporter.optimalSnapshotSort(resource, s, v), Option.when(debugOn)(PUnknown()))`.
func (q *QuantifiedChunkSupporterT) freshOptimalSnapshot(resource silver.Resource, s *State, v Verifier) *Var {
	ptype := rt.None[silver.PType]()
	if q.DebugOn() {
		ptype = rt.Some[silver.PType](silver.NewPUnknown())
	}
	return v.Decider().Fresh3(v.SnapshotSupporter().OptimalSnapshotSort2(resource, s, v), ptype)
}

// ConsumeSingleLocation is quantifiedChunkSupporter.consumeSingleLocation.
func (q *QuantifiedChunkSupporterT) ConsumeSingleLocation(s *State,
	h Heap,
	codomainQVars []*Var, /* rs := r_1, ..., r_m */
	codomainQVarsExp rt.Option[[]*silver.LocalVarDecl],
	arguments []Term, // es := e_1, ..., e_n
	argumentsExp rt.Option[[]silver.Exp],
	resourceAccess silver.ResourceAccess,
	permissions Term, /* p */
	permissionsExp rt.Option[silver.Exp],
	returnSnap bool,
	optChunkOrderHeuristic rt.Option[func([]QuantifiedBasicChunk) []QuantifiedBasicChunk],
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult {

	resource := resourceAccess.Res(s.Program())
	chunkIdentifier := ChunkIdentifier.Apply(resource, s.Program())

	chunkOrderHeuristics, hasHeuristics := optChunkOrderHeuristic.Unpack()
	if !hasHeuristics {
		chunkOrderHeuristics = q.SingleReceiverChunkOrderHeuristic(arguments,
			q.ExtractHints(rt.None[Term](), arguments), v, analysisInfos)
	}

	// And(codomainQVars.zip(arguments).map { case (r, e) => r === e })
	argumentsMatch := func() Term {
		return AndObj.Apply2(rt.Map1(rt.Zip(codomainQVars, arguments), func(p rt.Tuple2[*Var, Term]) Term {
			return p.F1.EqEqEq(p.F2)
		}))
	}
	argumentsMatchExp := func() rt.Option[silver.Exp] {
		return codomainQVarsExp.Map(func(qv []*silver.LocalVarDecl) silver.Exp {
			return Ast.BigAnd(rt.Map1(rt.Zip(qv, argumentsExp.Get()), func(p rt.Tuple2[*silver.LocalVarDecl, silver.Exp]) silver.Exp {
				return silver.NewEqCmp(p.F1.LocalVar(), p.F2, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			}))
		})
	}
	// For magic wands the lookup is already the MWSF (applied directly by applyWand).
	snapOfLookup := func(lookup Term) Term {
		if _, ok := resource.(*silver.MagicWand); ok {
			return lookup
		}
		return lookup.Convert(Snap)
	}
	missingPermissionFailure := func(v0 Verifier, s0 *State, description string) *Failure {
		switch acc := resourceAccess.(type) {
		case silver.LocationAccess:
			return q.CreateFailure3(pve.DueTo(silver.NewInsufficientPermission(acc)), v0, s0, description)
		case *silver.MagicWand:
			return q.CreateFailure3(pve.DueTo(silver.NewMagicWandChunkNotFound(acc)), v0, s0, description)
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Found resource %s, which is not yet supported as a quantified resource.", rt.Str(resourceAccess))))
		}
	}

	consumeQP := func(s0 *State, h0 Heap, v0 Verifier,
		QS func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult {
		if s0.ExhaleExt() {
			failure := missingPermissionFailure(v0, s0, "single QP consume inside package")
			return MagicWandSupporter_Transfer[QuantifiedBasicChunk](MagicWandSupporter, s0, permissions, permissionsExp, failure, []*Var{}, v0, analysisInfos,
				func(s1 *State, h1 Heap, rPerm Term, rPermExp rt.Option[silver.Exp], v1 Verifier) rt.Tuple4[ConsumptionResult, *State, Heap, rt.Option[QuantifiedBasicChunk]] {
					relevantChunks, otherChunks := q.SplitHeap(h1, chunkIdentifier)
					result, s2, remainingChunks, untouchedChunks := q.RemovePermissions(
						s1,
						relevantChunks,
						codomainQVars,
						codomainQVarsExp,
						argumentsMatch(),
						argumentsMatchExp(),
						rt.Some(arguments),
						resource,
						rPerm,
						rPermExp,
						chunkOrderHeuristics,
						v,
						analysisInfos)
					h2 := HeapObj.Apply2(rt.Concat(rt.Up[Chunk](remainingChunks), rt.Up[Chunk](untouchedChunks), otherChunks))
					smDef1, smCache1 := q.SummarisingSnapshotMap(
						s2,
						resource,
						codomainQVars,
						rt.Diff(relevantChunks, untouchedChunks),
						v1,
						rt.None[Term](),    // optSmDomainDefinitionCondition
						rt.Some(arguments)) // optQVarsInstantiations
					permsTaken, permsTakenExp := quantifiedChunkPermsTaken(result, rPerm, rPermExp)
					consumedChunk := q.CreateSingletonQuantifiedChunk(
						codomainQVars, codomainQVarsExp, resource, arguments, argumentsExp, permsTaken, permsTakenExp, smDef1.Sm(), rt.None[int](), s.Program(), v1,
						analysisInfos.ForExhaledChunk())
					s3 := s2.Copy(func(c *StateFields) {
						c.functionRecorder = s2.FunctionRecorder().RecordFvfAndDomain(smDef1)
						c.smCache = smCache1
					})
					return rt.T4(result, s3, h2, rt.Some(consumedChunk))
				},
				func(s4 *State, chs []QuantifiedBasicChunk, v2 Verifier) VerificationResult {
					ch, hasLast := rt.LastOption(chs).Unpack()
					switch {
					case hasLast && returnSnap:
						lookup := ResourceLookup.Apply(resource, ch.SnapshotMap(), arguments, s4.Program())
						return QS(s4, s4.H(), rt.Some(snapOfLookup(lookup)), v2)
					case !hasLast && returnSnap:
						return QS(s4, s4.H(), rt.Some[Term](UtilsPkg.FreshSnap(Snap, v2)), v2)
					default:
						return QS(s4, s4.H(), rt.None[Term](), v2)
					}
				})
		}

		/* h0 is the partially consumed heap threaded through the enclosing consume; consuming
		 * from s0.h instead would ignore permissions removed by earlier conjuncts of the same
		 * assertion (s0.h is the main heap, used for evaluating expressions). */
		relevantChunks, otherChunks := q.SplitHeap(h0, chunkIdentifier)

		result, s1, remainingChunks, untouchedChunks := q.RemovePermissions(
			s0,
			relevantChunks,
			codomainQVars,
			codomainQVarsExp,
			argumentsMatch(),
			argumentsMatchExp(),
			rt.Some(arguments),
			resource,
			permissions,
			permissionsExp,
			chunkOrderHeuristics,
			v,
			analysisInfos)
		switch result.(type) {
		case *Complete:
			h1 := HeapObj.Apply2(rt.Concat(rt.Up[Chunk](remainingChunks), rt.Up[Chunk](untouchedChunks), otherChunks))
			// extract tags from all involved chunks and pick majority
			newTag := rt.Some(q.MostCommonTag(rt.Up[QuantifiedChunk](rt.Diff(relevantChunks, untouchedChunks))).
				GetOrElse(func() int { return v.Counter(q).Next() }))
			if returnSnap {
				smDef1, smCache1 := q.SummarisingSnapshotMap(
					s1,            // s
					resource,      // resource
					codomainQVars, // codomainQVars
					rt.Diff(relevantChunks, untouchedChunks), // relevantChunks
					v0,                 // v
					rt.None[Term](),    // optSmDomainDefinitionCondition
					rt.Some(arguments)) // optQVarsInstantiations
				s2 := s1.Copy(func(c *StateFields) {
					c.functionRecorder = s1.FunctionRecorder().RecordFvfAndDomain(smDef1)
					c.smCache = smCache1
					c.qpTag = newTag
				})
				lookup := ResourceLookup.Apply(resource, smDef1.Sm(), arguments, s2.Program())
				return QS(s2, h1, rt.Some(snapOfLookup(lookup)), v)
			}
			return QS(s1, h1, rt.None[Term](), v)
		case *Incomplete:
			failure := missingPermissionFailure(v, s, "single QP consume")
			q.RecordFailedFalseAssertion(s, v, analysisInfos)
			if s.RetryLevel() == 0 && v.ReportFurtherErrors() {
				snap := q.freshOptimalSnapshot(resource, s, v)
				return failure.Combine(func() VerificationResult {
					return Q(s, s.H(), rt.Some[Term](snap), v)
				}, false)
			}
			return failure
		default:
			panic(rt.NewMatchError(result))
		}
	}
	/* See the corresponding comment in consume: in the greedy QP modes, the consume is wrapped
	 * in a retry point so that failures lead to chunks being merged during the state
	 * consolidation before retrying (and, for ExhaleMode.MoreCompleteOnDemand, to falling back
	 * to the complete algorithm); in the standard mode, the wrapper is skipped. */
	if rt.Equal(VerifierObj.Config().ExhaleModeQP(), MoreComplete) {
		return consumeQP(s, h, v, Q)
	}
	return ExecutionFlowController.TryOrFail2(s.Copy(func(c *StateFields) { c.h = h }), v,
		func(s0 *State, v0 Verifier, QS func(*State, any, any, Verifier) VerificationResult) VerificationResult {
			return consumeQP(s0.Copy(func(c *StateFields) { c.h = s.H() }), s0.H(), v0,
				func(s2 *State, h2 Heap, optSnap rt.Option[Term], v2 Verifier) VerificationResult {
					return QS(s2, h2, optSnap, v2)
				})
		},
		func(s2 *State, r1 any, r2 any, v2 Verifier) VerificationResult {
			return Q(s2, rt.As[Heap](r1), rt.As[rt.Option[Term]](r2), v2)
		})
}

// AssertReadPermission is quantifiedChunkSupporter.assertReadPermission.
func (q *QuantifiedChunkSupporterT) AssertReadPermission(s *State,
	candidates []QuantifiedBasicChunk,
	codomainQVars []*Var,
	condition Term,
	perms Term,
	permsExp rt.Option[silver.Exp],
	v Verifier,
	analysisInfos AnalysisInfos) ConsumptionResult {

	var permsAvailable Term = NoPerm
	permsAvailableExp := rt.None[silver.Exp]()
	if q.DebugOn() {
		permsAvailableExp = rt.Some[silver.Exp](silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos))
	}

	for _, ch := range candidates {
		permsAvailable = PermPlusObj.Apply(rt.T2[Term, Term](permsAvailable, ch.Perm()))
		permsAvailableExp = permsAvailableExp.Map(func(pae silver.Exp) silver.Exp {
			return silver.NewPermAdd(pae, permsExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		})
	}

	tookEnoughCheck := Forall.Apply10(codomainQVars,
		ImpliesObj.Apply(rt.T2[Term, Term](condition,
			ImpliesObj.Apply(rt.T2[Term, Term](
				GreaterObj.Apply(rt.T2[Term, Term](perms, NoPerm)),
				GreaterObj.Apply(rt.T2[Term, Term](permsAvailable, NoPerm)))))),
		[]*Trigger{})

	// final check
	if v.Decider().Check(tookEnoughCheck, VerifierObj.Config().AssertTimeout().GetOrElse(func() int { return 0 }),
		analysisInfos) /* This check is a must-check, i.e. an assert */ {
		return NewComplete()
	}
	return NewIncomplete(PermMinusObj.Apply(rt.T2[Term, Term](permsAvailable, perms)), permsAvailableExp.Map(func(pa silver.Exp) silver.Exp {
		return silver.NewPermSub(pa, permsExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	}))
}

// RemovePermissions removes (or in the case of quantified permissions, expressions that may evaluate to
// wildcards, constrains) `perms` permissions to the locations described by `condition` from
// the given chunks. In the greedy QP mode, a chunk is only considered if the locations to
// remove are provably a subset of the chunk's locations or vice versa; in the standard mode,
// all chunks are considered, as in the non-quantified case. Returns the consumption result,
// the resulting state, the chunks with updated permission amounts, and the chunks that were
// provably not affected by the removal (which callers may exclude e.g. from summarisation).
func (q *QuantifiedChunkSupporterT) RemovePermissions(s *State,
	relevantChunks []QuantifiedBasicChunk,
	codomainQVars []*Var, /* rs := r_1, ..., r_m */
	codomainQVarsExp rt.Option[[]*silver.LocalVarDecl],
	condition Term, // c(rs)
	conditionExp rt.Option[silver.Exp], // c(rs)
	/* optionally actual known values vs := v_1, ..., v_m for all codomainQVars
	 * (if we're consuming a single location), i.e., if condition is
	 * forall i :: r_i == v_i */
	optQVarValues rt.Option[[]Term],
	resource silver.Resource, // field f: e_1(rs).f; or predicate P: P(es); or magic wand
	perms Term, // p(rs)
	permsExp rt.Option[silver.Exp], // p(rs)
	chunkOrderHeuristic func([]QuantifiedBasicChunk) []QuantifiedBasicChunk,
	v Verifier,
	analysisInfos AnalysisInfos) (ConsumptionResult, *State, []QuantifiedBasicChunk, []QuantifiedBasicChunk) {

	debugOn := q.DebugOn()

	rmPermRecord := NewCommentRecord(rt.Some("removePermissions"), s, v.Decider().Pcs())
	sepIdentifier := v.SymbExLog().OpenScope(rmPermRecord)

	requiredId := ChunkIdentifier.Apply(resource, s.Program())
	rt.Assert(
		rt.Forall(relevantChunks, func(ch QuantifiedBasicChunk) bool { return rt.Equal(ch.Id(), requiredId) }),
		func() string {
			return fmt.Sprintf("Expected only chunks for resource %s, but got: %s", rt.Str(resource), rt.Str(relevantChunks))
		})

	var candidates []QuantifiedBasicChunk
	if VerifierObj.Config().DisableChunkOrderHeuristics().Apply() {
		candidates = relevantChunks
	} else {
		candidates = chunkOrderHeuristic(relevantChunks)
	}

	constrainPermissions := !Utils.ConsumeExactRead(perms, s.ConstrainableARPs())
	if s.AssertReadAccessOnly() {
		result := q.AssertReadPermission(s, candidates, codomainQVars, condition, perms, permsExp, v, analysisInfos)
		return result, s, relevantChunks, []QuantifiedBasicChunk{}
	}

	remainingChunks := []QuantifiedBasicChunk{}
	untouchedChunks := []QuantifiedBasicChunk{}
	permsNeeded := perms
	permsNeededExp := permsExp
	initialExp := rt.None[silver.Exp]()
	if debugOn {
		initialExp = rt.Some[silver.Exp](silver.NewTrueLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos))
	}
	var success ConsumptionResult = NewIncomplete(permsNeeded, initialExp)

	v.Decider().Prover().Comment(func() string { return "Precomputing data for removing quantified permissions" })

	additionalArgs := quantifiedChunkVarsOf(rt.Concat(s.PackagingWandSnapshots(), s.FunctionRecorderQuantifiedVariables(), s.QuantifiedVariables()))
	currentFunctionRecorder := s.FunctionRecorder()

	v.Decider().Prover().Saturate2(VerifierObj.Config().ProverSaturationTimeouts().BeforeIteration())
	for _, ch := range candidates {
		if success.IsComplete() {
			untouchedChunks = rt.Append(untouchedChunks, ch)
			continue
		}
		// ME: When using Z3 via API, it is beneficial to not use macros, since macro-terms will *always* be different
		// (leading to new terms that have to be translated), whereas without macros, we can usually use a term
		// that already exists.
		// ME: Update: Actually, it seems better to use macros even with the API since Silicon terms can grow so large
		// that e.g. the instantiate call in createPermissionConstraintAndDepletedCheck takes forever, before even
		// converting to a Z3 term.
		// During function verification, we should not define macros, since they could contain resullt, which is not
		// defined elsewhere.
		// Inline pTaken (instead of defining a macro) when a counterexample is requested, so that the
		// chunk's permission term contains proper permission arithmetic the counterexample machinery
		// can evaluate, rather than an opaque macro application.
		declareMacro := rt.Equal(s.FunctionRecorder(), NoopFunctionRecorder) && VerifierObj.Config().Counterexample().ToOption().IsEmpty() // && !Verifier.config.useFlyweight

		permsProvided := ch.Perm()
		permsProvidedExp := ch.PermExp()

		/* In greedy mode, a chunk is only used if the locations to remove are provably a subset of
		 * the chunk's locations or vice versa; in standard (more complete)
		 * mode, every chunk is used, as in the classic QP exhale algorithm. */
		chunkRelevant := s.MoreCompleteExhaleQP()
		if !chunkRelevant {
			superSetCheck := Forall.Apply10(codomainQVars, ImpliesObj.Apply(rt.T2[Term, Term](AndObj.Apply(condition, Perms.IsPositive(permsNeeded)), Perms.IsPositive(permsProvided))), []*Trigger{})
			subSetCheck := Forall.Apply10(codomainQVars, ImpliesObj.Apply(rt.T2[Term, Term](Perms.IsPositive(permsProvided), AndObj.Apply(condition, Perms.IsPositive(permsNeeded)))), []*Trigger{})
			chunkRelevant = v.Decider().Check(subSetCheck, 10*VerifierObj.Config().CheckTimeout().Apply(), analysisInfos) ||
				v.Decider().Check(superSetCheck, 10*VerifierObj.Config().CheckTimeout().Apply(), analysisInfos)
		}

		if !chunkRelevant {
			untouchedChunks = rt.Append(untouchedChunks, ch)
			continue
		}

		var permsTaken Term
		if declareMacro {
			permsTakenBody := IteObj.Apply(rt.T3[Term, Term, Term](condition, PermMinObj.Apply(rt.T2[Term, Term](permsProvided, permsNeeded)), NoPerm))
			permsTakenArgs := rt.Concat(codomainQVars, additionalArgs)
			permsTakenDecl := v.Decider().FreshMacro("pTaken", permsTakenArgs, permsTakenBody)
			permsTakenMacro := MacroObj.Apply(rt.T3[Identifier, []Sort, Sort](permsTakenDecl.Id(),
				rt.Map1(permsTakenDecl.Args(), func(x *Var) Sort { return x.Sort() }), permsTakenDecl.Body().Sort()))
			currentFunctionRecorder = currentFunctionRecorder.RecordFreshMacro(permsTakenDecl)
			permsTakenApp := AppObj.Apply2(permsTakenMacro, rt.Up[Term](permsTakenArgs))
			v.SymbExLog().AddMacro(permsTakenApp, permsTakenBody)
			permsTaken = permsTakenApp
		} else {
			permsTaken = IteObj.Apply(rt.T3[Term, Term, Term](condition, PermMinObj.Apply(rt.T2[Term, Term](permsProvided, permsNeeded)), NoPerm))
		}
		neededExp := permsNeededExp
		permsTakenExp := conditionExp.Map(func(c silver.Exp) silver.Exp {
			return silver.NewCondExp(c, Ast.BuildMinExp([]silver.Exp{permsProvidedExp.Get(), neededExp.Get()}, silver.Perm),
				silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		})

		permsNeeded = PermMinusObj.Apply(rt.T2[Term, Term](permsNeeded, permsTaken))
		permsNeededExp = permsNeededExp.Map(func(pn silver.Exp) silver.Exp {
			return silver.NewPermSub(pn, permsTakenExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		})

		permissionConstraint, depletedCheck, permissionConstraintExp, _ :=
			q.createPermissionConstraintAndDepletedCheck(
				codomainQVars, codomainQVarsExp, condition, conditionExp, optQVarValues, perms, permsExp, constrainPermissions, ch, permsTaken, permsTakenExp, v)

		if constrainPermissions {
			v.Decider().Prover().Comment(func() string { return fmt.Sprintf("Constrain original permissions %s", rt.Str(perms)) })

			v.Decider().Assume(permissionConstraint, permissionConstraintExp, permissionConstraintExp, analysisInfos)
			remainingChunks =
				rt.Append(remainingChunks, v.ChunkFactory().PermMinus2(ch, permsTaken, permsTakenExp, analysisInfos))
		} else {
			v.Decider().Prover().Comment(func() string { return "Chunk depleted?" })
			chunkDepleted := v.Decider().Check(depletedCheck, VerifierObj.Config().SplitTimeout().Apply(),
				analysisInfos.OverrideDependencyType2(silver.OriginTypeObj.Internal()))
			if !chunkDepleted {
				unusedCheck := Forall.Apply10(codomainQVars, permsTaken.EqEqEq(NoPerm), []*Trigger{})
				chunkUnused := v.Decider().Check(unusedCheck, VerifierObj.Config().CheckTimeout().Apply(),
					analysisInfos.OverrideDependencyType2(silver.OriginTypeObj.Internal()))
				if chunkUnused {
					untouchedChunks = rt.Append(untouchedChunks, ch)
				} else {
					remainingChunks = rt.Append(remainingChunks, v.ChunkFactory().PermMinus2(ch, permsTaken, permsTakenExp, analysisInfos))
				}
			} else {
				// required to register the taken permissions in the dependency analysis
				_ = v.ChunkFactory().WithPerm(ch, permsTaken, rt.None[silver.Exp](), analysisInfos.ForExhaledChunk())
			}
		}
		tookEnoughCheck := Forall.Apply10(codomainQVars, ImpliesObj.Apply(rt.T2[Term, Term](condition, permsNeeded.EqEqEq(NoPerm))), []*Trigger{})
		v.Decider().Prover().Comment(func() string { return "Intermediate check if already taken enough permissions" })
		if v.Decider().Check(tookEnoughCheck, VerifierObj.Config().SplitTimeout().Apply(), analysisInfos) {
			success = NewComplete()
		} else {
			success = NewIncomplete(permsNeeded, permsNeededExp)
		}
	}
	/* The success-check inside this loop is done with a (short) timeout.
	 * Outside of the loop, the last success-check (potentially) needs to be
	 * re-done, but without a timeout. In order to make this possible,
	 * the assertion to check is recorded by tookEnoughCheck.
	 */

	tookEnoughCheck := Forall.Apply10(codomainQVars, ImpliesObj.Apply(rt.T2[Term, Term](condition, permsNeeded.EqEqEq(NoPerm))), []*Trigger{})
	v.Decider().Prover().Comment(func() string { return "Final check if taken enough permissions" })
	if success.IsComplete() || v.Decider().Check(tookEnoughCheck, VerifierObj.Config().AssertTimeout().GetOrElse(func() int { return 0 }),
		analysisInfos) /* This check is a must-check, i.e. an assert */ {
		success = NewComplete()
	}
	v.Decider().Prover().Comment(func() string { return "Done removing quantified permissions" })
	v.SymbExLog().CloseScope(sepIdentifier)

	return success, s.Copy(func(c *StateFields) { c.functionRecorder = currentFunctionRecorder }), remainingChunks, untouchedChunks
}

// createPermissionConstraintAndDepletedCheck is the private method of the same name.
func (q *QuantifiedChunkSupporterT) createPermissionConstraintAndDepletedCheck(codomainQVars []*Var, /* rs := r_1, ..., r_m */
	codomainQVarsExp rt.Option[[]*silver.LocalVarDecl],
	condition Term, // c(rs)
	conditionExp rt.Option[silver.Exp],
	optQVarValues rt.Option[[]Term], /* vs := v_1, ..., v_m  if c is r_1 == v_1 && ... */
	perms Term, // p(rs)
	permsExp rt.Option[silver.Exp],
	constrainPermissions bool,
	ithChunk QuantifiedBasicChunk,
	ithPTaken Term,
	ithPTakenExp rt.Option[silver.Exp],
	v Verifier) (Term, Term, rt.Option[silver.Exp], rt.Option[silver.Exp]) {

	conditionalizedPerms := IteObj.Apply(rt.T3[Term, Term, Term](condition, perms, NoPerm)) // c(rs) ? p(rs) : none

	conditionalizedPermsExp := conditionExp.Map(func(c silver.Exp) silver.Exp {
		return silver.NewCondExp(c, permsExp.Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos),
			silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	})

	quantifiedPermissionConstraint := rt.None[*Quantification]()
	quantifiedPermissionConstraintExp := rt.None[rt.Option[silver.Exp]]()
	if constrainPermissions {
		// TODO: Reconsider choice of triggers (use e.g. r.f, once possible)
		forall := Forall.Apply11(
			codomainQVars,
			ImpliesObj.Apply(rt.T2[Term, Term](
				ithChunk.Perm().BangEqEq(NoPerm),
				PermLessObj.Apply(rt.T2[Term, Term](conditionalizedPerms, ithChunk.Perm())))),
			[]*Trigger{},
			fmt.Sprintf("qp.srp%d", v.Counter(q).Next()))

		forallExp := rt.None[silver.Exp]()
		if q.DebugOn() {
			forallExp = rt.Some[silver.Exp](silver.NewForall(codomainQVarsExp.Get(), []*silver.Trigger{}, silver.NewImplies(
				silver.NewNeCmp(ithChunk.PermExp().Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
				silver.NewPermLtCmp(conditionalizedPermsExp.Get(), ithChunk.PermExp().Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
				silver.NoPosition, silver.NoInfo, silver.NoTrafos),
				silver.NoPosition, silver.NoInfo, silver.NoTrafos))
		}

		forallWithTriggers := forall
		if !VerifierObj.Config().DisableISCTriggers().Apply() {
			forallWithTriggers = v.QuantifierSupporter().AutoTrigger(forall)
		}

		quantifiedPermissionConstraint = rt.Some(forallWithTriggers)
		quantifiedPermissionConstraintExp = rt.Some(forallExp)
	}

	quantifiedDepletedCheck := Forall.Apply10(codomainQVars,
		PermMinusObj.Apply(rt.T2[Term, Term](ithChunk.Perm(), ithPTaken)).EqEqEq(NoPerm), []*Trigger{})

	quantifiedDepletedCheckExp := codomainQVarsExp.Map(func(qv []*silver.LocalVarDecl) silver.Exp {
		return silver.NewForall(qv, []*silver.Trigger{}, silver.NewEqCmp(
			silver.NewPermSub(ithChunk.PermExp().Get(), ithPTakenExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
			silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos),
			silver.NoPosition, silver.NoInfo, silver.NoTrafos),
			silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	})

	var permissionConstraint rt.Option[Term]
	depletedCheck := quantifiedDepletedCheck
	if values, ok := optQVarValues.Unpack(); ok {
		permissionConstraint = quantifiedPermissionConstraint.Map(func(q1 *Quantification) Term { return q1.Instantiate(values) })
	} else {
		permissionConstraint = rt.UpOption[Term](quantifiedPermissionConstraint)
	}

	return permissionConstraint.GetOrElse(func() Term { return TrueObj }),
		depletedCheck,
		quantifiedPermissionConstraintExp.Map(func(e rt.Option[silver.Exp]) silver.Exp {
			return e.GetOrElse(func() silver.Exp {
				return silver.NewTrueLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			})
		}),
		quantifiedDepletedCheckExp
}

/* Misc */

// FreshSnapshotMap is quantifiedChunkSupporter.freshSnapshotMap.
//
// ATTENTION: Never create a snapshot map without calling this method!
func (q *QuantifiedChunkSupporterT) FreshSnapshotMap(s *State,
	resource silver.Resource,
	appliedArgs []Term,
	v Verifier) Term {

	/* TODO: Snapshot maps *not* used in snapshots, e.g. those used in chunks, could
	 *       be encoded as (total, underconstrained) SMT functions since their domains
	 *       don't need to be precisely known.
	 */

	// TODO: Avoid need for pattern matching on resource
	var snapshotMapSort Sort
	switch r := resource.(type) {
	case *silver.Field:
		snapshotMapSort = NewFieldValueFunction(v.SymbolConverter().ToSort(r.Typ()), r.Name())
	case *silver.Predicate:
		// TODO: Reconsider use of and general design behind s.predicateSnapMap
		snapshotMapSort = NewPredicateSnapFunction(s.PredicateSnapMap().Apply(r.Name()), r.Name())
	case *silver.MagicWand:
		snapshotMapSort = NewPredicateSnapFunction(MagicWandSnapFunction, MagicWandIdentifierObj.Apply(r, s.Program()).String())
	default:
		// resource.getClass.getSimpleName
		className := fmt.Sprintf("%T", resource)
		className = className[strings.LastIndexByte(className, '.')+1:]
		panic(rt.NewRuntimeException(fmt.Sprintf("Found yet unsupported resource %s (%s)", rt.Str(resource), className)))
	}

	freshFvf := v.Decider().AppliedFresh("sm", snapshotMapSort, appliedArgs)

	return freshFvf
}

// FreshPermMap is quantifiedChunkSupporter.freshPermMap.
func (q *QuantifiedChunkSupporterT) FreshPermMap(resource silver.Resource,
	appliedArgs []Term,
	v Verifier) Term {

	var permMapSort Sort
	switch resource.(type) {
	case *silver.Field:
		permMapSort = NewFieldPermFunction()
	case *silver.Predicate, *silver.MagicWand:
		permMapSort = NewPredicatePermFunction()
	default:
		panic(rt.NewMatchError(resource))
	}

	freshPM := v.Decider().AppliedFresh("pm", permMapSort, appliedArgs)

	return freshPM
}

// InjectivityAxiom is quantifiedChunkSupporter.injectivityAxiom.
func (q *QuantifiedChunkSupporterT) InjectivityAxiom(qvars []*Var,
	condition Term,
	perms Term,
	arguments []Term,
	triggers []*Trigger,
	qidPrefix string,
	program *silver.Program) *Quantification {

	qvars1 := rt.Map1(qvars, func(x *Var) *Var {
		return x.Copy(x.Id().Rename(func(id string) string { return id + "1" }), x.Sort(), x.IsWildcard())
	})
	qvars2 := rt.Map1(qvars, func(x *Var) *Var {
		return x.Copy(x.Id().Rename(func(id string) string { return id + "2" }), x.Sort(), x.IsWildcard())
	})

	effectiveCondition := AndObj.Apply(condition, Perms.IsPositive(perms))

	qvarTerms, qvarTerms1, qvarTerms2 := rt.Up[Term](qvars), rt.Up[Term](qvars1), rt.Up[Term](qvars2)
	cond1 := Term_Replace2(effectiveCondition, qvarTerms, qvarTerms1)
	cond2 := Term_Replace2(effectiveCondition, qvarTerms, qvarTerms2)

	args1 := rt.Map1(arguments, func(a Term) Term { return Term_Replace2(a, qvarTerms, qvarTerms1) })
	args2 := rt.Map1(arguments, func(a Term) Term { return Term_Replace2(a, qvarTerms, qvarTerms2) })

	// Note: all lists, such as qvars1 and qvars2, are assumed to have pairwise same length

	var argsEqual Term
	if len(args1) == 0 {
		argsEqual = TrueObj
	} else {
		argsEqual = rt.ReduceLeft(
			rt.Map1(rt.Zip(args1, args2), func(argsRenamed rt.Tuple2[Term, Term]) Term { return argsRenamed.F1.EqEqEq(argsRenamed.F2) }),
			func(a1, a2 Term) Term { return AndObj.Apply(a1, a2) })
	}

	varsEqual := rt.ReduceLeft(
		rt.Map1(rt.Zip(qvars1, qvars2), func(vars rt.Tuple2[*Var, *Var]) Term { return vars.F1.EqEqEq(vars.F2) }),
		func(v1, v2 Term) Term { return AndObj.Apply(v1, v2) })

	implies := ImpliesObj.Apply(rt.T2[Term, Term](
		AndObj.Apply(cond1,
			cond2,
			argsEqual),
		varsEqual))

	return Forall.Apply11(
		rt.Concat(qvars1, qvars2),
		implies,
		triggers,
		qidPrefix+"-rcvrInj")
}

// GetFreshInverseFunctions implements QuantifiedChunkSupport.GetFreshInverseFunctions.
//
// TODO: Update method's API documentation
func (q *QuantifiedChunkSupporterT) GetFreshInverseFunctions(qvars []*Var, /* xs := x_1, ..., x_n */
	qvarExps rt.Option[[]*silver.LocalVarDecl],
	condition Term, /* c(xs) */
	invertibles []Term, /* fs := f_1(xs), ..., f_m(xs) */
	invertibleExps rt.Option[[]silver.Exp],
	codomainQVars []*Var, /* rs := r_1, ..., r_m */
	codomainQVarExps rt.Option[[]*silver.LocalVarDecl],
	additionalInvArgs []*Var,
	additionalInvArgExps rt.Option[[]silver.AbstractLocalVar],
	stateQVars []*Var,
	userProvidedTriggers rt.Option[[]*Trigger],
	qidPrefix string,
	v Verifier) (*InverseFunctions, []Term) {

	rt.Assert(
		len(invertibles) == len(codomainQVars),
		func() string {
			return fmt.Sprintf("Number of invertibles (%d: %s) doesn't ", len(invertibles), rt.MkString(invertibles, "", ", ", "")) +
				"equal number of codomain quantification variables " +
				fmt.Sprintf("(%d: %s)", len(codomainQVars), rt.MkString(codomainQVars, "", ", ", ""))
		})

	rt.Assert(
		rt.Forall(rt.Zip(invertibles, codomainQVars), func(p rt.Tuple2[Term, *Var]) bool { return rt.Equal(p.F1.Sort(), p.F2.Sort()) }),
		func() string {
			return fmt.Sprintf("Sorts of the invertibles %s doesn't match the sorts of the ", rt.MkString(invertibles, "", ", ", "")) +
				fmt.Sprintf("codomain quantification variables %s", rt.MkString(codomainQVars, "", ", ", ""))
		})

	qvarsWithIndices := rt.ZipWithIndex(qvars)

	qvarTerms := rt.Up[Term](qvars)
	codomainQVarTerms := rt.Up[Term](codomainQVars)
	additionalInvArgTerms := rt.Up[Term](additionalInvArgs)

	inverseFunctions := make([]Function, len(qvars)) /* inv_i */
	imageFunctions := make([]Function, len(qvars))   /* img_i */
	imagesOfFcts := make([]Term, len(qvars))         /* img_i(f_1(xs), ..., f_m(xs)) */
	imagesOfCodomains := make([]Term, len(qvars))    /* img_i(rs) */
	inversesOfFcts := make([]Term, len(qvars))       /* inv_i(f_1(xs), ..., f_m(xs)) */
	inversesOfCodomains := make([]Term, len(qvars))  /* inv_i(rs) */

	// (additionalInvArgs map (_.sort)) ++ invertibles.map(_.sort)
	argSorts := rt.Concat(
		rt.Map1(additionalInvArgs, func(x *Var) Sort { return x.Sort() }),
		rt.Map1(invertibles, func(t Term) Sort { return t.Sort() }))

	for _, qvarWithIndex := range qvarsWithIndices {
		qvar, idx := qvarWithIndex.F1, qvarWithIndex.F2
		fun := v.Decider().Fresh2("inv", argSorts, qvar.Sort())
		inv := func(ts []Term) Term { return AppObj.Apply2(fun, rt.Concat(additionalInvArgTerms, ts)) }

		inverseFunctions[idx] = fun
		inversesOfFcts[idx] = inv(invertibles)
		inversesOfCodomains[idx] = inv(codomainQVarTerms)

		imgFun := v.Decider().Fresh2("img", argSorts, Bool)
		img := func(ts []Term) Term { return AppObj.Apply2(imgFun, rt.Concat(additionalInvArgTerms, ts)) }

		imageFunctions[idx] = imgFun
		imagesOfFcts[idx] = img(invertibles)
		imagesOfCodomains[idx] = img(codomainQVarTerms)
	}

	/* f_1(inv_1(rs), ..., inv_n(rs)), ...,  f_m(inv_1(rs), ..., inv_n(rs)) */
	fctsOfInversesOfCodomain := rt.Map1(invertibles, func(t Term) Term {
		return Term_Replace2(t, qvarTerms, inversesOfCodomains)
	})

	/* c(inv_1(rs), ..., inv_n(rs)) */
	conditionOfInverses := Term_Replace2(condition, qvarTerms, inversesOfCodomains)

	/* c(xs) ==>
	 *       inv_1(f_1(xs), ..., f_m(xs)) == x_1 && img_1(f_1(xs), ..., f_m(xs)) &&
	 *   &&  ...
	 *   &&  inv_n(f_1(xs), ..., f_m(xs)) == x_n && img_n(f_1(xs), ..., f_m(xs))
	 */
	axInvsOfFctsBody := ImpliesObj.Apply(rt.T2[Term, Term](
		condition,
		AndObj.Apply(
			AndObj.Apply2(rt.Map1(qvarsWithIndices, func(p rt.Tuple2[*Var, int]) Term { return inversesOfFcts[p.F2].EqEqEq(p.F1) })),
			AndObj.Apply2(rt.Map1(qvarsWithIndices, func(p rt.Tuple2[*Var, int]) Term { return imagesOfFcts[p.F2] })))))

	var axInvsOfFct *Quantification
	if triggers, ok := userProvidedTriggers.Unpack(); !ok {
		/* No user-provided triggers; use trigger inference to create the quantifier */
		toSearch := []Term{}
		if !VerifierObj.Config().DisableISCTriggers().Apply() {
			toSearch = []Term{AndObj.Apply2(invertibles), axInvsOfFctsBody}
		}
		axInvsOfFct = v.TriggerGenerator().AssembleQuantification(
			Forall,
			qvars,
			axInvsOfFctsBody,
			toSearch,
			qidPrefix+"-invOfFct",
			len(stateQVars) == 0, // isGlobal
			v.AxiomRewriter())
	} else {
		/* User-provided triggers; create quantifier directly */
		effectiveTriggers := triggers
		if VerifierObj.Config().DisableISCTriggers().Apply() {
			effectiveTriggers = []*Trigger{}
		}
		axInvsOfFct = Forall.Apply11(
			qvars,
			axInvsOfFctsBody,
			effectiveTriggers,
			qidPrefix+"-invOfFct")
	}

	/* c(inv_1(rs), ..., inv_n(rs)) && img_1(rs) && ... && img_n(rs) ==>
	 *    f_1(inv_1(rs), ..., inv_n(rs)) == r_1
	 */
	axFctsOfInvsBody := ImpliesObj.Apply(rt.T2[Term, Term](
		AndObj.Apply(AndObj.Apply2(imagesOfCodomains), conditionOfInverses),
		AndObj.Apply2(
			rt.Map1(rt.Zip(fctsOfInversesOfCodomain, codomainQVars), func(p rt.Tuple2[Term, *Var]) Term {
				return p.F1.EqEqEq(p.F2)
			}))))

	axFctsOfInvsTriggers := []*Trigger{}
	if !VerifierObj.Config().DisableISCTriggers().Apply() {
		axFctsOfInvsTriggers = rt.Map1(inversesOfCodomains, func(t Term) *Trigger { return TriggerObj.Apply2(t) })
	}

	axFctsOfInvs := v.TriggerGenerator().AssembleQuantification2(
		Forall,
		codomainQVars,
		axFctsOfInvsBody,
		axFctsOfInvsTriggers,
		qidPrefix+"-fctOfInv",
		len(stateQVars) == 0, // isGlobal
		v.AxiomRewriter())

	res := NewInverseFunctions(
		condition,
		invertibles,
		invertibleExps,
		additionalInvArgTerms,
		axInvsOfFct,
		axFctsOfInvs,
		qvarExps,
		rt.MapOf(rt.Zip(qvars, inverseFunctions)...),
		rt.MapOf(rt.Filter(rt.Zip(qvars, imageFunctions), func(p rt.Tuple2[*Var, Function]) bool { return p.F2 != nil })...))
	return res, imagesOfCodomains
}

// HintBasedChunkOrderHeuristic is quantifiedChunkSupporter.hintBasedChunkOrderHeuristic.
func (q *QuantifiedChunkSupporterT) HintBasedChunkOrderHeuristic(hints []Term) func([]QuantifiedBasicChunk) []QuantifiedBasicChunk {
	return func(chunks []QuantifiedBasicChunk) []QuantifiedBasicChunk {
		matchingChunks, otherChunks := rt.Partition(chunks, func(ch QuantifiedBasicChunk) bool { return rt.Equal(ch.Hints(), hints) })

		return rt.Concat(matchingChunks, otherChunks)
	}
}

// MostCommonTag is quantifiedChunkSupporter.mostCommonTag.
func (q *QuantifiedChunkSupporterT) MostCommonTag(chunks []QuantifiedChunk) rt.Option[int] {
	tagged := rt.Filter(chunks, func(ch QuantifiedChunk) bool { return ch.Tag().IsDefined() })
	groups := rt.GroupBy(tagged, func(ch QuantifiedChunk) rt.Option[int] { return ch.Tag() })
	bestTag, bestSize := rt.None[int](), 0
	// maxByOption: the first entry of maximal size wins
	for _, group := range groups.Entries() {
		if len(group.F2) > bestSize {
			bestTag, bestSize = group.F1, len(group.F2)
		}
	}
	return bestTag
}

// FindChunk is quantifiedChunkSupporter.findChunk.
func (q *QuantifiedChunkSupporterT) FindChunk(chunks []Chunk, chunk QuantifiedChunk, v Verifier, analysisInfos AnalysisInfos) rt.Option[QuantifiedChunk] {
	if rt.Equal(VerifierObj.Config().ExhaleModeQP(), MoreComplete) {
		return q.findChunkWithProvenAliases(chunks, chunk, v, analysisInfos)
	}
	return q.findChunkGreedy(chunks, chunk, v, analysisInfos)
}

// quantifiedChunksWithIdOf is
// `chunks.flatMap { case ch: QuantifiedBasicChunk if ch.id == chunk.id => Some(ch); case _ => None }`.
func quantifiedChunksWithIdOf(chunks []Chunk, chunk QuantifiedChunk) []QuantifiedBasicChunk {
	return rt.Collect(chunks, func(c Chunk) (QuantifiedBasicChunk, bool) {
		if ch, ok := c.(QuantifiedBasicChunk); ok && rt.Equal(ch.Id(), chunk.Id()) {
			return ch, true
		}
		return nil, false
	})
}

/* Chunk matching used with the greedy QP exhale algorithm: merge chunks that stem from the
 * same original QP assertion, identified cheaply via syntactically equal original conditions
 * or equal tags, and otherwise via prover-checked subset relations between one chunk's
 * permission footprint and the other chunk's original condition. */
func (q *QuantifiedChunkSupporterT) findChunkGreedy(chunks []Chunk, chunk QuantifiedChunk, v Verifier, analysisInfos AnalysisInfos) rt.Option[QuantifiedChunk] {
	relevantChunks := quantifiedChunksWithIdOf(chunks, chunk)
	codomainQVars := chunk.QuantifiedVars()
	codomainQVarTerms := rt.Up[Term](codomainQVars)

	// Positive permission implies the chunk's condition, which is a refinement of its original
	// condition; hence syntactically equal original conditions guarantee the subset checks below.
	syntacticMatch := rt.Find(relevantChunks, func(ch QuantifiedBasicChunk) bool {
		return rt.Equal(Term_Replace2(ch.OrgCondition(), rt.Up[Term](ch.QuantifiedVars()), codomainQVarTerms), chunk.OrgCondition())
	})
	if syntacticMatch.IsDefined() {
		return rt.UpOption[QuantifiedChunk](syntacticMatch)
	}

	if chunk.Tag().IsDefined() {
		sameTag := rt.Find(relevantChunks, func(ch QuantifiedBasicChunk) bool { return rt.Equal(ch.Tag(), chunk.Tag()) })
		if sameTag.IsDefined() {
			return rt.UpOption[QuantifiedChunk](sameTag)
		}
	}

	for _, ch := range relevantChunks {
		chQVarTerms := rt.Up[Term](ch.QuantifiedVars())
		replacedPerm := Term_Replace2(ch.Perm(), chQVarTerms, codomainQVarTerms)
		replacedOrgCond := Term_Replace2(ch.OrgCondition(), chQVarTerms, codomainQVarTerms)
		supersetCheck := Forall.Apply10(codomainQVars, ImpliesObj.Apply(rt.T2[Term, Term](Perms.IsPositive(replacedPerm), chunk.OrgCondition())), []*Trigger{})
		subsetCheck := Forall.Apply10(codomainQVars, ImpliesObj.Apply(rt.T2[Term, Term](Perms.IsPositive(chunk.Perm()), replacedOrgCond)), []*Trigger{})
		if v.Decider().Check(supersetCheck, 10*VerifierObj.Config().CheckTimeout().Apply(), analysisInfos) ||
			v.Decider().Check(subsetCheck, 10*VerifierObj.Config().CheckTimeout().Apply(), analysisInfos) {
			return rt.Some[QuantifiedChunk](ch)
		}
	}
	return rt.None[QuantifiedChunk]()
}

/* Replaces the chunk's quantified variables in its invertibles by the corresponding inverse
 * function applications, so that invertibles of different chunks can be compared. */
func (q *QuantifiedChunkSupporterT) invertiblesWithInversesApplied(invs []*InverseFunctions, quantifiedVars []*Var) []Term {
	res := []Term{}
	for _, inv := range invs {
		qvarsAndInverses := rt.MapOf(rt.Map1(inv.QvarsToInverses().Entries(), func(e rt.Tuple2[*Var, Function]) rt.Tuple2[Term, Term] {
			return rt.T2[Term, Term](e.F1, AppObj.Apply2(e.F2, rt.Concat(inv.AdditionalArguments(), rt.Up[Term](quantifiedVars))))
		})...)
		for _, t := range inv.Invertibles() {
			res = append(res, t.Replace3(qvarsAndInverses))
		}
	}
	return res
}

/* Chunk matching used with the standard QP exhale algorithm: merge only chunks that provably
 * denote the same location(s), i.e. singleton chunks with provably equal receivers, or
 * quantified chunks with provably equal receiver expressions and conditions. */
func (q *QuantifiedChunkSupporterT) findChunkWithProvenAliases(chunks []Chunk, chunk QuantifiedChunk, v Verifier,
	analysisInfos AnalysisInfos) rt.Option[QuantifiedChunk] {

	// (invertiblesWithInversesApplied(c.invs, c.quantifiedVars), c.quantifiedVars, c.condition)
	// for field and predicate chunks with inverse functions
	quantifiedInfo := func(c Chunk) rt.Option[rt.Tuple3[[]Term, []*Var, Term]] {
		switch qc := c.(type) {
		case *QuantifiedFieldChunk:
			if len(qc.Invs()) != 0 {
				return rt.Some(rt.T3(q.invertiblesWithInversesApplied(qc.Invs(), qc.QuantifiedVars()), qc.QuantifiedVars(), qc.Condition()))
			}
		case *QuantifiedPredicateChunk:
			if len(qc.Invs()) != 0 {
				return rt.Some(rt.T3(q.invertiblesWithInversesApplied(qc.Invs(), qc.QuantifiedVars()), qc.QuantifiedVars(), qc.Condition()))
			}
		}
		return rt.None[rt.Tuple3[[]Term, []*Var, Term]]()
	}
	// (c.singletonArguments.get, c.condition) for singleton field and predicate chunks
	singletonInfo := func(c Chunk) rt.Option[rt.Tuple2[[]Term, Term]] {
		switch qc := c.(type) {
		case *QuantifiedFieldChunk:
			if qc.SingletonArguments().IsDefined() {
				return rt.Some(rt.T2(qc.SingletonArguments().Get(), qc.Condition()))
			}
		case *QuantifiedPredicateChunk:
			if qc.SingletonArguments().IsDefined() {
				return rt.Some(rt.T2(qc.SingletonArguments().Get(), qc.Condition()))
			}
		}
		return rt.None[rt.Tuple2[[]Term, Term]]()
	}
	learnEquality := func(equalityTerm Term) {
		// Learn the equality
		debugExp := rt.None[DebugExp]()
		if q.DebugOn() {
			debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance5("Chunks alias", true))
		}
		v.Decider().Assume2(equalityTerm, debugExp, analysisInfos.OverrideDependencyType2(silver.OriginTypeObj.Internal()))
	}

	left, isLeft := quantifiedInfo(chunk).Unpack()
	if !isLeft {
		right, isRight := singletonInfo(chunk).Unpack()
		if !isRight {
			return rt.None[QuantifiedChunk]()
		}
		singletonArguments, cond := right.F1, right.F2
		return rt.UpOption[QuantifiedChunk](rt.Find(quantifiedChunksWithIdOf(chunks, chunk), func(ch QuantifiedBasicChunk) bool {
			chunkInfo, ok := singletonInfo(ch).Unpack()
			if !ok {
				return false
			}
			cSingletonArguments, cCond := chunkInfo.F1, chunkInfo.F2
			equalityTerm := AndObj.Apply2(rt.Map1(rt.Zip(singletonArguments, cSingletonArguments), func(p rt.Tuple2[Term, Term]) Term {
				return p.F1.EqEqEq(p.F2)
			}))
			// The conditions of two chunks with the same receivers can differ if they originate from separate branches
			// that were joined. In such cases, additional conjuncts might have been added to the conditions.
			// Hence, we need to compare the conditions for equality in addition to verifying that the receivers match.
			equalityCond := AndObj.Apply(Term_Replace2(cond, rt.Up[Term](chunk.QuantifiedVars()), singletonArguments),
				Term_Replace2(cCond, rt.Up[Term](ch.QuantifiedVars()), cSingletonArguments))
			result := v.Decider().Check(AndObj.Apply(equalityCond, equalityTerm), VerifierObj.Config().CheckTimeout().Apply(), analysisInfos)
			if result {
				learnEquality(equalityTerm)
			}
			return result
		}))
	}

	receiverTerms, quantVars, cond := left.F1, left.F2, left.F3
	quantVarTerms := rt.Up[Term](quantVars)
	return rt.UpOption[QuantifiedChunk](rt.Find(quantifiedChunksWithIdOf(chunks, chunk), func(ch QuantifiedBasicChunk) bool {
		chunkInfo, ok := quantifiedInfo(ch).Unpack()
		if !ok {
			return false
		}
		cInvertibles, cQvars, cCond := chunkInfo.F1, chunkInfo.F2, chunkInfo.F3
		return rt.Forall(rt.Zip(receiverTerms, cInvertibles), func(p rt.Tuple2[Term, Term]) bool {
			if !quantifiedChunkSameSorts(cQvars, quantVars) {
				return false
			}
			cQvarTerms := rt.Up[Term](cQvars)
			condReplaced := Term_Replace2(cCond, cQvarTerms, quantVarTerms)
			secondReplaced := Term_Replace2(p.F2, cQvarTerms, quantVarTerms)
			equalityTerm := SimplifyingForall.Apply(quantVars, AndObj.Apply2([]Term{p.F1.EqEqEq(secondReplaced), cond.EqEqEq(condReplaced)}), []*Trigger{})
			result := v.Decider().Check(equalityTerm, VerifierObj.Config().CheckTimeout().Apply(), analysisInfos)
			if result {
				learnEquality(equalityTerm)
			}
			return result
		})
	}))
}

// quantifiedChunkSameSorts is
// `xs.length == ys.length && xs.zip(ys).forall(vars => vars._1.sort == vars._2.sort)`.
func quantifiedChunkSameSorts(xs []*Var, ys []*Var) bool {
	return len(xs) == len(ys) && rt.Forall(rt.Zip(xs, ys), func(vars rt.Tuple2[*Var, *Var]) bool {
		return rt.Equal(vars.F1.Sort(), vars.F2.Sort())
	})
}

// CombineFieldSnapshotMaps is quantifiedChunkSupporter.combineFieldSnapshotMaps.
// Based on StateConsolidator#combineSnapshots
func (q *QuantifiedChunkSupporterT) CombineFieldSnapshotMaps(fr FunctionRecorder, field string, fqvars []*Var, t1 Term, t2 Term, p1 Term, p2 Term, v Verifier) (FunctionRecorder, Term, Term) {
	lookupT1 := LookupObj.Apply(rt.T3[string, Term, Term](field, t1, Predef.Qr()))
	lookupT2 := LookupObj.Apply(rt.T3[string, Term, Term](field, t2, Predef.Qr()))
	b1, b2 := Perms.IsPositive(p1), Perms.IsPositive(p2)
	b1True, b2True := rt.Equal(b1, TrueObj), rt.Equal(b2, TrueObj)

	var fr2 FunctionRecorder
	var sm, smDef Term
	var triggers []*Trigger
	switch {
	// If we statically know that both permission values are positive we can forego the quantifier
	case b1True && b2True:
		return fr, t1, t1.EqEqEq(t2)
	case b1True:
		fr2, sm = fr, t1
		smDef = ImpliesObj.Apply(rt.T2[Term, Term](b2, lookupT1.EqEqEq(lookupT2)))
		triggers = []*Trigger{TriggerObj.Apply2(lookupT1), TriggerObj.Apply2(lookupT2)}
	case b2True:
		fr2, sm = fr, t2
		smDef = ImpliesObj.Apply(rt.T2[Term, Term](b1, lookupT2.EqEqEq(lookupT1)))
		triggers = []*Trigger{TriggerObj.Apply2(lookupT2), TriggerObj.Apply2(lookupT1)}
	default:
		/*
		 * Since it is not definitely known whether p1 and p2 are positive,
		 * we have to introduce a fresh snapshot. Note that it is not sound
		 * to use t1 or t2 and constrain it.
		 */
		t3 := v.Decider().AppliedFresh("ms", t1.Sort(), rt.Up[Term](fqvars))
		lookupT3 := LookupObj.Apply(rt.T3[string, Term, Term](field, t3, Predef.Qr()))
		smDef = AndObj.Apply(
			ImpliesObj.Apply(rt.T2[Term, Term](b1, lookupT3.EqEqEq(lookupT1))),
			ImpliesObj.Apply(rt.T2[Term, Term](b2, lookupT3.EqEqEq(lookupT2))))
		triggers = []*Trigger{TriggerObj.Apply2(lookupT1), TriggerObj.Apply2(lookupT2), TriggerObj.Apply2(lookupT3)}
		fr2 = fr.RecordPathSymbol(t3.Applicable().(Function)).RecordConstraint(Forall.Apply4(Predef.Qr(), smDef, triggers))
		sm = t3
	}

	return fr2, sm, Forall.Apply4(Predef.Qr(), smDef, triggers)
}

// CombinePredicateSnapshotMaps is quantifiedChunkSupporter.combinePredicateSnapshotMaps.
// Based on StateConsolidator#combineSnapshots
func (q *QuantifiedChunkSupporterT) CombinePredicateSnapshotMaps(fr FunctionRecorder, predicate string, qVars []*Var, fqvars []*Var, t1 Term, t2 Term, p1 Term, p2 Term, v Verifier) (FunctionRecorder, Term, Term) {
	lookupT1 := PredicateLookupObj.Apply(rt.T3[string, Term, []Term](predicate, t1, rt.Up[Term](qVars)))
	lookupT2 := PredicateLookupObj.Apply(rt.T3[string, Term, []Term](predicate, t2, rt.Up[Term](qVars)))
	b1, b2 := Perms.IsPositive(p1), Perms.IsPositive(p2)
	b1True, b2True := rt.Equal(b1, TrueObj), rt.Equal(b2, TrueObj)

	var fr2 FunctionRecorder
	var sm, smDef Term
	var triggers []*Trigger
	switch {
	// If we statically know that both permission values are positive we can forego the quantifier
	case b1True && b2True:
		return fr, t1, t1.EqEqEq(t2)
	case b1True:
		fr2, sm = fr, t1
		smDef = ImpliesObj.Apply(rt.T2[Term, Term](b2, lookupT1.EqEqEq(lookupT2)))
		triggers = []*Trigger{TriggerObj.Apply2(lookupT1), TriggerObj.Apply2(lookupT2)}
	case b2True:
		fr2, sm = fr, t2
		smDef = ImpliesObj.Apply(rt.T2[Term, Term](b1, lookupT2.EqEqEq(lookupT1)))
		triggers = []*Trigger{TriggerObj.Apply2(lookupT2), TriggerObj.Apply2(lookupT1)}
	default:
		/*
		 * Since it is not definitely known whether p1 and p2 are positive,
		 * we have to introduce a fresh snapshot. Note that it is not sound
		 * to use t1 or t2 and constrain it.
		 */
		t3 := v.Decider().AppliedFresh("ms", t1.Sort(), rt.Up[Term](fqvars))
		lookupT3 := PredicateLookupObj.Apply(rt.T3[string, Term, []Term](predicate, t3, rt.Up[Term](qVars)))
		smDef = AndObj.Apply(
			ImpliesObj.Apply(rt.T2[Term, Term](b1, lookupT3.EqEqEq(lookupT1))),
			ImpliesObj.Apply(rt.T2[Term, Term](b2, lookupT3.EqEqEq(lookupT2))))
		triggers = []*Trigger{TriggerObj.Apply2(lookupT1), TriggerObj.Apply2(lookupT2), TriggerObj.Apply2(lookupT3)}
		fr2 = fr.RecordPathSymbol(t3.Applicable().(Function)).RecordConstraint(Forall.Apply10(qVars, smDef, triggers))
		sm = t3
	}

	return fr2, sm, Forall.Apply10(qVars, smDef, triggers)
}

// QpAppChunkOrderHeuristics is quantifiedChunkSupporter.qpAppChunkOrderHeuristics.
func (q *QuantifiedChunkSupporterT) QpAppChunkOrderHeuristics(receiverTerms []Term, quantVars []*Var, hints []Term, v Verifier, analysisInfos AnalysisInfos) func([]QuantifiedBasicChunk) []QuantifiedBasicChunk {
	// Heuristics that looks for quantified chunks that have the same shape (as in, the same number and types of
	// quantified variables) and identical receiver terms.
	// E.g., if the QP we're looking to find or remove has a quantified variable i: Int and receiver term f(a, i), and
	// an existing chunk with quantified variable x has receiver term f(g(), x), where a == g(), then that chunk
	// would be selected first.
	// If no such chunk exists, the standard hint based heuristics are used.
	fallback := q.HintBasedChunkOrderHeuristic(hints)
	return func(chunks []QuantifiedBasicChunk) []QuantifiedBasicChunk {
		matches, others := rt.Partition(chunks, func(c QuantifiedBasicChunk) bool {
			// We extract the receiver terms, i.e., the invertibles
			var invs []*InverseFunctions
			switch qc := c.(type) {
			case *QuantifiedFieldChunk:
				invs = qc.Invs()
			case *QuantifiedPredicateChunk:
				invs = qc.Invs()
			case *QuantifiedMagicWandChunk:
				invs = qc.Invs()
			}
			if len(invs) == 0 {
				return false
			}
			cInvertibles := []Term{}
			cQvars := []*Var{}
			for _, inv := range invs {
				cInvertibles = append(cInvertibles, inv.Invertibles()...)
				cQvars = append(cQvars, inv.QvarsToInverses().Keys()...)
			}
			return rt.Forall(rt.Zip(receiverTerms, cInvertibles), func(p rt.Tuple2[Term, Term]) bool {
				if !quantifiedChunkSameSorts(cQvars, quantVars) {
					return false
				}
				secondReplaced := Term_Replace2(p.F2, rt.Up[Term](cQvars), rt.Up[Term](quantVars))
				return v.Decider().Check(SimplifyingForall.Apply(quantVars, p.F1.EqEqEq(secondReplaced), []*Trigger{}), VerifierObj.Config().CheckTimeout().Apply(), analysisInfos)
			})
		})
		if len(matches) != 0 {
			return rt.Concat(matches, fallback(others))
		}
		return fallback(chunks)
	}
}

// SingleReceiverChunkOrderHeuristic is quantifiedChunkSupporter.singleReceiverChunkOrderHeuristic.
func (q *QuantifiedChunkSupporterT) SingleReceiverChunkOrderHeuristic(receiver []Term, hints []Term, v Verifier, analysisInfos AnalysisInfos) func([]QuantifiedBasicChunk) []QuantifiedBasicChunk {
	// Heuristic that emulates greedy Silicon behavior for consuming single-receiver permissions.
	// First:  Find singleton chunks that have the same receiver syntactically.
	//         If so, consider those first, then all others.
	// Second: If nothing matches syntactically, try to find a chunk that matches the receiver using the decider.
	//         If that's the case, consider that chunk first, then all others.
	// Third:  As a fallback, use the standard hint based heuristics.
	fallback := q.HintBasedChunkOrderHeuristic(hints)

	return func(chunks []QuantifiedBasicChunk) []QuantifiedBasicChunk {
		syntacticMatches, others := rt.Partition(chunks, func(c QuantifiedBasicChunk) bool {
			return c.SingletonArguments().Contains(receiver)
		})
		if len(syntacticMatches) != 0 {
			return rt.Concat(syntacticMatches, others)
		}
		greedyMatch := rt.Find(chunks, func(c QuantifiedBasicChunk) bool {
			args, ok := c.SingletonArguments().Unpack()
			if !ok || len(args) != len(receiver) {
				return false
			}
			return rt.Forall(rt.Zip(args, receiver), func(ts rt.Tuple2[Term, Term]) bool {
				return v.Decider().Check(ts.F1.EqEqEq(ts.F2), VerifierObj.Config().CheckTimeout().Apply(), analysisInfos)
			})
		}).ToSeq()
		if len(greedyMatch) != 0 {
			return rt.Concat(greedyMatch, rt.Diff(chunks, greedyMatch))
		}
		// It doesn't seem to be any of the singletons. Use the fallback on the non-singletons.
		qpChunks, singletons := rt.Partition(chunks, func(c QuantifiedBasicChunk) bool { return c.SingletonArguments().IsEmpty() })
		return rt.Concat(fallback(qpChunks), singletons)
	}
}

// ExtractHints is quantifiedChunkSupporter.extractHints.
func (q *QuantifiedChunkSupporterT) ExtractHints(cond rt.Option[Term], arguments []Term) []Term {
	hints := rt.Collect(arguments, func(a Term) (Term, bool) {
		switch t := a.(type) {
		case *SeqAt:
			return t.P0(), true
		case *MapLookup:
			return t.Base(), true
		case *App:
			return NewAppHint(t.Applicable()), true
		}
		return nil, false
	})

	if len(hints) != 0 {
		return hints
	}

	// TODO: Take all seq/set/fun inside cond, not only those on the top level
	hints = cond.FlatMap(func(c Term) rt.Option[Term] {
		return Term_Find[Term](c, func(n Term) (Term, bool) {
			switch t := n.(type) {
			case *SeqIn:
				return t.P0(), true
			case *SeqInTrigger:
				return t.P0(), true
			case *SetIn:
				return t.P1(), true
				// TODO: Add a case for function applications
			}
			return nil, false
		})
	}).ToSeq()

	return hints
}
