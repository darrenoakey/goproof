// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/Utils.scala

package silicon

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// UtilsPkgT: package object utils
type UtilsPkgT struct{ _ byte }

var UtilsPkg = &UtilsPkgT{}

// FreshSnap: def freshSnap: (Sort, Verifier) => Var
//
// The result type is Term, because Go function types are not covariant and the method value is
// passed where a func(Sort, Verifier) Term is expected. The result is always a *Var.
func (*UtilsPkgT) FreshSnap(sort_ Sort, v Verifier) Term {
	ptype := rt.None[silver.PType]()
	if VerifierObj.Config().EnableDebugging().Apply() {
		ptype = rt.Some[silver.PType](silver.NewPUnknown())
	}
	return v.Decider().Fresh3(sort_, ptype)
}

// ToSf: def toSf(t: Term): (Sort, Verifier) => Term
func (*UtilsPkgT) ToSf(t Term) func(Sort, Verifier) Term {
	return func(sort_ Sort, _ Verifier) Term { return t.Convert(sort_) }
}

// MapReduceLeft: def mapReduceLeft[E](it: Iterable[E], f: E => E, op: (E, E) => E, unit: E): E
func (*UtilsPkgT) MapReduceLeft[E any](it []E, f func(E) E, op func(E, E) E, unit E) E {
	if len(it) == 0 {
		return unit
	}
	return rt.ReduceLeft(rt.Map1(it, f), func(t1 E, t2 E) E { return op(t1, t2) })
}

// ConflictFreeUnion: def conflictFreeUnion[K, V](m1: Map[K, V], m2: Map[K, V]): (Map[K, V], Map[K, (V, V)])
func (*UtilsPkgT) ConflictFreeUnion[K, V any](m1 rt.Map[K, V], m2 rt.Map[K, V]) (rt.Map[K, V], rt.Map[K, rt.Tuple2[V, V]]) {
	union := rt.EmptyMap[K, V]()
	conflicts := rt.EmptyMap[K, rt.Tuple2[V, V]]()

	m1.Foreach(func(k1 K, v1 V) {
		v2, ok := m2.Lookup(k1)
		if !ok || rt.Equal(v2, v1) {
			union = union.Updated(k1, v1)
		} else {
			conflicts = conflicts.Updated(k1, rt.T2(v1, v2))
		}
	})

	return union, conflicts
}

// Append: def append[K1, E1, C1 <: Iterable[E1], K2 <: K1, E2 <: E1, C2 <: C1]
// (m1: Map[K1, C1], m2: Map[K2, C2], app: (C1, C2) => C1)
//
// Go has neither covariance nor lower bounds, hence K2 = K1 and C2 = C1.
func (*UtilsPkgT) Append[K1, C1 any](m1 rt.Map[K1, C1], m2 rt.Map[K1, C1], app func(C1, C1) C1) rt.Map[K1, C1] {
	return rt.FoldLeft(m2.Entries(), m1, func(m1Acc rt.Map[K1, C1], kv rt.Tuple2[K1, C1]) rt.Map[K1, C1] {
		k2, c2 := kv.F1, kv.F2
		c3 := c2
		if c1, ok := m1Acc.Lookup(k2); ok {
			c3 = app(c1, c2)
		}
		return m1Acc.Updated(k2, c3)
	})
}

// Counter: class Counter(firstValue: Int = 0) extends StatefulComponent with Cloneable
/* NOT thread-safe */
type Counter struct {
 sourceCounter *sourceCounterOwner
	firstValue int
	nextValue  int
}

func NewCounter(firstValue int) *Counter {
	return &Counter{firstValue: firstValue, nextValue: firstValue}
}

// Next: def next()
func (x *Counter) Next() int {
 if x.sourceCounter!=nil{n,k:=sourceCounterNext(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Counter.next unavailable"})};return int(n)}
	n := x.nextValue
	x.nextValue = x.nextValue + 1

	return n
}

/* Lifetime */

func (x *Counter) Start() {if x.sourceCounter!=nil{x.requireSourceCounter()}}
func (x *Counter) Stop()  {if x.sourceCounter!=nil{x.requireSourceCounter()}}

func (x *Counter) Reset() {
 if x.sourceCounter!=nil{if !sourceCounterReset(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Counter.reset unavailable"})};return}
	x.nextValue = x.firstValue
}

// Clone: override def clone(): Counter
func (x *Counter) Clone() *Counter {
 if x.sourceCounter!=nil{v,k:=sourceCounterClone(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Counter.clone unavailable"})};return v}
	clonedCounter := NewCounter(x.firstValue)
	clonedCounter.nextValue = x.nextValue

	return clonedCounter
}

// NoOpStatefulComponent: class NoOpStatefulComponent extends StatefulComponent
/* A base implementation of start/reset/stop is required by the
 * DefaultElementVerifier, Scala will (rightfully) complain otherwise.
 */
type NoOpStatefulComponent interface {
	silver.StatefulComponent
	Is_NoOpStatefulComponent()
}

// NoOpStatefulComponentBase holds the behaviour of NoOpStatefulComponent.
type NoOpStatefulComponentBase struct{ rt.SelfHolder }

func (*NoOpStatefulComponentBase) Is_NoOpStatefulComponent() {}
func (*NoOpStatefulComponentBase) Start()                    {}
func (*NoOpStatefulComponentBase) Reset()                    {}
func (*NoOpStatefulComponentBase) Stop()                     {}

// NoOpStatefulComponentImpl is the class NoOpStatefulComponent itself.
type NoOpStatefulComponentImpl struct{ NoOpStatefulComponentBase }

func NewNoOpStatefulComponent() NoOpStatefulComponent {
	x := &NoOpStatefulComponentImpl{}
	x.InitSelf(x)
	return x
}

// MustBeReinitializedAfterReset: trait MustBeReinitializedAfterReset { this: StatefulComponent => }
type MustBeReinitializedAfterReset interface {
	silver.StatefulComponent
	Is_MustBeReinitializedAfterReset()
}

// NotNothingObjT: object notNothing
/* Used version from https://github.com/gatling/gatling/blob/master/gatling-commons/src/main/scala/io/gatling/commons/NotNothing.scala.
 * For alternatives, see e.g. http://www.tikalk.com/java/blog/avoiding-nothing
 * and https://riptutorial.com/scala/example/21134/preventing-inferring-nothing
 */
type NotNothingObjT struct{ _ byte }

var NotNothingObj = &NotNothingObjT{}

// NotNothing: trait NotNothing[T]
//
// implicitNotFound: "Type Nothing was provided for type argument ${T}, but is not allowed. If the argument was
// inferred, try providing it explicitly."
type NotNothing[T any] interface {
	Is_NotNothing()
}

type notNothingEvidence struct{ _ byte }

func (*notNothingEvidence) Is_NotNothing() {}

// NotNothing_NotNothingObjT: object NotNothing
type NotNothing_NotNothingObjT struct {
	evidence_ NotNothing[any]
}

var NotNothing_NotNothingObj = &NotNothing_NotNothingObjT{evidence_: &notNothingEvidence{}}

// evidence: private val Evidence: NotNothing[Any]
func (x *NotNothing_NotNothingObjT) evidence() NotNothing[any] { return x.evidence_ }

// NotNothingEv: implicit def notNothingEv[T](implicit n: T =:= T): NotNothing[T]
//
// The evidence n of T =:= T is the identity function on T.
func (x *NotNothing_NotNothingObjT) NotNothingEv[T any](n func(T) T) NotNothing[T] {
	return x.evidence().(NotNothing[T])
}

// AstT: object ast
type AstT struct{ _ byte }

var Ast = &AstT{}

// BigAnd: def BigAnd(it: Iterable[Exp], f: Exp => Exp = e => e, emptyPos: Position = NoPosition)
//
// Use with care! In particular, be sure you know the effect of `BigAnd` on
// snapshot recording before you e.g. `consume(..., BigAnd(some_preconditions), ...)`.
// Consider using `consumes(..., some_preconditions, ...)` instead.
//
// All callers rely on the defaults of f and emptyPos; BigAndWith takes them explicitly.
func (a *AstT) BigAnd(it []silver.Exp) silver.Exp {
	return a.BigAndWith(it, func(e silver.Exp) silver.Exp { return e }, silver.NoPosition)
}

// BigAndWith is BigAnd with explicit arguments for f and emptyPos.
func (*AstT) BigAndWith(it []silver.Exp, f func(silver.Exp) silver.Exp, emptyPos silver.Position) silver.Exp {
	return UtilsPkg.MapReduceLeft(it,
		f,
		func(e0 silver.Exp, e1 silver.Exp) silver.Exp {
			return silver.NewAnd(e0, e1, e0.Pos(), e0.Info(), silver.NoTrafos)
		},
		silver.Exp(silver.NewTrueLit(emptyPos, silver.NoInfo, silver.NoTrafos)))
}

// BigOr: def BigOr(it: Iterable[Exp], f: Exp => Exp = e => e, emptyPos: Position = NoPosition)
//
// Like BigAnd, this form supplies the defaults; BigOrWith takes f and emptyPos explicitly.
func (a *AstT) BigOr(it []silver.Exp) silver.Exp {
	return a.BigOrWith(it, func(e silver.Exp) silver.Exp { return e }, silver.NoPosition)
}

// BigOrWith is BigOr with explicit arguments for f and emptyPos.
func (*AstT) BigOrWith(it []silver.Exp, f func(silver.Exp) silver.Exp, emptyPos silver.Position) silver.Exp {
	return UtilsPkg.MapReduceLeft(it,
		f,
		func(e0 silver.Exp, e1 silver.Exp) silver.Exp {
			return silver.NewOr(e0, e1, e0.Pos(), e0.Info(), silver.NoTrafos)
		},
		silver.Exp(silver.NewFalseLit(emptyPos, silver.NoInfo, silver.NoTrafos)))
}

// RemoveKnownToBeTrueExp: def removeKnownToBeTrueExp(exps: List[Exp], terms: List[Term]): List[Exp]
func (*AstT) RemoveKnownToBeTrueExp(exps []silver.Exp, terms []Term) []silver.Exp {
	return rt.Map1(
		rt.Filter(rt.Zip(exps, terms), func(t rt.Tuple2[silver.Exp, Term]) bool { return !rt.Equal(t.F2, TrueObj) }),
		func(e rt.Tuple2[silver.Exp, Term]) silver.Exp { return e.F1 })
}

// SimplifyVariableName: def simplifyVariableName(str: String): String
func (*AstT) SimplifyVariableName(str string) string {
	// As upstream, a name without "@" (index -1) fails with an out-of-bounds error.
	return str[0:strings.LastIndex(str, "@")]
}

// ReplaceVarsInExp: def replaceVarsInExp(e: Exp, varNames: Seq[String], replacements: Seq[Exp]): Exp
func (*AstT) ReplaceVarsInExp(e silver.Exp, varNames []string, replacements []silver.Exp) silver.Exp {
	return silver.Sanitizer.ReplaceFreeVariablesInExpression(e, rt.MapOf(rt.Zip(varNames, replacements)...), rt.SetOf[string]())
}

// ExtractPTypeFromStmt: def extractPTypeFromStmt(stmt: Stmt): PType
func (*AstT) ExtractPTypeFromStmt(stmt silver.Stmt) silver.PType {
	if info, ok := silver.Info_GetUniqueInfo[*silver.SourcePNodeInfo](stmt.Info()).Unpack(); ok {
		sourceNode := info.SourcePNode()
		switch decl := sourceNode.(type) {
		case silver.PUnnamedTypedDeclaration:
			return decl.Typ()
		default:
			return silver.NewPUnknown()
		}
	}
	return silver.NewPUnknown()
}

// ExtractPTypeFromExp: def extractPTypeFromExp(exp: Exp): PType
func (*AstT) ExtractPTypeFromExp(exp silver.Exp) silver.PType {
	if info, ok := silver.Info_GetUniqueInfo[*silver.SourcePNodeInfo](exp.Info()).Unpack(); ok {
		sourceNode := info.SourcePNode()
		switch n := sourceNode.(type) {
		case silver.PExp:
			return n.Typ()
		case silver.PUnnamedTypedDeclaration:
			return n.Typ()
		default:
			return silver.NewPUnknown()
		}
	}
	return silver.NewPUnknown()
}

// BuildMinExp: def buildMinExp(exps: Seq[Exp], typ: Type): Exp
func (a *AstT) BuildMinExp(exps []silver.Exp, typ silver.Type) silver.Exp {
	switch {
	case len(exps) == 1:
		return exps[0]
	case len(exps) == 2:
		e0, e1 := exps[0], exps[1]
		return silver.NewDebugPermMin(e0, e1, e0.Pos(), e0.Info(), silver.NoTrafos)
	case len(exps) > 2:
		head := exps[0]
		return silver.NewDebugPermMin(head, a.BuildMinExp(rt.Tail(exps), typ), head.Pos(), head.Info(), silver.NoTrafos)
	}
	panic(rt.NewMatchError(exps))
}

// BuildQuantExp: def buildQuantExp(quantifier: Quantifier, vars: Seq[LocalVarDecl], eBody: Exp, eTrigger: Seq[Trigger]): Exp
func (*AstT) BuildQuantExp(quantifier Quantifier, vars []*silver.LocalVarDecl, eBody silver.Exp, eTrigger []*silver.Trigger) silver.Exp {
	switch quantifier.(type) {
	case *ForallT:
		return silver.NewForall(vars, eTrigger, eBody, eBody.Pos(), eBody.Info(), eBody.ErrT())
	case *ExistsT:
		return silver.NewExists(vars, eTrigger, eBody, eBody.Pos(), eBody.Info(), eBody.ErrT())
	}
	panic(rt.NewMatchError(quantifier))
}

// RewriteRangeContains: def rewriteRangeContains(program: Program): Program
//
// Note: be aware of Silver issue #95!
func (*AstT) RewriteRangeContains(program *silver.Program) *silver.Program {
	return rt.As[*silver.Program](program.Transform(func(n silver.Node) (silver.Node, bool) {
		if e, ok := n.(*silver.SeqContains); ok {
			x := e.Elem()
			if r, ok := e.S().(*silver.RangeSeq); ok {
				a, b := r.Low(), r.High()
				return silver.NewAnd(
					silver.NewLeCmp(a, x, e.Pos(), silver.NoInfo, silver.NoTrafos),
					silver.NewLtCmp(x, b, e.Pos(), silver.NoInfo, silver.NoTrafos),
					e.Pos(), silver.NoInfo, silver.NoTrafos), true
			}
		}
		return nil, false
	}, silver.Traverse.TopDown()))
}

// AutoTrigger: def autoTrigger[T <: QuantifiedExp](q: T, withAutoTrigger: T): T
//
// Aims to compute triggers for the given quantifier `forall` by successively trying
// different strategies.
//
// Attention: This method is *not* thread-safe, because it uses
// [[silver.ast.utility.Triggers.TriggerGeneration]] , which is itself not thread-safe.
//
// @param q The quantifier to compute triggers for.
// @param withAutoTrigger TODO: Why is this argument needed? Why not use q.autoTrigger instead?
// @return A quantifier that is equal to the input quantifier, except potentially for triggers.
func (*AstT) AutoTrigger[T silver.QuantifiedExp](q T, withAutoTrigger T) T {
	var triggers []*silver.Trigger
	switch e := any(withAutoTrigger).(type) {
	case *silver.Forall:
		triggers = e.Triggers()
	case *silver.Exists:
		triggers = e.Triggers()
	default:
		panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected expression %s", rt.Str(q))))
	}

	var autoTriggeredForall silver.QuantifiedExp
	if len(triggers) != 0 {
		/* Standard trigger generation code succeeded */
		autoTriggeredForall = withAutoTrigger
	} else {
		/* Standard trigger generation code failed.
		 * Let's try generating (certain) invalid triggers, which will then be rewritten
		 */
		optTriggerSet := silver.Expressions.GenerateTriggerSet(q, silver.TriggerGenerationWithAddAndSubtract)

		var advancedTriggerForall silver.QuantifiedExp
		if ts, ok := optTriggerSet.Unpack(); ok {
			variables, triggerSets := ts.F1, ts.F2
			/* Invalid triggers could be generated, now try to rewrite them */
			var intermediateQ silver.QuantifiedExp
			switch any(q).(type) {
			case *silver.Forall:
				intermediateQ = silver.NewForall(variables, nil, q.Exp(), q.Pos(), q.Info(), silver.NoTrafos)
			case *silver.Exists:
				intermediateQ = silver.NewExists(variables, nil, q.Exp(), q.Pos(), q.Info(), silver.NoTrafos)
			default:
				panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected expression %s", rt.Str(q))))
			}
			advancedTriggerForall = silver.AxiomRewriter.Rewrite(intermediateQ, triggerSets).GetOrElse(func() silver.QuantifiedExp { return q })
		} else {
			/* Invalid triggers could not be generated -> give up */
			advancedTriggerForall = q
		}

		autoTriggeredForall = advancedTriggerForall
	}

	return rt.As[T](autoTriggeredForall)
}

// SourceLine: def sourceLine(node: Node with Positioned): String
func (*AstT) SourceLine(node interface {
	silver.Node
	silver.Positioned
}) string {
	if pos, ok := node.Pos().(silver.HasLineColumn); ok {
		return fmt.Sprintf("%d", pos.Line())
	}
	return rt.Str(node.Pos())
}

// SourceLineColumn: def sourceLineColumn(node: Node with Positioned): String
func (*AstT) SourceLineColumn(node interface {
	silver.Node
	silver.Positioned
}) string {
	if pos, ok := node.Pos().(silver.HasLineColumn); ok {
		return fmt.Sprintf("%d:%d", pos.Line(), pos.Column())
	}
	return rt.Str(node.Pos())
}

// FlattenOperator: def flattenOperator(e: Exp, getArgs: PartialFunction[Exp, Seq[Exp]]): Seq[Exp]
//
// Flattens an Exp into a list of subexpressions
// getArgs controls which kinds of expression are flattened
func (a *AstT) FlattenOperator(e silver.Exp, getArgs rt.PF[silver.Exp, []silver.Exp]) []silver.Exp {
	if args, ok := getArgs(e); ok {
		return rt.FlatMap(args, func(arg silver.Exp) []silver.Exp { return a.FlattenOperator(arg, getArgs) })
	}
	return []silver.Exp{e}
}

// ToUnambiguousShortString: def toUnambiguousShortString(resource: Resource): String
func (a *AstT) ToUnambiguousShortString(resource silver.Resource) string {
	switch r := resource.(type) {
	case silver.Location:
		return r.Name()
	case *silver.MagicWand:
		return rt.Str(r)
	case *silver.MagicWandOpT:
		return fmt.Sprintf("%s@%s", silver.MagicWandOp.Op(), a.SourceLineColumn(r))
	}
	panic(rt.NewMatchError(resource))
}

// ViperEmbedding: case class ViperEmbedding(embeddedSort: Sort) extends ExtensionType
//
// An embedding of a Silicon type in Viper's type system.
// The embedded sort must be concrete (ground), i.e. free of type variables.
type ViperEmbedding struct {
 sourceEmbedded *sourceViperEmbeddingOwner
	silver.ExtensionTypeBase
	embeddedSort Sort
}

func NewViperEmbedding(embeddedSort Sort) *ViperEmbedding {
 if sourceSortMarked(embeddedSort){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source ViperEmbedding native constructor held"})}
	x := &ViperEmbedding{embeddedSort: embeddedSort}
	x.InitSelf(x)
	return x
}

func (*ViperEmbedding) Is_ViperEmbedding() {}

// EmbeddedSort is the constructor parameter embeddedSort.
func (x *ViperEmbedding) EmbeddedSort() Sort { if x.sourceEmbedded!=nil&&!sourceViperEmbeddingKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source ViperEmbedding sort"})};return x.embeddedSort }

func (x *ViperEmbedding) Substitute(typVarsMap rt.Map[*silver.TypeVar, silver.Type]) silver.Type {
	if x.sourceEmbedded!=nil&&!sourceViperEmbeddingKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source ViperEmbedding substitute"})};return x
}
func (x *ViperEmbedding) IsConcrete() bool { if x.sourceEmbedded!=nil&&!sourceViperEmbeddingKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source ViperEmbedding concrete"})};return true }
func (x *ViperEmbedding) String() string {
 if x.sourceEmbedded!=nil{v,k:=sourceViperEmbeddingString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source ViperEmbedding String"})};return v}
	return fmt.Sprintf("ViperEmbedding(sorts.%s)", rt.Str(x.embeddedSort))
}
func (*ViperEmbedding) ProductPrefix() string    { return "ViperEmbedding" }
func (x *ViperEmbedding) ProductElements() []any { if x.sourceEmbedded!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source ViperEmbedding native product held"})};return []any{x.embeddedSort} }
func (x *ViperEmbedding) ConstructFrom(args []any) any {
 if x.sourceEmbedded!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source ViperEmbedding native copy held"})}
	return NewViperEmbedding(rt.As[Sort](args[0]))
}

// ConsistencyT: object consistency
//
// type ErrorNode = Node with Positioned with TransformableErrors is silver.ErrorNode.
type ConsistencyT struct{ _ byte }

var Consistency = &ConsistencyT{}

// Check: def check(program: Program)
func (c *ConsistencyT) Check(program *silver.Program) []silver.VerificationError {
	return rt.Concat(
		c.CheckPermissions(program),
		c.CheckInhaleExhaleAssertions(program))
}

// CreateUnsupportedPermissionExpressionError: def createUnsupportedPermissionExpressionError(offendingNode: errors.ErrorNode)
func (*ConsistencyT) CreateUnsupportedPermissionExpressionError(offendingNode silver.ErrorNode) *silver.Internal {
	message := fmt.Sprintf("Silicon doesn't support the permission expression %s.", rt.Str(offendingNode))

	return silver.NewInternal(offendingNode, silver.NewFeatureUnsupported(offendingNode, message), false)
}

// CheckPermissions: def checkPermissions(root: ErrorNode): Seq[VerificationError]
func (c *ConsistencyT) CheckPermissions(root silver.ErrorNode) []silver.VerificationError {
	return silver.Node_ReduceTree(root, func(n silver.Node, errors [][]silver.VerificationError) []silver.VerificationError {
		switch eps := n.(type) {
		case *silver.EpsilonPerm:
			return rt.Prepend[silver.VerificationError](c.CreateUnsupportedPermissionExpressionError(eps), rt.Flatten(errors))
		default:
			return rt.Flatten(errors)
		}
	})
}

// CreateUnsupportedInhaleExhaleAssertion: def createUnsupportedInhaleExhaleAssertion(offendingNode: InhaleExhaleExp)
func (*ConsistencyT) CreateUnsupportedInhaleExhaleAssertion(offendingNode *silver.InhaleExhaleExp) *silver.Internal {
	message := "Silicon currently doesn't support inhale-exhale assertions in certain " +
		"positions. See Silicon issue #271 for further details."

	return silver.NewInternal(offendingNode, silver.NewFeatureUnsupported(offendingNode, message), false)
}

// CheckInhaleExhaleAssertions: def checkInhaleExhaleAssertions(root: ErrorNode): Seq[VerificationError]
func (c *ConsistencyT) CheckInhaleExhaleAssertions(root silver.ErrorNode) []silver.VerificationError {
	collectInhaleExhaleAssertions := func(root silver.ErrorNode) []*silver.InhaleExhaleExp {
		return silver.Node_DeepCollect(root, func(n silver.Node) (*silver.InhaleExhaleExp, bool) {
			if ie, ok := n.(*silver.InhaleExhaleExp); ok && !ie.IsPure() {
				return ie, true
			}
			return nil, false
		})
	}
	createError := func(ie *silver.InhaleExhaleExp) silver.VerificationError {
		return c.CreateUnsupportedInhaleExhaleAssertion(ie)
	}

	return silver.Node_ReduceTree(root, func(n silver.Node, errors [][]silver.VerificationError) []silver.VerificationError {
		switch m := n.(type) {
		case *silver.Function:
			newErrs := rt.Map1(
				rt.FlatMap(m.Pres(), func(pre silver.Exp) []*silver.InhaleExhaleExp { return collectInhaleExhaleAssertions(pre) }),
				createError)
			return rt.Concat(newErrs, rt.Flatten(errors))
		case *silver.Predicate:
			if m.Body().NonEmpty() {
				newErrs := rt.Map1(collectInhaleExhaleAssertions(m.Body().Get()), createError)
				return rt.Concat(newErrs, rt.Flatten(errors))
			}
		}
		return rt.Flatten(errors)
	})
}

/* Unexpected nodes */

// CreateUnexpectedInhaleExhaleExpressionError: def createUnexpectedInhaleExhaleExpressionError(offendingNode: errors.ErrorNode)
func (*ConsistencyT) CreateUnexpectedInhaleExhaleExpressionError(offendingNode silver.ErrorNode) *silver.Internal {
	explanation :=
		"InhaleExhale-expressions should have been eliminated by calling expr.whenInhaling/Exhaling."

	stackTrace := rt.Up[any](rt.StackTraceOf(nil))

	return silver.NewInternal(offendingNode, silver.NewUnexpectedNode(offendingNode, explanation, stackTrace), false)
}

// CreateUnexpectedNodeDuringDomainTranslationError: def createUnexpectedNodeDuringDomainTranslationError(offendingNode: errors.ErrorNode)
func (*ConsistencyT) CreateUnexpectedNodeDuringDomainTranslationError(offendingNode silver.ErrorNode) *silver.Internal {
	explanation := "The expression should not occur in domain expressions."
	stackTrace := rt.Up[any](rt.StackTraceOf(nil))

	return silver.NewInternal(offendingNode, silver.NewUnexpectedNode(offendingNode, explanation, stackTrace), false)
}

// CreateUnexpectedNodeError: def createUnexpectedNodeError(offendingNode: errors.ErrorNode, explanation: String): Internal
func (*ConsistencyT) CreateUnexpectedNodeError(offendingNode silver.ErrorNode, explanation string) *silver.Internal {
	stackTrace := rt.Up[any](rt.StackTraceOf(nil))

	return silver.NewInternal(offendingNode, silver.NewUnexpectedNode(offendingNode, explanation, stackTrace), false)
}
