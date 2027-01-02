// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/reporting/DefaultErrorBackTranslator.scala
// (blob de06c01d5b51b267cf40b39f69720711c909ce11), complete file: the companion
// object (lines 22-124) and the class (lines 126-242).
//
// Translation notes.
//   - Every case of the pinned source is carried over in source order. Nothing is
//     stubbed and no fallback semantics are introduced: whatever the source leaves
//     untransformed stays untransformed here and falls through the orElse chain to
//     UncaughtError / UncaughtReason, exactly as Scala's getOrElse does.
//   - Scala PartialFunction[A, B] is func(A) (B, bool): the bool is isDefinedAt, the
//     value is apply. `pf.lift(x).getOrElse(d)` is `if v, ok := pf(x); ok { v } else { d }`.
//     This is the ErrorTransformer / ReasonTransformer shape declared in
//     back_translator.go.
//   - `l orElse r` is orElseError / orElseReason (l wins when defined).
//     `seq.foldRight(default) { case (l, r) => l orElse r }` is foldRightOrElse: the
//     head of the list is the outermost transformer, as in Scala.
//   - Scala pattern matching over sealed case classes is a Go type assertion /
//     switch on the concrete Silver struct pointers, reading their unexported
//     fields through the exported accessors (OffendingNode(), Reason(), Member(),
//     Seq(), Map(), Cached()). The Silver API is the flat package
//     gobra-direct/viper/silver (Silver 0fc31d20, verifier_verification_error.go and
//     the plugin error files).
//   - Go has no overloading: translateWithTransformer becomes
//     TranslateWithTransformerError / TranslateWithTransformerReason and the two
//     trait methods become TranslateError / TranslateReason (ErrorBackTranslator).
//
// Source, CertainSource, CertainSourceUnapply and CertainSynthesized are the extractors of
// Source.scala (source.go).
package reporting

import (
	silver "gobra-direct/viper/silver"
)

// =====================================================================
// object DefaultErrorBackTranslator
// =====================================================================

// TranslateWithTransformerError is
//   def translateWithTransformer(viperError: VerificationError, transformer: ErrorTransformer) =
//     transformer.lift.apply(viperError).getOrElse(UncaughtError(viperError))
// followed by `if (viperError.cached) gobraError.cached = true`.
func TranslateWithTransformerError(
	viperError silver.VerificationError,
	transformer ErrorTransformer,
) VerificationError {
	gobraError, ok := transformer(viperError)
	if !ok {
		gobraError = NewUncaughtError(viperError)
	}
	if viperError.Cached() {
		gobraError.SetCached(true)
	}
	return gobraError
}

// TranslateWithTransformerReason is
//   def translateWithTransformer(viperReason: ErrorReason, transformer: ReasonTransformer) =
//     transformer.lift.apply(viperReason).getOrElse(UncaughtReason(viperReason))
// The source propagates no cached flag for reasons; neither does this.
func TranslateWithTransformerReason(
	viperReason silver.ErrorReason,
	transformer ReasonTransformer,
) verificationErrorReason {
	if transformed, ok := transformer(viperReason); ok {
		return transformed
	}
	return NewUncaughtReason(viperReason)
}

// DefaultTranslate is def defaultTranslate(viperReason) =
// translateWithTransformer(viperReason, defaultReasonTransformer).
func DefaultTranslate(viperReason silver.ErrorReason) verificationErrorReason {
	return TranslateWithTransformerReason(viperReason, DefaultReasonTransformer)
}

// DefaultReasonTransformer is val defaultReasonTransformer: ReasonTransformer =
// defaultReasonTransformerAux.andThen(transformVerificationErrorReason).
var DefaultReasonTransformer ReasonTransformer = andThenReason(defaultReasonTransformerAux, transformVerificationErrorReason)

// andThenReason is PartialFunction.andThen: a defined result of first is fed to f.
func andThenReason(first ReasonTransformer, f func(verificationErrorReason) verificationErrorReason) ReasonTransformer {
	return func(r silver.ErrorReason) (verificationErrorReason, bool) {
		out, ok := first(r)
		if !ok {
			return nil, false
		}
		return f(out), true
	}
}

// defaultReasonTransformerAux is the first partial function of
// defaultReasonTransformer, case for case in source order. The cases the source
// leaves commented out (DummyReason, InternalReason, FeatureUnsupported,
// UnexpectedNode, VariantNotDecreasing, TerminationNoBound,
// CallingNonTerminatingFunction, NoDecClauseSpecified, EpsilonAsParam, ReceiverNull,
// DivisionByZero(offendingNode), InvalidPermMultiplication) are not transformed
// here either.
//
// Scala matches the two AssertionFalse cases in order: CertainSource first,
// then CertainSynthesized. CertainSource is total (orElse noInfo); the source
// order is kept even though the second extractor cannot match first.
func defaultReasonTransformerAux(r silver.ErrorReason) (verificationErrorReason, bool) {
	switch reason := r.(type) {
	case *silver.InsufficientPermission:
		return NewInsufficientPermissionError(CertainSource(reason.OffendingNode())), true
	case *silver.AssertionFalse:
		if info, ok := CertainSourceUnapply(reason.OffendingNode()).Unpack(); ok {
			return NewAssertionFalseError(info), true
		}
		if info, ok := CertainSynthesized(reason.OffendingNode()); ok {
			return NewSynthesizedAssertionFalseReason(info), true
		}
	case *silver.RefutationTrue:
		return NewRefutationTrueError(CertainSource(reason.OffendingNode())), true
	case *silver.SeqIndexExceedsLength:
		// Scala SeqIndexExceedsLength(CertainSource(node), CertainSource(index)):
		// the case class is (seq, offendingNode), so node = seq, index = offendingNode.
		return NewSeqIndexExceedsLengthError(CertainSource(reason.Seq()), CertainSource(reason.OffendingNode())), true
	case *silver.SeqIndexNegative:
		return NewSeqIndexNegativeError(CertainSource(reason.Seq()), CertainSource(reason.OffendingNode())), true
	case *silver.DivisionByZero:
		// DivisionByZero(info) => DivisionByZeroReason(CertainSource.unapply(info)):
		// the Option itself is the argument of DivisionByZeroReason(node: Option[Info]).
		return NewDivisionByZeroReason(CertainSourceUnapply(reason.OffendingNode())), true
	case *silver.MapKeyNotContained:
		return NewMapKeyNotContained(CertainSource(reason.Map()), CertainSource(reason.OffendingNode())), true
	case *silver.NegativePermission:
		return NewNegativePermissionReason(CertainSource(reason.OffendingNode())), true
	case *silver.MagicWandChunkNotFound:
		return NewMagicWandChunkNotFound(CertainSource(reason.OffendingNode())), true
	case *silver.QPAssertionNotInjective:
		return NewQPAssertionNotInjective(CertainSource(reason.OffendingNode())), true
	case *silver.LabelledStateNotReached:
		return NewLabelledStateNotReached(CertainSource(reason.OffendingNode())), true
	case *silver.TerminationConditionFalse:
		return NewTerminationConditionFalseError(CertainSource(reason.OffendingNode())), true
	case *silver.TupleConditionFalse:
		return NewTupleConditionFalseError(CertainSource(reason.OffendingNode())), true
	case *silver.TupleSimpleFalse:
		return NewTupleSimpleFalseError(CertainSource(reason.OffendingNode())), true
	case *silver.TupleDecreasesFalse:
		return NewTupleDecreasesFalseError(CertainSource(reason.OffendingNode())), true
	case *silver.TupleBoundedFalse:
		return NewTupleBoundedFalseError(CertainSource(reason.OffendingNode())), true
	case *silver.SIFGotoNotLowEvent:
		return NewSIFGotoNotLowEvent(CertainSource(reason.OffendingNode())), true
	}
	return nil, false
}

// transformVerificationErrorReason is
//   val transformVerificationErrorReason: VerificationErrorReason => VerificationErrorReason = {
//     case AssertionFalseError(info / OverflowCheckAnnotation)         => OverflowErrorReason(info)
//     case AssertionFalseError(info / ReceiverNotNilCheckAnnotation)  => InterfaceReceiverIsNilReason(info)
//     case x => x }
// `info / annotation` is Source.Verifier./.unapply: the info's origin is an
// AnnotatedOrigin and yields its annotation (UnapplyAnnotation in source.go).
func transformVerificationErrorReason(x verificationErrorReason) verificationErrorReason {
	af, ok := x.(*AssertionFalseError)
	if !ok {
		return x
	}
	_, annotation, annotated := af.Info().UnapplyAnnotation()
	if !annotated {
		return x
	}
	switch annotation.(type) {
	case OverflowCheckAnnotation, *OverflowCheckAnnotation:
		return NewOverflowErrorReason(af.Info())
	case ReceiverNotNilCheckAnnotation, *ReceiverNotNilCheckAnnotation:
		return NewInterfaceReceiverIsNilReason(af.Info())
	}
	return x
}

// =====================================================================
// class DefaultErrorBackTranslator(backtrack: BackTranslator.BackTrackInfo)
//   extends BackTranslator.ErrorBackTranslator
// =====================================================================

// DefaultErrorBackTranslator is the Scala class of the same name.
type DefaultErrorBackTranslator struct {
	defaultErrorTransformer ErrorTransformer
	errorTransformer         ErrorTransformer
	reasonTransformer        ReasonTransformer
}

// NewDefaultErrorBackTranslator is `new DefaultErrorBackTranslator(backtrack)`:
//   private val errorTransformer  = backtrack.errorT.foldRight(defaultErrorTransformer) { case (l, r) => l orElse r }
//   private val reasonTransformer = backtrack.reasonT.foldRight(DefaultErrorBackTranslator.defaultReasonTransformer) { case (l, r) => l orElse r }
func NewDefaultErrorBackTranslator(backtrack BackTrackInfo) *DefaultErrorBackTranslator {
	t := &DefaultErrorBackTranslator{}
	t.defaultErrorTransformer = t.defaultErrorTransformerValue()
	t.errorTransformer = foldRightOrElseError(backtrack.ErrorT, t.defaultErrorTransformer)
	t.reasonTransformer = foldRightOrElseReason(backtrack.ReasonT, DefaultReasonTransformer)
	return t
}

// defaultErrorTransformerValue is
//   protected val defaultErrorTransformer: ErrorTransformer = errorMapper.andThen(transformAnnotatedError)
// (same order as the cases are declared in VerificationError.scala; errors regarding
// wellformedness, termination, magic wands and heuristics are currently not transformed).
// errorMapper is a method of this class because each case calls the instance's
// translate(reason); the Scala val captures the same `this`.
func (t *DefaultErrorBackTranslator) defaultErrorTransformerValue() ErrorTransformer {
	return andThenError(t.errorMapper, transformAnnotatedError)
}

// andThenError is PartialFunction.andThen over errors.
func andThenError(first ErrorTransformer, f func(VerificationError) VerificationError) ErrorTransformer {
	return func(e silver.VerificationError) (VerificationError, bool) {
		out, ok := first(e)
		if !ok {
			return nil, false
		}
		return f(out), true
	}
}

// orElseError is PartialFunction.orElse: l when defined, otherwise r.
func orElseError(l, r ErrorTransformer) ErrorTransformer {
	return func(e silver.VerificationError) (VerificationError, bool) {
		if out, ok := l(e); ok {
			return out, true
		}
		return r(e)
	}
}

// orElseReason is PartialFunction.orElse over reasons.
func orElseReason(l, r ReasonTransformer) ReasonTransformer {
	return func(x silver.ErrorReason) (verificationErrorReason, bool) {
		if out, ok := l(x); ok {
			return out, true
		}
		return r(x)
	}
}

// foldRightOrElseError is seq.foldRight(default) { case (l, r) => l orElse r }.
func foldRightOrElseError(ts []ErrorTransformer, def ErrorTransformer) ErrorTransformer {
	acc := def
	for i := len(ts) - 1; i >= 0; i-- {
		acc = orElseError(ts[i], acc)
	}
	return acc
}

// foldRightOrElseReason is seq.foldRight(default) { case (l, r) => l orElse r }.
func foldRightOrElseReason(ts []ReasonTransformer, def ReasonTransformer) ReasonTransformer {
	acc := def
	for i := len(ts) - 1; i >= 0; i-- {
		acc = orElseReason(ts[i], acc)
	}
	return acc
}

// errorMapper is `val errorMapper: BackTranslator.ErrorTransformer = { ... }`, case
// for case in source order. The three components of every Silver error case are
// (offendingNode, reason, cached), except PostconditionViolated, which is
// (offendingNode, member, reason, cached).
//
// Each `X(info) dueTo translate(reason)` is the Gobra error with the translated
// reason prepended, through the translator of this instance (translate = the
// composed reasonTransformer), exactly as Scala's `translate` resolves to the
// class member.
func (t *DefaultErrorBackTranslator) errorMapper(e silver.VerificationError) (VerificationError, bool) {
	switch err := e.(type) {
	case *silver.AssignmentFailed:
		return t.dueTo(NewAssignmentError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.CallFailed:
		return t.dueTo(NewCallError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.PreconditionInCallFalse:
		return t.dueTo(NewPreconditionError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.PreconditionInAppFalse:
		return t.dueTo(NewPreconditionError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.PredicateNotWellformed:
		return t.dueTo(NewPredicateNotWellFormedError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.ContractNotWellformed:
		return t.dueTo(NewImpreciseContractNotWellFormedError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.FunctionNotWellformed:
		return t.dueTo(NewPureFunctionNotWellFormedError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.ExhaleFailed:
		return t.dueTo(NewExhaleError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.InhaleFailed:
		return t.dueTo(NewInhaleError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.WhileFailed:
		return t.dueTo(NewForLoopError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.AssertFailed:
		return t.dueTo(NewAssertError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.RefuteFailed:
		return t.dueTo(NewRefuteError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.PostconditionViolated:
		return t.dueTo(NewPostconditionError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.FoldFailed:
		return t.dueTo(NewFoldError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.UnfoldFailed:
		return t.dueTo(NewUnfoldError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.LoopInvariantNotPreserved:
		return t.dueTo(NewLoopInvariantPreservationError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.LoopInvariantNotEstablished:
		return t.dueTo(NewLoopInvariantEstablishmentError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.MagicWandNotWellformed:
		return t.dueTo(NewMagicWandNotWellformedError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.PackageFailed:
		return t.dueTo(NewPackageFailedError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.ApplyFailed:
		return t.dueTo(NewApplyFailed(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.IfFailed:
		// Wytse (2020-05-22): Viper sometimes negates conditions while translating
		// if-statements; those generated negations carry no source information, so the
		// Source(info) case does not catch every error. Scala tries, in order:
		//   IfFailed(Source(info), reason, _), IfFailed(Not(Source(info)), reason, _),
		//   IfFailed(CertainSource(info), reason, _).
		// Source(info) is Option-valued and may be empty; CertainSource never is.
		if info, ok := Source(err.OffendingNode()); ok {
			return t.dueTo(NewIfError(info), err.Reason()), true
		}
		if not, isNot := err.OffendingNode().(*silver.Not); isNot {
			if info, ok := Source(not.Exp()); ok {
				return t.dueTo(NewIfError(info), err.Reason()), true
			}
		}
		return t.dueTo(NewIfError(CertainSource(err.OffendingNode())), err.Reason()), true
	case *silver.PredicateInstanceNoAccess:
		if info, ok := Source(err.OffendingNode()); ok {
			return t.dueTo(NewPredicateInstanceNoAccessError(info), err.Reason()), true
		}
	case *silver.FunctionTerminationError:
		if info, ok := Source(err.OffendingNode()); ok {
			return t.dueTo(NewFunctionTerminationError(info), err.Reason()), true
		}
	case *silver.MethodTerminationError:
		if info, ok := Source(err.OffendingNode()); ok {
			return t.dueTo(NewMethodTerminationError(info), err.Reason()), true
		}
	case *silver.LoopTerminationError:
		if info, ok := Source(err.OffendingNode()); ok {
			return t.dueTo(NewLoopTerminationError(info), err.Reason()), true
		}
	case *silver.SIFGotoCheckFailed:
		if info, ok := Source(err.OffendingNode()); ok {
			return t.dueTo(NewSIFGotoError(info), err.Reason()), true
		}
	}
	return nil, false
}

// dueTo is `err dueTo translate(reason)`: VerificationError.dueTo prepends the
// translated reason (RichErrorMessage / VerificationError.scala:96).
func (t *DefaultErrorBackTranslator) dueTo(err VerificationError, reason silver.ErrorReason) VerificationError {
	return err.DueTo(t.TranslateReason(reason))
}

// transformAnnotatedError is
//   val transformAnnotatedError: VerificationError => VerificationError = x => x.info match { ... }
// `info / annotation` is Source.Verifier./.unapply, i.e. UnapplyAnnotation.
func transformAnnotatedError(x VerificationError) VerificationError {
	if _, annotation, annotated := x.Info().UnapplyAnnotation(); annotated {
		switch an := annotation.(type) {
		case OverwriteErrorAnnotation:
			return an.Apply(x)
		case *OverwriteErrorAnnotation:
			return an.Apply(x)

		case OverflowCheckAnnotation, *OverflowCheckAnnotation:
			// x.reasons.foldLeft(OverflowError(x.info)) { case (err, reason) => err dueTo reason }
			return foldReasonsInto(x.Reasons(), NewOverflowError(x.Info()))

		case AutoImplProofAnnotation:
			return NewGeneratedImplementationProofError(an.SubT, an.SuperT, x)
		case *AutoImplProofAnnotation:
			return NewGeneratedImplementationProofError(an.SubT, an.SuperT, x)

		case MainPreNotEstablished, *MainPreNotEstablished:
			return foldReasonsInto(x.Reasons(), NewMainPreconditionNotEstablished(x.Info()))

		case ImportPreNotEstablished, *ImportPreNotEstablished:
			return foldReasonsInto(x.Reasons(), NewImportPreconditionNotEstablished(x.Info()))

		case InsufficientPermissionToRangeExpressionAnnotation, *InsufficientPermissionToRangeExpressionAnnotation:
			return foldReasonsInto(x.Reasons(), NewInsufficientPermissionToRangeExpressionError(x.Info()))

		case LoopInvariantNotEstablishedAnnotation, *LoopInvariantNotEstablishedAnnotation:
			return foldReasonsInto(x.Reasons(), NewLoopInvariantEstablishmentError(x.Info()))

		case InvalidImplTermMeasureAnnotation, *InvalidImplTermMeasureAnnotation:
			// x.reasons.foldLeft(MethodTerminationError(x.info)) { case (err, _) =>
			//   err dueTo ImplMeasureHigherThanInterfaceReason(x.info) }
			reasons := x.Reasons()
			err := NewMethodTerminationError(x.Info())
			for range reasons {
				err = err.DueTo(NewImplMeasureHigherThanInterfaceReason(x.Info()))
			}
			return err

		case IsInvariantAnnotation, *IsInvariantAnnotation:
			return NewIsInvariantFailedError(x.Info())

		case InvariantMightBeOpenAnnotation, *InvariantMightBeOpenAnnotation:
			return NewInvariantMightBeOpenError(x.Info())

		case InvariantNotRestoredAnnotation, *InvariantNotRestoredAnnotation:
			return NewInvariantNotRestoredError(x.Info())
		}
	}
	return x
}

// foldReasonsInto is x.reasons.foldLeft(err) { case (err, reason) => err dueTo reason }.
// The receiver reasons is evaluated before the initial error, just as in Scala.
// VerificationError.dueTo prepends, so reasons end up in reverse order, as in Scala.
func foldReasonsInto(reasons []verificationErrorReason, err VerificationError) VerificationError {
	for _, reason := range reasons {
		err = err.DueTo(reason)
	}
	return err
}

// TranslateError is
//   override def translate(viperError: VerificationError): VerificationError = {
//     val transformedViperError = viperError match {
//       case err: AbstractVerificationError => err.transformedError()
//       case err                            => err
//     }
//     DefaultErrorBackTranslator.translateWithTransformer(transformedViperError, errorTransformer)
//   }
func (t *DefaultErrorBackTranslator) TranslateError(viperError silver.VerificationError) VerificationError {
	transformedViperError := viperError
	if abstract, ok := viperError.(silver.AbstractVerificationError); ok {
		transformedViperError = abstract.TransformedError().(silver.VerificationError)
	}
	return TranslateWithTransformerError(transformedViperError, t.errorTransformer)
}

// TranslateReason is
//   override def translate(viperReason: ErrorReason): VerificationErrorReason =
//     DefaultErrorBackTranslator.translateWithTransformer(viperReason, reasonTransformer)
func (t *DefaultErrorBackTranslator) TranslateReason(viperReason silver.ErrorReason) verificationErrorReason {
	return TranslateWithTransformerReason(viperReason, t.reasonTransformer)
}

// =====================================================================
// Source.scala extractors used above (they belong to source.go)
// =====================================================================

// Source is Source.unapply(node: vpr.Node): Option[Verifier.Info] =
// node.getPrettyMetadata._2.getUniqueInfo[Verifier.Info].
//
//	func Source(node silver.Node) (*SourceVerifierInfo, bool)

// CertainSource is object CertainSource: Source.unapply(node) orElse Some(Verifier.noInfo).
// Verifier.noInfo (Source.scala) is never empty, so CertainSource is total and every
// `case X(CertainSource(info))` is defined for every X, as in Scala.
//
//	func CertainSource(node silver.Node) *SourceVerifierInfo

// CertainSourceUnapply is CertainSource.unapply seen as the Option it is in Scala
// (Some(noInfo) when Source is empty); DivisionByZeroReason takes that Option.
//
//	func CertainSourceUnapply(node silver.Node) rt.Option[*SourceVerifierInfo]

// CertainSynthesized is object CertainSynthesized: Synthesized.unapply(node) orElse
// Some(Verifier.noInfo), as an Option.
//
//	func CertainSynthesized(node silver.Node) (info *SourceVerifierInfo, ok bool)
