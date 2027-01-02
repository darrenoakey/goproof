// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/refute/RefuteErrors.scala

package silver

import "gobra-direct/viper/rt"

type RefuteError interface {
	ExtensionAbstractVerificationError
	Is_RefuteError()
}

type RefuteErrorBase struct{ AbstractVerificationErrorBase }

func (*RefuteErrorBase) Is_ExtensionAbstractVerificationError() {}
func (*RefuteErrorBase) Is_RefuteError() {}
func (*RefuteErrorBase) Is_ErrorMessage() {}
func (x *RefuteErrorBase) IsExpected() bool { return errorMessageIsExpected(x.Self().(ErrorMessage)) }

type RefuteErrorReason interface {
	ExtensionAbstractErrorReason
	Is_RefuteErrorReason()
}

type RefuteErrorReasonBase struct{ AbstractErrorReasonBase }

func (*RefuteErrorReasonBase) Is_ExtensionAbstractErrorReason() {}
func (*RefuteErrorReasonBase) Is_RefuteErrorReason() {}
func (*RefuteErrorReasonBase) Is_ErrorReason() {}
func (*RefuteErrorReasonBase) Is_ErrorMessage() {}
func (x *RefuteErrorReasonBase) IsExpected() bool { return errorMessageIsExpected(x.Self().(ErrorMessage)) }

type RefuteFailed struct {
 sourceFailed *sourceRefuteFailedOwner
	RefuteErrorBase
	offendingNode *Refute
	reason ErrorReason
	cached bool
	text string
}

func NewRefuteFailed(offendingNode *Refute, reason ErrorReason, cached bool) *RefuteFailed {
	x := &RefuteFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	if _, isFalse := offendingNode.Exp().(*FalseLit); isFalse && Info_GetUniqueInfo[*SmokeDetectionInfo](offendingNode.Info()).IsDefined() {
		x.text = "Smoke detection: False could be proven here (which should never hold)."
	} else {
		x.text = "Refute holds in all cases or could not be reached (e.g. see Silicon `numberOfErrorsToReport`)."
	}
	return x
}

func (x *RefuteFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *RefuteFailed) Reason() ErrorReason { return x.reason }
func (x *RefuteFailed) Cached() bool { return x.cached }
func (*RefuteFailed) Id() string { return "refute.failed" }
func (x *RefuteFailed) Text() string { return x.text }
func (x *RefuteFailed) Pos() Position { return x.offendingNode.Exp().Pos() }
func (x *RefuteFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
 if x.sourceFailed!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source RefuteFailed copy held"})}
	return NewRefuteFailed(x.offendingNode, x.reason, x.cached)
}
func (x *RefuteFailed) WithReason(r ErrorReason) AbstractVerificationError {
 if x.sourceFailed!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source RefuteFailed copy held"})}
	return NewRefuteFailed(x.offendingNode, r, x.cached)
}
func (*RefuteFailed) ProductPrefix() string { return "RefuteFailed" }
func (x *RefuteFailed) ProductElements() []any { return []any{x.offendingNode, x.reason, x.cached} }

type RefutationTrue struct {
 sourceTrue *sourceRefutationTrueOwner
	RefuteErrorReasonBase
	offendingNode ErrorNode
	readableMessage string
}

func NewRefutationTrue(offendingNode ErrorNode) *RefutationTrue {
	x := &RefutationTrue{offendingNode: offendingNode}
	x.InitSelf(x)
	x.readableMessage = "Assertion " + rt.Str(offendingNode) + " definitely holds."
	return x
}
func (*RefutationTrue) Id() string { return "refutation.true" }
func (x *RefutationTrue) OffendingNode() ErrorNode { return x.offendingNode }
func (x *RefutationTrue) ReadableMessage() string { return x.readableMessage }
func (x *RefutationTrue) WithNode(offendingNode ErrorNode) ErrorMessage { if x.sourceTrue!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source RefutationTrue copy held"})};return NewRefutationTrue(offendingNode) }
func (*RefutationTrue) ProductPrefix() string { return "RefutationTrue" }
func (x *RefutationTrue) ProductElements() []any { return []any{x.offendingNode} }
