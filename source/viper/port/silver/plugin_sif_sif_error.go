// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/sif/SIFError.scala

package silver

import "gobra-direct/viper/rt"

type sifVerificationErrorBase struct{ AbstractVerificationErrorBase }

func (*sifVerificationErrorBase) Is_ExtensionAbstractVerificationError() {}
func (*sifVerificationErrorBase) Is_ErrorMessage() {}
func (b *sifVerificationErrorBase) IsExpected() bool { return errorMessageIsExpected(b.Self().(ErrorMessage)) }

type sifErrorReasonBase struct{ AbstractErrorReasonBase }

func (*sifErrorReasonBase) Is_ExtensionAbstractErrorReason() {}
func (*sifErrorReasonBase) Is_ErrorReason() {}
func (*sifErrorReasonBase) Is_ErrorMessage() {}
func (b *sifErrorReasonBase) IsExpected() bool { return errorMessageIsExpected(b.Self().(ErrorMessage)) }

type SIFTerminationChannelCheckFailed struct {
	sifVerificationErrorBase
	offendingNode ErrorNode
	reason ErrorReason
	cached bool
}
func NewSIFTerminationChannelCheckFailed(offendingNode ErrorNode, reason ErrorReason, cached bool) *SIFTerminationChannelCheckFailed {
	x := &SIFTerminationChannelCheckFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}
func (*SIFTerminationChannelCheckFailed) Id() string { return "termination_channel_check.failed" }
func (*SIFTerminationChannelCheckFailed) Text() string { return "Termination channel might exist." }
func (x *SIFTerminationChannelCheckFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *SIFTerminationChannelCheckFailed) Reason() ErrorReason { return x.reason }
func (x *SIFTerminationChannelCheckFailed) Cached() bool { return x.cached }
func (x *SIFTerminationChannelCheckFailed) WithNode(offendingNode ErrorNode) ErrorMessage { return NewSIFTerminationChannelCheckFailed(offendingNode, x.reason, false) }
func (x *SIFTerminationChannelCheckFailed) WithReason(r ErrorReason) AbstractVerificationError { return NewSIFTerminationChannelCheckFailed(x.offendingNode, r, false) }
func (*SIFTerminationChannelCheckFailed) ProductPrefix() string { return "SIFTerminationChannelCheckFailed" }
func (x *SIFTerminationChannelCheckFailed) ProductElements() []any { return []any{x.offendingNode, x.reason, x.cached} }

type SIFGotoCheckFailed struct {
	sifVerificationErrorBase
	offendingNode ErrorNode
	reason ErrorReason
	cached bool
}
func NewSIFGotoCheckFailed(offendingNode ErrorNode, reason ErrorReason, cached bool) *SIFGotoCheckFailed {
	x := &SIFGotoCheckFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}
func (*SIFGotoCheckFailed) Id() string { return "sif.goto_check.failed" }
func (*SIFGotoCheckFailed) Text() string { return "Side conditions for goto might not hold." }
func (x *SIFGotoCheckFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *SIFGotoCheckFailed) Reason() ErrorReason { return x.reason }
func (x *SIFGotoCheckFailed) Cached() bool { return x.cached }
func (x *SIFGotoCheckFailed) WithNode(offendingNode ErrorNode) ErrorMessage { return NewSIFGotoCheckFailed(offendingNode, x.reason, false) }
func (x *SIFGotoCheckFailed) WithReason(r ErrorReason) AbstractVerificationError { return NewSIFGotoCheckFailed(x.offendingNode, r, false) }
func (*SIFGotoCheckFailed) ProductPrefix() string { return "SIFGotoCheckFailed" }
func (x *SIFGotoCheckFailed) ProductElements() []any { return []any{x.offendingNode, x.reason, x.cached} }

type SIFFoldNotLow struct {
	sifErrorReasonBase
	offendingNode *Fold
	readableMessage string
}
func NewSIFFoldNotLow(offendingNode *Fold) *SIFFoldNotLow {
	x := &SIFFoldNotLow{offendingNode: offendingNode}
	x.InitSelf(x)
	x.readableMessage = "The low parts of predicate " + rt.As[*PredicateAccess](offendingNode.Acc().Loc()).PredicateName() + " might not hold."
	return x
}
func (*SIFFoldNotLow) Id() string { return "sif.fold" }
func (x *SIFFoldNotLow) OffendingNode() ErrorNode { return x.offendingNode }
func (x *SIFFoldNotLow) ReadableMessage() string { return x.readableMessage }
func (*SIFFoldNotLow) WithNode(offendingNode ErrorNode) ErrorMessage { return NewSIFFoldNotLow(rt.As[*Fold](offendingNode)) }
func (*SIFFoldNotLow) ProductPrefix() string { return "SIFFoldNotLow" }
func (x *SIFFoldNotLow) ProductElements() []any { return []any{x.offendingNode} }

type SIFUnfoldNotLow struct {
	sifErrorReasonBase
	offendingNode *Unfold
	readableMessage string
}
func NewSIFUnfoldNotLow(offendingNode *Unfold) *SIFUnfoldNotLow {
	x := &SIFUnfoldNotLow{offendingNode: offendingNode}
	x.InitSelf(x)
	x.readableMessage = "The low parts of predicate " + rt.As[*PredicateAccess](offendingNode.Acc().Loc()).PredicateName() + " might not hold."
	return x
}
func (*SIFUnfoldNotLow) Id() string { return "sif.unfold" }
func (x *SIFUnfoldNotLow) OffendingNode() ErrorNode { return x.offendingNode }
func (x *SIFUnfoldNotLow) ReadableMessage() string { return x.readableMessage }
func (*SIFUnfoldNotLow) WithNode(offendingNode ErrorNode) ErrorMessage { return NewSIFUnfoldNotLow(rt.As[*Unfold](offendingNode)) }
func (*SIFUnfoldNotLow) ProductPrefix() string { return "SIFUnfoldNotLow" }
func (x *SIFUnfoldNotLow) ProductElements() []any { return []any{x.offendingNode} }

type SIFTermCondNotLow struct {
	sifErrorReasonBase
	offendingNode *SIFTerminatesExp
	readableMessage string
}
func NewSIFTermCondNotLow(offendingNode *SIFTerminatesExp) *SIFTermCondNotLow {
	x := &SIFTermCondNotLow{offendingNode: offendingNode}
	x.InitSelf(x)
	x.readableMessage = "Termination condition " + rt.Str(offendingNode.Cond()) + " might not be low."
	return x
}
func (*SIFTermCondNotLow) Id() string { return "sif_termination.condition_not_low" }
func (x *SIFTermCondNotLow) OffendingNode() ErrorNode { return x.offendingNode }
func (x *SIFTermCondNotLow) ReadableMessage() string { return x.readableMessage }
func (*SIFTermCondNotLow) WithNode(offendingNode ErrorNode) ErrorMessage { return NewSIFTermCondNotLow(rt.As[*SIFTerminatesExp](offendingNode)) }
func (*SIFTermCondNotLow) ProductPrefix() string { return "SIFTermCondNotLow" }
func (x *SIFTermCondNotLow) ProductElements() []any { return []any{x.offendingNode} }

type SIFTermCondLowEvent struct {
	sifErrorReasonBase
	offendingNode *SIFTerminatesExp
	readableMessage string
}
func NewSIFTermCondLowEvent(offendingNode *SIFTerminatesExp) *SIFTermCondLowEvent {
	x := &SIFTermCondLowEvent{offendingNode: offendingNode}
	x.InitSelf(x)
	x.readableMessage = "Termination condition " + rt.Str(offendingNode.Cond()) + " evaluating to false might not imply both executions don't terminate."
	return x
}
func (*SIFTermCondLowEvent) Id() string { return "sif_termination.not_lowevent" }
func (x *SIFTermCondLowEvent) OffendingNode() ErrorNode { return x.offendingNode }
func (x *SIFTermCondLowEvent) ReadableMessage() string { return x.readableMessage }
func (*SIFTermCondLowEvent) WithNode(offendingNode ErrorNode) ErrorMessage { return NewSIFTermCondLowEvent(rt.As[*SIFTerminatesExp](offendingNode)) }
func (*SIFTermCondLowEvent) ProductPrefix() string { return "SIFTermCondLowEvent" }
func (x *SIFTermCondLowEvent) ProductElements() []any { return []any{x.offendingNode} }

type SIFTermCondNotTight struct {
	sifErrorReasonBase
	offendingNode *SIFTerminatesExp
	readableMessage string
}
func NewSIFTermCondNotTight(offendingNode *SIFTerminatesExp) *SIFTermCondNotTight {
	x := &SIFTermCondNotTight{offendingNode: offendingNode}
	x.InitSelf(x)
	x.readableMessage = "Termination condition " + rt.Str(offendingNode.Cond()) + " might not be tight."
	return x
}
func (*SIFTermCondNotTight) Id() string { return "sif_termination.condition_not_tight" }
func (x *SIFTermCondNotTight) OffendingNode() ErrorNode { return x.offendingNode }
func (x *SIFTermCondNotTight) ReadableMessage() string { return x.readableMessage }
func (*SIFTermCondNotTight) WithNode(offendingNode ErrorNode) ErrorMessage { return NewSIFTermCondNotTight(rt.As[*SIFTerminatesExp](offendingNode)) }
func (*SIFTermCondNotTight) ProductPrefix() string { return "SIFTermCondNotTight" }
func (x *SIFTermCondNotTight) ProductElements() []any { return []any{x.offendingNode} }

type SIFGotoNotLowEvent struct {
	sifErrorReasonBase
	offendingNode *Goto
	readableMessage string
}
func NewSIFGotoNotLowEvent(offendingNode *Goto) *SIFGotoNotLowEvent {
	x := &SIFGotoNotLowEvent{offendingNode: offendingNode}
	x.InitSelf(x)
	x.readableMessage = "Goto statement might not be executed by both executions after assuming that both executions enter this method, which is required by the chosen SIF encoding."
	return x
}
func (*SIFGotoNotLowEvent) Id() string { return "sif.goto" }
func (x *SIFGotoNotLowEvent) OffendingNode() ErrorNode { return x.offendingNode }
func (x *SIFGotoNotLowEvent) ReadableMessage() string { return x.readableMessage }
func (*SIFGotoNotLowEvent) WithNode(offendingNode ErrorNode) ErrorMessage { return NewSIFGotoNotLowEvent(rt.As[*Goto](offendingNode)) }
func (*SIFGotoNotLowEvent) ProductPrefix() string { return "SIFGotoNotLowEvent" }
func (x *SIFGotoNotLowEvent) ProductElements() []any { return []any{x.offendingNode} }
