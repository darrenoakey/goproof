// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/termination/TerminationErrors.scala

package silver

/*
  All Errors and Reasons concerning termination checks
  and factories for such reasons.
*/

// AbstractTerminationError is the error for all termination related failed assertions.
type AbstractTerminationError interface {
	ExtensionAbstractVerificationError
	Is_AbstractTerminationError()
}

type AbstractTerminationErrorBase struct{ AbstractVerificationErrorBase;sourceError *sourceTerminationVerificationErrorOwner }

func (*AbstractTerminationErrorBase) Is_AbstractTerminationError() {}
func (*AbstractTerminationErrorBase) Is_ExtensionAbstractVerificationError() {}
func (*AbstractTerminationErrorBase) Is_ErrorMessage() {}
func (b *AbstractTerminationErrorBase) IsExpected() bool { return errorMessageIsExpected(b.Self().(ErrorMessage)) }
func (b *AbstractTerminationErrorBase) Id() string {if b.sourceError!=nil{if _,k:=sourceTerminationVerificationErrorFields(b.Self().(AbstractTerminationError));!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination error id"})};return b.sourceError.id};return "termination.failed" }

type TerminationErrorReason interface {
	ExtensionAbstractErrorReason
	Is_TerminationErrorReason()
}

type TerminationErrorReasonBase struct{ AbstractErrorReasonBase;sourceReason *sourceTerminationReasonOwner }

func (*TerminationErrorReasonBase) Is_TerminationErrorReason() {}
func (*TerminationErrorReasonBase) Is_ExtensionAbstractErrorReason() {}
func (*TerminationErrorReasonBase) Is_ErrorReason() {}
func (*TerminationErrorReasonBase) Is_ErrorMessage() {}
func (b *TerminationErrorReasonBase) IsExpected() bool { return errorMessageIsExpected(b.Self().(ErrorMessage)) }

type FunctionTerminationError struct {
	AbstractTerminationErrorBase
	offendingNode ErrorNode
	reason ErrorReason
	cached bool
}

func NewFunctionTerminationError(offendingNode ErrorNode, reason ErrorReason, cached bool) *FunctionTerminationError {
	x := &FunctionTerminationError{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}
func (x *FunctionTerminationError) OffendingNode() ErrorNode { return x.offendingNode }
func (x *FunctionTerminationError) Reason() ErrorReason { return x.reason }
func (x *FunctionTerminationError) Cached() bool { return x.cached }
func (x *FunctionTerminationError) Text() string {if x.sourceError!=nil{if _,k:=sourceTerminationVerificationErrorFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error text"})};return x.sourceError.text};return "Function might not terminate." }
func (x *FunctionTerminationError) WithNode(offendingNode ErrorNode) ErrorMessage {
 if x.sourceError!=nil{if _,k:=sourceTerminationVerificationErrorFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error copy owner"})};v,k:=sourceNewTerminationVerificationError(1,x.offendingNode,x.reason,x.cached);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error copy"})};return v}
	return NewFunctionTerminationError(x.offendingNode, x.reason, x.cached)
}
func (x *FunctionTerminationError) WithReason(r ErrorReason) AbstractVerificationError {
 if x.sourceError!=nil{if _,k:=sourceTerminationVerificationErrorFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error reason copy owner"})};v,k:=sourceNewTerminationVerificationError(1,x.offendingNode,r,x.cached);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error reason copy"})};return v}
	return NewFunctionTerminationError(x.offendingNode, r, x.cached)
}
func (*FunctionTerminationError) ProductPrefix() string { return "FunctionTerminationError" }
func (x *FunctionTerminationError) ProductElements() []any { return []any{x.offendingNode, x.reason, x.cached} }

type MethodTerminationError struct {
	AbstractTerminationErrorBase
	offendingNode ErrorNode
	reason ErrorReason
	cached bool
}

func NewMethodTerminationError(offendingNode ErrorNode, reason ErrorReason, cached bool) *MethodTerminationError {
	x := &MethodTerminationError{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}
func (x *MethodTerminationError) OffendingNode() ErrorNode { return x.offendingNode }
func (x *MethodTerminationError) Reason() ErrorReason { return x.reason }
func (x *MethodTerminationError) Cached() bool { return x.cached }
func (x *MethodTerminationError) Text() string {if x.sourceError!=nil{if _,k:=sourceTerminationVerificationErrorFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error text"})};return x.sourceError.text};return "Method might not terminate." }
func (x *MethodTerminationError) WithNode(offendingNode ErrorNode) ErrorMessage {
 if x.sourceError!=nil{if _,k:=sourceTerminationVerificationErrorFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error copy owner"})};v,k:=sourceNewTerminationVerificationError(2,x.offendingNode,x.reason,x.cached);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error copy"})};return v}
	return NewMethodTerminationError(x.offendingNode, x.reason, x.cached)
}
func (x *MethodTerminationError) WithReason(r ErrorReason) AbstractVerificationError {
 if x.sourceError!=nil{if _,k:=sourceTerminationVerificationErrorFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error reason copy owner"})};v,k:=sourceNewTerminationVerificationError(2,x.offendingNode,r,x.cached);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error reason copy"})};return v}
	return NewMethodTerminationError(x.offendingNode, r, x.cached)
}
func (*MethodTerminationError) ProductPrefix() string { return "MethodTerminationError" }
func (x *MethodTerminationError) ProductElements() []any { return []any{x.offendingNode, x.reason, x.cached} }

type LoopTerminationError struct {
	AbstractTerminationErrorBase
	offendingNode ErrorNode
	reason ErrorReason
	cached bool
}

func NewLoopTerminationError(offendingNode ErrorNode, reason ErrorReason, cached bool) *LoopTerminationError {
	x := &LoopTerminationError{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}
func (x *LoopTerminationError) OffendingNode() ErrorNode { return x.offendingNode }
func (x *LoopTerminationError) Reason() ErrorReason { return x.reason }
func (x *LoopTerminationError) Cached() bool { return x.cached }
func (x *LoopTerminationError) Text() string {if x.sourceError!=nil{if _,k:=sourceTerminationVerificationErrorFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error text"})};return x.sourceError.text};return "Loop might not terminate." }
func (x *LoopTerminationError) WithNode(offendingNode ErrorNode) ErrorMessage {
 if x.sourceError!=nil{if _,k:=sourceTerminationVerificationErrorFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error copy owner"})};v,k:=sourceNewTerminationVerificationError(3,x.offendingNode,x.reason,x.cached);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error copy"})};return v}
	return NewLoopTerminationError(x.offendingNode, x.reason, x.cached)
}
func (x *LoopTerminationError) WithReason(r ErrorReason) AbstractVerificationError {
 if x.sourceError!=nil{if _,k:=sourceTerminationVerificationErrorFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error reason copy owner"})};v,k:=sourceNewTerminationVerificationError(3,x.offendingNode,r,x.cached);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error reason copy"})};return v}
	return NewLoopTerminationError(x.offendingNode, r, x.cached)
}
func (*LoopTerminationError) ProductPrefix() string { return "LoopTerminationError" }
func (x *LoopTerminationError) ProductElements() []any { return []any{x.offendingNode, x.reason, x.cached} }

/*
 Reasons for all termination related failed assertions.
*/

type TerminationConditionFalse struct {
	TerminationErrorReasonBase
	offendingNode ErrorNode
}

func NewTerminationConditionFalse(offendingNode ErrorNode) *TerminationConditionFalse {
	x := &TerminationConditionFalse{offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}
func (x *TerminationConditionFalse) Id() string {if x.sourceReason!=nil{o,k:=sourceTerminationReasonOwnerOf(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason id"})};return o.id};return "termination.condition.false" }
func (x *TerminationConditionFalse) ReadableMessage() string {if x.sourceReason!=nil{o,k:=sourceTerminationReasonOwnerOf(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason message"})};return o.message};return "Required termination condition might not hold." }
func (x *TerminationConditionFalse) OffendingNode() ErrorNode { return x.offendingNode }
func (x *TerminationConditionFalse) WithNode(offendingNode ErrorNode) ErrorMessage {if x.sourceReason!=nil{if _,k:=sourceTerminationReasonOwnerOf(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason copy owner"})};r,k:=sourceNewTerminationReason(1,offendingNode);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason copy"})};return r};return NewTerminationConditionFalse(offendingNode) }
func (*TerminationConditionFalse) ProductPrefix() string { return "TerminationConditionFalse" }
func (x *TerminationConditionFalse) ProductElements() []any { return []any{x.offendingNode} }

type TupleConditionFalse struct {
	TerminationErrorReasonBase
	offendingNode ErrorNode
}

func NewTupleConditionFalse(offendingNode ErrorNode) *TupleConditionFalse {
	x := &TupleConditionFalse{offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}
func (x *TupleConditionFalse) Id() string {if x.sourceReason!=nil{o,k:=sourceTerminationReasonOwnerOf(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason id"})};return o.id};return "tuple.condition.false" }
func (x *TupleConditionFalse) ReadableMessage() string {if x.sourceReason!=nil{o,k:=sourceTerminationReasonOwnerOf(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason message"})};return o.message};return "Required tuple condition might not hold." }
func (x *TupleConditionFalse) OffendingNode() ErrorNode { return x.offendingNode }
func (x *TupleConditionFalse) WithNode(offendingNode ErrorNode) ErrorMessage {if x.sourceReason!=nil{if _,k:=sourceTerminationReasonOwnerOf(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason copy owner"})};r,k:=sourceNewTerminationReason(2,offendingNode);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason copy"})};return r};return NewTupleConditionFalse(offendingNode) }
func (*TupleConditionFalse) ProductPrefix() string { return "TupleConditionFalse" }
func (x *TupleConditionFalse) ProductElements() []any { return []any{x.offendingNode} }

type TupleSimpleFalse struct {
	TerminationErrorReasonBase
	offendingNode ErrorNode
}

func NewTupleSimpleFalse(offendingNode ErrorNode) *TupleSimpleFalse {
	x := &TupleSimpleFalse{offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}
func (x *TupleSimpleFalse) Id() string {if x.sourceReason!=nil{o,k:=sourceTerminationReasonOwnerOf(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason id"})};return o.id};return "tuple.false" }
func (x *TupleSimpleFalse) ReadableMessage() string {if x.sourceReason!=nil{o,k:=sourceTerminationReasonOwnerOf(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason message"})};return o.message};return "Termination measure might not decrease or might not be bounded." }
func (x *TupleSimpleFalse) OffendingNode() ErrorNode { return x.offendingNode }
func (x *TupleSimpleFalse) WithNode(offendingNode ErrorNode) ErrorMessage {if x.sourceReason!=nil{if _,k:=sourceTerminationReasonOwnerOf(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason copy owner"})};r,k:=sourceNewTerminationReason(3,offendingNode);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason copy"})};return r};return NewTupleSimpleFalse(offendingNode) }
func (*TupleSimpleFalse) ProductPrefix() string { return "TupleSimpleFalse" }
func (x *TupleSimpleFalse) ProductElements() []any { return []any{x.offendingNode} }

type TupleDecreasesFalse struct {
	TerminationErrorReasonBase
	offendingNode ErrorNode
}

func NewTupleDecreasesFalse(offendingNode ErrorNode) *TupleDecreasesFalse {
	x := &TupleDecreasesFalse{offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}
func (x *TupleDecreasesFalse) Id() string {if x.sourceReason!=nil{o,k:=sourceTerminationReasonOwnerOf(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason id"})};return o.id};return "tuple.false" }
func (x *TupleDecreasesFalse) ReadableMessage() string {if x.sourceReason!=nil{o,k:=sourceTerminationReasonOwnerOf(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason message"})};return o.message};return "Termination measure might not decrease." }
func (x *TupleDecreasesFalse) OffendingNode() ErrorNode { return x.offendingNode }
func (x *TupleDecreasesFalse) WithNode(offendingNode ErrorNode) ErrorMessage {if x.sourceReason!=nil{if _,k:=sourceTerminationReasonOwnerOf(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason copy owner"})};r,k:=sourceNewTerminationReason(4,offendingNode);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason copy"})};return r};return NewTupleDecreasesFalse(offendingNode) }
func (*TupleDecreasesFalse) ProductPrefix() string { return "TupleDecreasesFalse" }
func (x *TupleDecreasesFalse) ProductElements() []any { return []any{x.offendingNode} }

type TupleBoundedFalse struct {
	TerminationErrorReasonBase
	offendingNode ErrorNode
}

func NewTupleBoundedFalse(offendingNode ErrorNode) *TupleBoundedFalse {
	x := &TupleBoundedFalse{offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}
func (x *TupleBoundedFalse) Id() string {if x.sourceReason!=nil{o,k:=sourceTerminationReasonOwnerOf(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason id"})};return o.id};return "tuple.false" }
func (x *TupleBoundedFalse) ReadableMessage() string {if x.sourceReason!=nil{o,k:=sourceTerminationReasonOwnerOf(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason message"})};return o.message};return "Termination measure might not bounded." }
func (x *TupleBoundedFalse) OffendingNode() ErrorNode { return x.offendingNode }
func (x *TupleBoundedFalse) WithNode(offendingNode ErrorNode) ErrorMessage {if x.sourceReason!=nil{if _,k:=sourceTerminationReasonOwnerOf(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason copy owner"})};r,k:=sourceNewTerminationReason(5,offendingNode);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason copy"})};return r};return NewTupleBoundedFalse(offendingNode) }
func (*TupleBoundedFalse) ProductPrefix() string { return "TupleBoundedFalse" }
func (x *TupleBoundedFalse) ProductElements() []any { return []any{x.offendingNode} }
