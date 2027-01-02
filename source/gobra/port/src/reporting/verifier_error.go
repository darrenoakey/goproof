// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/reporting/VerifierError.scala
// at Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06, blob 4d0f8e80e8214d60b224c6f01f38312f806ecdc6.
// The 28 subclasses whose localId and localMessage are literals are in
// verifier_error_literal_types.go; every other declaration is in this file.
//
// Status: source-only translation; not built or tested.
//
// Silver errors, reasons, and source positions use the flat Silver API.
//
// Translation notes:
//   - An Option parameter of dueTo and withDetail is a nil interface for None, so that one method
//     covers both Scala overloads.
//   - NewUncaughtError and NewMethodTerminationError return the interface VerificationError,
//     because default_error_back_translator.go reassigns their results. The other constructors
//     return the concrete pointer.
package reporting

import (
	"fmt"
	"strings"

	"gobra-direct/ast/frontend"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

type VerifierError interface {
	fmt.Stringer
	Position() *vpr.SourcePosition
	Message() string
	ID() string
	FormattedMessage() string
	Cached() bool
	SetCached(bool)
}

type verifierErrorState struct {
	message  string
	position *vpr.SourcePosition
	cached   bool
}

func (e *verifierErrorState) Position() *vpr.SourcePosition { return e.position }
func (e *verifierErrorState) Message() string               { return e.message }
func (e *verifierErrorState) Cached() bool                  { return e.cached }
func (e *verifierErrorState) SetCached(v bool)              { e.cached = v }

func (e *verifierErrorState) FormattedMessage() string {
	if p := e.Position(); p != nil {
		return fmt.Sprintf("<%s:%d:%d> %s", p.File().String(), p.Line(), p.Column(), e.Message())
	}
	return e.Message()
}

func (e *verifierErrorState) String() string { return e.FormattedMessage() }

type NotFoundError struct{ verifierErrorState }
type ConfigError struct{ verifierErrorState }
type ParserError struct{ verifierErrorState }
type TypeError struct{ verifierErrorState }
type CyclicImportError struct{ verifierErrorState }
type DiamondError struct{ verifierErrorState }
type TimeoutError struct{ verifierErrorState }
type ExceptionError struct {
	verifierErrorState
	pkgID     string
	throwable error
}
type ConsistencyError struct{ verifierErrorState }

func NewNotFoundError(message string) *NotFoundError {
	return &NotFoundError{verifierErrorState{message: message}}
}
func (*NotFoundError) ID() string { return "not_found_error" }

func NewConfigError(message string) *ConfigError {
	return &ConfigError{verifierErrorState{message: message}}
}
func (*ConfigError) ID() string { return "config_error" }

func NewParserError(message string, position *vpr.SourcePosition) *ParserError {
	return &ParserError{verifierErrorState{message: message, position: position}}
}
func (*ParserError) ID() string { return "parser_error" }

func NewTypeError(message string, position *vpr.SourcePosition) *TypeError {
	return &TypeError{verifierErrorState{message: message, position: position}}
}
func (*TypeError) ID() string { return "type_error" }

func NewCyclicImportError(message string) *CyclicImportError {
	return &CyclicImportError{verifierErrorState{message: message}}
}
func (*CyclicImportError) ID() string { return "cyclic_import_error" }

func NewDiamondError(message string) *DiamondError {
	return &DiamondError{verifierErrorState{message: message}}
}
func (*DiamondError) ID() string { return "diamond_error" }

func NewTimeoutError(message string) *TimeoutError {
	return &TimeoutError{verifierErrorState{message: message}}
}
func (*TimeoutError) ID() string { return "timeout_error" }

// NewExceptionError is VerifierError.scala:64-68.
func NewExceptionError(pkgID string, throwable error) *ExceptionError {
	message := fmt.Sprintf("Verifying package %s resulted in the exception %s.", pkgID, exceptionMessage(throwable))
	return &ExceptionError{verifierErrorState: verifierErrorState{message: message}, pkgID: pkgID, throwable: throwable}
}

// exceptionMessage is throwable.getMessage as interpolated in VerifierError.scala:67. Error of an
// rt.Throwable is toString, which also has the class name. An rt.Throwable constructed without a
// message has an empty one, where getMessage is null.
func exceptionMessage(throwable error) string {
	t, ok := throwable.(interface{ GetMessage() string })
	if !ok {
		return throwable.Error()
	}
	if message := t.GetMessage(); message != "" {
		return message
	}
	return "null"
}

func (*ExceptionError) ID() string          { return "exception_error" }
func (e *ExceptionError) PackageID() string { return e.pkgID }
func (e *ExceptionError) Throwable() error  { return e.throwable }

func NewConsistencyError(message string, position *vpr.SourcePosition) *ConsistencyError {
	return &ConsistencyError{verifierErrorState{message: message, position: position}}
}
func (*ConsistencyError) ID() string { return "consistency_error" }

type verificationErrorReason interface {
	fmt.Stringer
	ID() string
	Message() string
}

// VerificationErrorReason is the name by which other packages refer to the trait.
type VerificationErrorReason = verificationErrorReason

// The pinned source declares no subclass of VerificationErrorClarification.
type verificationErrorClarification interface {
	fmt.Stringer
	Message() string
}

// VerificationErrorClarification is the name by which other packages refer to the trait.
type VerificationErrorClarification = verificationErrorClarification

type VerificationError interface {
	VerifierError
	Info() *SourceVerifierInfo
	LocalID() string
	LocalMessage() string
	Reasons() []verificationErrorReason
	DueTo(verificationErrorReason) VerificationError
	Details() []verificationErrorClarification
	WithDetail(verificationErrorClarification) VerificationError
}

type verificationErrorCore struct {
	self    VerificationError
	info    *SourceVerifierInfo
	reasons []verificationErrorReason
	details []verificationErrorClarification
	cached  bool
}

func newVerificationErrorCore(self VerificationError, info *SourceVerifierInfo) verificationErrorCore {
	return verificationErrorCore{self: self, info: info}
}

// Position goes through self, because ErrorExtension and UncaughtError override Info.
func (e *verificationErrorCore) Position() *vpr.SourcePosition {
	return e.self.Info().Origin.Position()
}
func (e *verificationErrorCore) Info() *SourceVerifierInfo { return e.info }
func (e *verificationErrorCore) Cached() bool              { return e.cached }
func (e *verificationErrorCore) SetCached(v bool)          { e.cached = v }
func (e *verificationErrorCore) ID() string {
	id := e.self.LocalID()
	for _, r := range e.self.Reasons() {
		id += ":" + r.ID()
	}
	return id
}
func (e *verificationErrorCore) Message() string {
	// Scala evaluates the reason and detail strings before localMessage.
	var reasonsMsg, detailsMsg string
	if len(e.self.Reasons()) != 0 {
		reasonsMsg = "\n"
		for i, r := range e.self.Reasons() {
			if i != 0 {
				reasonsMsg += "\n"
			}
			reasonsMsg += r.String()
		}
	}
	if len(e.self.Details()) != 0 {
		detailsMsg = "\n"
		for i, d := range e.self.Details() {
			if i != 0 {
				detailsMsg += "\n"
			}
			detailsMsg += d.String()
		}
	}
	return e.self.LocalMessage() + ". " + reasonsMsg + detailsMsg
}
func (e *verificationErrorCore) FormattedMessage() string {
	if p := e.self.Position(); p != nil {
		return fmt.Sprintf("<%s:%d:%d> %s", p.File().String(), p.Line(), p.Column(), e.self.Message())
	}
	return e.self.Message()
}
func (e *verificationErrorCore) String() string { return e.self.FormattedMessage() }
func (e *verificationErrorCore) Reasons() []verificationErrorReason {
	return append([]verificationErrorReason(nil), e.reasons...)
}
func (e *verificationErrorCore) DueTo(r verificationErrorReason) VerificationError {
	if r != nil {
		e.reasons = append([]verificationErrorReason{r}, e.reasons...)
	}
	return e.self
}
func (e *verificationErrorCore) Details() []verificationErrorClarification {
	return append([]verificationErrorClarification(nil), e.details...)
}
func (e *verificationErrorCore) WithDetail(d verificationErrorClarification) VerificationError {
	if d != nil {
		e.details = append([]verificationErrorClarification{d}, e.details...)
	}
	return e.self
}

// trimmedTag is info.origin.tag.trim.
func trimmedTag(info *SourceVerifierInfo) string {
	return strings.TrimFunc(info.Origin.Tag(), scalaTrimSpace)
}

// VerifierError.scala:121.
// ErrorExtension wraps another error, whose info, reasons and details it extends.
type ErrorExtension interface {
	VerificationError
	ExtensionID() string
	ExtensionMessage() string
}

type errorExtensionCore struct {
	verificationErrorCore
	extended VerificationError
}

func newErrorExtensionCore(self ErrorExtension, extended VerificationError) errorExtensionCore {
	return errorExtensionCore{verificationErrorCore: newVerificationErrorCore(self, nil), extended: extended}
}

func (e *errorExtensionCore) LocalID() string {
	return e.self.(ErrorExtension).ExtensionID() + ":" + e.extended.LocalID()
}

func (e *errorExtensionCore) LocalMessage() string {
	return e.self.(ErrorExtension).ExtensionMessage() + ". " + e.extended.LocalMessage()
}

func (e *errorExtensionCore) Info() *SourceVerifierInfo { return e.extended.Info() }

func (e *errorExtensionCore) Reasons() []verificationErrorReason {
	return append(e.verificationErrorCore.Reasons(), e.extended.Reasons()...)
}

func (e *errorExtensionCore) Details() []verificationErrorClarification {
	return append(e.verificationErrorCore.Details(), e.extended.Details()...)
}

// VerifierError.scala:132.
type UncaughtError struct {
	verificationErrorCore
	viperError vpr.VerificationError
	infoOpt    rt.Option[*SourceVerifierInfo]
}

func NewUncaughtError(viperError vpr.VerificationError) VerificationError {
	e := &UncaughtError{viperError: viperError}
	e.verificationErrorCore = newVerificationErrorCore(e, nil)
	if info, ok := Source(viperError.OffendingNode()); ok {
		e.infoOpt = rt.Some(info)
	}
	return e
}

func (e *UncaughtError) ViperError() vpr.VerificationError    { return e.viperError }
func (e *UncaughtError) InfoOpt() rt.Option[*SourceVerifierInfo] { return e.infoOpt }

// Info always panics, as in Scala.
func (*UncaughtError) Info() *SourceVerifierInfo {
	util.Violation("Uncaught errors do not have a Gobra source.")
	return nil
}

func (e *UncaughtError) Position() *vpr.SourcePosition {
	if info, ok := e.infoOpt.Unpack(); ok {
		return info.Origin.Position()
	}
	return nil
}

func (*UncaughtError) LocalID() string { return "uncaught_error" }

func (e *UncaughtError) LocalMessage() string {
	return statsStripMargin(fmt.Sprintf(`
       |Encountered an unexpected Viper error. This is a bug. The following information is for debugging purposes:
       |  %s
       |    error is %s
       |    error offending node = %s
       |    error offending node src = %s
       |    reason is %s
       |    reason offending node = %s
       |    reason offending node src = %s
        `,
		e.viperError.ReadableMessage(),
		silverSimpleName(e.viperError),
		rt.Str(e.viperError.OffendingNode()),
		sourceOptionString(e.viperError.OffendingNode()),
		silverSimpleName(e.viperError.Reason()),
		rt.Str(e.viperError.Reason().OffendingNode()),
		sourceOptionString(e.viperError.Reason().OffendingNode())))
}

// silverSimpleName is getClass.getSimpleName of a Silver error or reason. The Go types carry the
// Scala class names; the class of the case object DummyReason is called DummyReason$ on the JVM.
func silverSimpleName(message vpr.ErrorMessage) string {
	if _, ok := message.(*vpr.DummyReasonT); ok {
		return "DummyReason$"
	}
	name := fmt.Sprintf("%T", message)
	return name[strings.LastIndex(name, ".")+1:]
}

// sourceOptionString is the toString of the Option returned by Source.unapply(node).
func sourceOptionString(node vpr.Node) string {
	if info, ok := Source(node); ok {
		return "Some(" + sourceVerifierInfoString(info) + ")"
	}
	return "None"
}

// VerifierError.scala:180.
type PreconditionError struct{ verificationErrorCore }

func NewPreconditionError(info *SourceVerifierInfo) *PreconditionError {
	e := &PreconditionError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*PreconditionError) LocalID() string { return "precondition_error" }

func (e *PreconditionError) LocalMessage() string {
	return "Precondition of call " + TrySrc[*frontend.PInvoke](e.info, " ") + "might not hold"
}

// VerifierError.scala:292.
type MainPreconditionNotEstablished struct{ verificationErrorCore }

func NewMainPreconditionNotEstablished(info *SourceVerifierInfo) *MainPreconditionNotEstablished {
	e := &MainPreconditionNotEstablished{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*MainPreconditionNotEstablished) LocalID() string { return "main_pre_error" }

func (*MainPreconditionNotEstablished) LocalMessage() string {
	return "The precondition of the function " + util.MainFuncName + " might not be established by the initialization code"
}

// VerifierError.scala:298.
type ImportPreconditionNotEstablished struct{ verificationErrorCore }

func NewImportPreconditionNotEstablished(info *SourceVerifierInfo) *ImportPreconditionNotEstablished {
	e := &ImportPreconditionNotEstablished{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*ImportPreconditionNotEstablished) LocalID() string { return "import_pre_error" }

func (*ImportPreconditionNotEstablished) LocalMessage() string {
	return "The import precondition might not be established by the initialization code of the imported package"
}

// VerifierError.scala:304.
type ArrayMakePreconditionError struct{ verificationErrorCore }

func NewArrayMakePreconditionError(info *SourceVerifierInfo) *ArrayMakePreconditionError {
	e := &ArrayMakePreconditionError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*ArrayMakePreconditionError) LocalID() string { return "make_precondition_error" }

func (*ArrayMakePreconditionError) LocalMessage() string {
	return "The provided length might not be smaller or equals to the provided capacity, or length and capacity might not be non-negative"
}

// VerifierError.scala:309.
type ChannelMakePreconditionError struct{ verificationErrorCore }

func NewChannelMakePreconditionError(info *SourceVerifierInfo) *ChannelMakePreconditionError {
	e := &ChannelMakePreconditionError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*ChannelMakePreconditionError) LocalID() string { return "make_precondition_error" }

func (e *ChannelMakePreconditionError) LocalMessage() string {
	return "The provided length to " + trimmedTag(e.info) + " might be negative"
}

// VerifierError.scala:314.
type MatchError struct{ verificationErrorCore }

func NewMatchError(info *SourceVerifierInfo) *MatchError {
	e := &MatchError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*MatchError) LocalID() string { return "match_error" }

func (*MatchError) LocalMessage() string {
	return "The patterns might not match the expression"
}

// VerifierError.scala:319.
type RangeVariableMightNotExistError struct {
	verificationErrorCore
	rangeExpr string
}

func NewRangeVariableMightNotExistError(info *SourceVerifierInfo, rangeExpr string) *RangeVariableMightNotExistError {
	e := &RangeVariableMightNotExistError{rangeExpr: rangeExpr}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*RangeVariableMightNotExistError) LocalID() string { return "range_variable_might_not_exist" }

func (e *RangeVariableMightNotExistError) LocalMessage() string {
	return "Length of range expression '" + e.rangeExpr + "' might be 0"
}

// VerifierError.scala:324.
type NoPermissionToRangeExpressionError struct{ verificationErrorCore }

func NewNoPermissionToRangeExpressionError(info *SourceVerifierInfo) *NoPermissionToRangeExpressionError {
	e := &NoPermissionToRangeExpressionError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*NoPermissionToRangeExpressionError) LocalID() string { return "no_permission_to_range_expression" }

func (*NoPermissionToRangeExpressionError) LocalMessage() string {
	return "Might not have read permission to range expression"
}

// VerifierError.scala:329.
type InsufficientPermissionToRangeExpressionError struct{ verificationErrorCore }

func NewInsufficientPermissionToRangeExpressionError(info *SourceVerifierInfo) *InsufficientPermissionToRangeExpressionError {
	e := &InsufficientPermissionToRangeExpressionError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*InsufficientPermissionToRangeExpressionError) LocalID() string { return "insufficient_permission_to_range_expression" }

func (*InsufficientPermissionToRangeExpressionError) LocalMessage() string {
	return "Range expression should be immutable inside the loop body"
}

// VerifierError.scala:334.
type MapMakePreconditionError struct{ verificationErrorCore }

func NewMapMakePreconditionError(info *SourceVerifierInfo) *MapMakePreconditionError {
	e := &MapMakePreconditionError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*MapMakePreconditionError) LocalID() string { return "make_precondition_error" }

func (e *MapMakePreconditionError) LocalMessage() string {
	return "The provided length to " + trimmedTag(e.info) + " might be negative"
}

// VerifierError.scala:339.
type ShiftPreconditionError struct{ verificationErrorCore }

func NewShiftPreconditionError(info *SourceVerifierInfo) *ShiftPreconditionError {
	e := &ShiftPreconditionError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*ShiftPreconditionError) LocalID() string { return "shift_precondition_error" }

func (e *ShiftPreconditionError) LocalMessage() string {
	return "The shift count in " + trimmedTag(e.info) + " might be negative"
}

// VerifierError.scala:344.
type GeneratedImplementationProofError struct {
	errorExtensionCore
	subT   string
	superT string
}

func NewGeneratedImplementationProofError(subT, superT string, extended VerificationError) *GeneratedImplementationProofError {
	e := &GeneratedImplementationProofError{subT: subT, superT: superT}
	e.errorExtensionCore = newErrorExtensionCore(e, extended)
	return e
}

func (e *GeneratedImplementationProofError) SubT() string   { return e.subT }
func (e *GeneratedImplementationProofError) SuperT() string { return e.superT }

// Extended is the case-class parameter error.
func (e *GeneratedImplementationProofError) Extended() VerificationError { return e.extended }

func (*GeneratedImplementationProofError) ExtensionID() string {
	return "generated_implementation_proof"
}

func (e *GeneratedImplementationProofError) ExtensionMessage() string {
	return "Generated implementation proof (" + e.subT + " implements " + e.superT + ") failed"
}

func (e *GeneratedImplementationProofError) LocalMessage() string {
	switch e.extended.(type) {
	case *PreconditionError:
		return e.ExtensionMessage() + ". Precondition of call to implementation method might not hold"
	case *PostconditionError:
		return e.ExtensionMessage() + ". Postcondition of interface method might not hold"
	default:
		return e.errorExtensionCore.LocalMessage()
	}
}

// VerifierError.scala:354.
type MethodObjectGetterPreconditionError struct{ verificationErrorCore }

func NewMethodObjectGetterPreconditionError(info *SourceVerifierInfo) *MethodObjectGetterPreconditionError {
	e := &MethodObjectGetterPreconditionError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*MethodObjectGetterPreconditionError) LocalID() string { return "method_object_nil_error" }

func (e *MethodObjectGetterPreconditionError) LocalMessage() string {
	return "The receiver of " + e.info.Origin.Tag() + " might be nil"
}

// VerifierError.scala:359.
type SpecImplementationPostconditionError struct {
	verificationErrorCore
	specName string
}

func NewSpecImplementationPostconditionError(info *SourceVerifierInfo, specName string) *SpecImplementationPostconditionError {
	e := &SpecImplementationPostconditionError{specName: specName}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (e *SpecImplementationPostconditionError) SpecName() string { return e.specName }

func (*SpecImplementationPostconditionError) LocalID() string { return "spec_implementation_post_error" }

func (e *SpecImplementationPostconditionError) LocalMessage() string {
	return "Postcondition of spec " + e.specName + " might not hold"
}

// VerifierError.scala:364.
type ChannelReceiveError struct{ verificationErrorCore }

func NewChannelReceiveError(info *SourceVerifierInfo) *ChannelReceiveError {
	e := &ChannelReceiveError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*ChannelReceiveError) LocalID() string { return "receive_error" }

func (e *ChannelReceiveError) LocalMessage() string {
	return "The receive expression " + TrySrc[*frontend.PReceive](e.info, " ") + "might fail"
}

// VerifierError.scala:369.
type ChannelSendError struct{ verificationErrorCore }

func NewChannelSendError(info *SourceVerifierInfo) *ChannelSendError {
	e := &ChannelSendError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*ChannelSendError) LocalID() string { return "send_error" }

func (e *ChannelSendError) LocalMessage() string {
	return "The send expression " + TrySrc[*frontend.PSendStmt](e.info, " ") + "might fail"
}

// VerifierError.scala:379.
type FunctionTerminationError struct{ verificationErrorCore }

func NewFunctionTerminationError(info *SourceVerifierInfo) *FunctionTerminationError {
	e := &FunctionTerminationError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*FunctionTerminationError) LocalID() string { return "pure_function_termination_error" }

func (*FunctionTerminationError) LocalMessage() string {
	return "Pure function might not terminate"
}

// VerifierError.scala:384.
type MethodTerminationError struct{ verificationErrorCore }

func NewMethodTerminationError(info *SourceVerifierInfo) VerificationError {
	e := &MethodTerminationError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*MethodTerminationError) LocalID() string { return "function_termination_error" }

func (*MethodTerminationError) LocalMessage() string {
	return "Function might not terminate"
}

// VerifierError.scala:389.
type LoopTerminationError struct{ verificationErrorCore }

func NewLoopTerminationError(info *SourceVerifierInfo) *LoopTerminationError {
	e := &LoopTerminationError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*LoopTerminationError) LocalID() string { return "loop_termination_error" }

func (e *LoopTerminationError) LocalMessage() string {
	return "The loop " + trimmedTag(e.info) + " might not terminate"
}

// VerifierError.scala:394.
type SIFGotoError struct{ verificationErrorCore }

func NewSIFGotoError(info *SourceVerifierInfo) *SIFGotoError {
	e := &SIFGotoError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*SIFGotoError) LocalID() string { return "sif_goto_error" }

func (e *SIFGotoError) LocalMessage() string {
	return "The side conditions for the goto statement " + trimmedTag(e.info) + " caused by verifying hyper properties might not hold"
}

// VerifierError.scala:399.
type IsInvariantFailedError struct{ verificationErrorCore }

func NewIsInvariantFailedError(info *SourceVerifierInfo) *IsInvariantFailedError {
	e := &IsInvariantFailedError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*IsInvariantFailedError) LocalID() string { return "is_invariant_failed" }

func (e *IsInvariantFailedError) LocalMessage() string {
	return trimmedTag(e.info) + " might not be an invariant"
}

// VerifierError.scala:404.
type InvariantMightBeOpenError struct{ verificationErrorCore }

func NewInvariantMightBeOpenError(info *SourceVerifierInfo) *InvariantMightBeOpenError {
	e := &InvariantMightBeOpenError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*InvariantMightBeOpenError) LocalID() string { return "invariant_already_open" }

func (e *InvariantMightBeOpenError) LocalMessage() string {
	return "Invariant " + trimmedTag(e.info) + " might already be open"
}

// VerifierError.scala:409.
type InvariantNotRestoredError struct{ verificationErrorCore }

func NewInvariantNotRestoredError(info *SourceVerifierInfo) *InvariantNotRestoredError {
	e := &InvariantNotRestoredError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*InvariantNotRestoredError) LocalID() string { return "invariant_not_restored" }

func (e *InvariantNotRestoredError) LocalMessage() string {
	return "Invariant " + trimmedTag(e.info) + " might not have been restored"
}

// VerifierError.scala:420.
type UncaughtReason struct{ viperReason vpr.ErrorReason }

func NewUncaughtReason(viperReason vpr.ErrorReason) *UncaughtReason {
	return &UncaughtReason{viperReason: viperReason}
}

func (r *UncaughtReason) ViperReason() vpr.ErrorReason { return r.viperReason }
func (*UncaughtReason) ID() string                        { return "uncaught_reason" }
func (r *UncaughtReason) String() string                  { return r.Message() }

func (r *UncaughtReason) Message() string {
	return statsStripMargin(fmt.Sprintf(`
       |Encountered an unexpected Viper reason. This is a bug. The following information is for debugging purposes:
       |  %s
       |    error is %s
       |    error offending node = %s
       |    error offending node src = %s
        `,
		r.viperReason.ReadableMessage(),
		silverSimpleName(r.viperReason),
		rt.Str(r.viperReason.OffendingNode()),
		sourceOptionString(r.viperReason.OffendingNode())))
}

// VerifierError.scala:432.
type InsufficientPermissionError struct {
	info *SourceVerifierInfo
}

func NewInsufficientPermissionError(info *SourceVerifierInfo) *InsufficientPermissionError {
	return &InsufficientPermissionError{info: info}
}

func (r *InsufficientPermissionError) Info() *SourceVerifierInfo { return r.info }
func (*InsufficientPermissionError) ID() string                  { return "permission_error" }
func (r *InsufficientPermissionError) String() string            { return r.Message() }

func (r *InsufficientPermissionError) Message() string {
	return "Permission to " + trimmedTag(r.info) + " might not suffice."
}

// VerifierError.scala:437.
type InsufficientPermissionFromTagError struct {
	tag string
}

func NewInsufficientPermissionFromTagError(tag string) *InsufficientPermissionFromTagError {
	return &InsufficientPermissionFromTagError{tag: tag}
}

func (r *InsufficientPermissionFromTagError) Tag() string    { return r.tag }
func (*InsufficientPermissionFromTagError) ID() string       { return "permission_error" }
func (r *InsufficientPermissionFromTagError) String() string { return r.Message() }

func (r *InsufficientPermissionFromTagError) Message() string {
	return "Permission to " + r.tag + " might not suffice."
}

// VerifierError.scala:442.
type AssertionFalseError struct {
	info *SourceVerifierInfo
}

func NewAssertionFalseError(info *SourceVerifierInfo) *AssertionFalseError {
	return &AssertionFalseError{info: info}
}

func (r *AssertionFalseError) Info() *SourceVerifierInfo { return r.info }
func (*AssertionFalseError) ID() string                  { return "assertion_error" }
func (r *AssertionFalseError) String() string            { return r.Message() }

func (r *AssertionFalseError) Message() string {
	return "Assertion " + trimmedTag(r.info) + " might not hold."
}

// VerifierError.scala:447.
type RefutationTrueError struct {
	info *SourceVerifierInfo
}

func NewRefutationTrueError(info *SourceVerifierInfo) *RefutationTrueError {
	return &RefutationTrueError{info: info}
}

func (r *RefutationTrueError) Info() *SourceVerifierInfo { return r.info }
func (*RefutationTrueError) ID() string                  { return "refutation_true_error" }
func (r *RefutationTrueError) String() string            { return r.Message() }

func (r *RefutationTrueError) Message() string {
	return "Assertion " + trimmedTag(r.info) + " definitely holds."
}

// VerifierError.scala:454.
type AssertByProofBodyError struct {
	info *SourceVerifierInfo
}

func NewAssertByProofBodyError(info *SourceVerifierInfo) *AssertByProofBodyError {
	return &AssertByProofBodyError{info: info}
}

func (r *AssertByProofBodyError) Info() *SourceVerifierInfo { return r.info }
func (*AssertByProofBodyError) ID() string                  { return "assert_by_proof_body_error" }
func (r *AssertByProofBodyError) String() string            { return r.Message() }

func (*AssertByProofBodyError) Message() string {
	return "The proof block might not establish the assertion"
}

// VerifierError.scala:459.
type AssertByContraBodyError struct {
	info *SourceVerifierInfo
}

func NewAssertByContraBodyError(info *SourceVerifierInfo) *AssertByContraBodyError {
	return &AssertByContraBodyError{info: info}
}

func (r *AssertByContraBodyError) Info() *SourceVerifierInfo { return r.info }
func (*AssertByContraBodyError) ID() string                  { return "assert_by_contra_body_error" }
func (r *AssertByContraBodyError) String() string            { return r.Message() }

func (*AssertByContraBodyError) Message() string {
	return "The proof block might not derive a contradiction after assuming the negated expression"
}

// VerifierError.scala:464.
type AssignSuchThatNoWitnessError struct {
	info *SourceVerifierInfo
}

func NewAssignSuchThatNoWitnessError(info *SourceVerifierInfo) *AssignSuchThatNoWitnessError {
	return &AssignSuchThatNoWitnessError{info: info}
}

func (r *AssignSuchThatNoWitnessError) Info() *SourceVerifierInfo { return r.info }
func (*AssignSuchThatNoWitnessError) ID() string                  { return "assign_such_that_no_witness_error" }
func (r *AssignSuchThatNoWitnessError) String() string            { return r.Message() }

func (r *AssignSuchThatNoWitnessError) Message() string {
	return "Witness for assertion '" + trimmedTag(r.info) + "' not found."
}

// VerifierError.scala:469.
type SeqIndexExceedsLengthError struct {
	node  *SourceVerifierInfo
	index *SourceVerifierInfo
}

func NewSeqIndexExceedsLengthError(node *SourceVerifierInfo, index *SourceVerifierInfo) *SeqIndexExceedsLengthError {
	return &SeqIndexExceedsLengthError{node: node, index: index}
}

func (r *SeqIndexExceedsLengthError) Node() *SourceVerifierInfo  { return r.node }
func (r *SeqIndexExceedsLengthError) Index() *SourceVerifierInfo { return r.index }
func (*SeqIndexExceedsLengthError) ID() string                   { return "seq_index_exceeds_length_error" }
func (r *SeqIndexExceedsLengthError) String() string             { return r.Message() }

func (r *SeqIndexExceedsLengthError) Message() string {
	return "Index " + trimmedTag(r.index) + " into " + trimmedTag(r.node) + " might exceed sequence length."
}

// VerifierError.scala:474.
type SeqIndexNegativeError struct {
	node  *SourceVerifierInfo
	index *SourceVerifierInfo
}

func NewSeqIndexNegativeError(node *SourceVerifierInfo, index *SourceVerifierInfo) *SeqIndexNegativeError {
	return &SeqIndexNegativeError{node: node, index: index}
}

func (r *SeqIndexNegativeError) Node() *SourceVerifierInfo  { return r.node }
func (r *SeqIndexNegativeError) Index() *SourceVerifierInfo { return r.index }
func (*SeqIndexNegativeError) ID() string                   { return "seq_index_negative_error" }
func (r *SeqIndexNegativeError) String() string             { return r.Message() }

func (r *SeqIndexNegativeError) Message() string {
	return "Index " + trimmedTag(r.index) + " into " + trimmedTag(r.node) + " might be negative."
}

// VerifierError.scala:479.
type MapKeyNotContained struct {
	node  *SourceVerifierInfo
	index *SourceVerifierInfo
}

func NewMapKeyNotContained(node *SourceVerifierInfo, index *SourceVerifierInfo) *MapKeyNotContained {
	return &MapKeyNotContained{node: node, index: index}
}

func (r *MapKeyNotContained) Node() *SourceVerifierInfo  { return r.node }
func (r *MapKeyNotContained) Index() *SourceVerifierInfo { return r.index }
func (*MapKeyNotContained) ID() string                   { return "map_key_not_contained" }
func (r *MapKeyNotContained) String() string             { return r.Message() }

func (r *MapKeyNotContained) Message() string {
	return "Key " + trimmedTag(r.index) + " might not be contained in " + trimmedTag(r.node) + "."
}

// VerifierError.scala:484.
type KeyNotComparableReason struct {
	info *SourceVerifierInfo
}

func NewKeyNotComparableReason(info *SourceVerifierInfo) *KeyNotComparableReason {
	return &KeyNotComparableReason{info: info}
}

func (r *KeyNotComparableReason) Info() *SourceVerifierInfo { return r.info }
func (*KeyNotComparableReason) ID() string                  { return "key_not_comparable_reason" }
func (r *KeyNotComparableReason) String() string            { return r.Message() }

func (r *KeyNotComparableReason) Message() string {
	return "Key in " + trimmedTag(r.info) + " is not comparable."
}

// VerifierError.scala:489.
type RepeatedMapKeyReason struct {
	info *SourceVerifierInfo
}

func NewRepeatedMapKeyReason(info *SourceVerifierInfo) *RepeatedMapKeyReason {
	return &RepeatedMapKeyReason{info: info}
}

func (r *RepeatedMapKeyReason) Info() *SourceVerifierInfo { return r.info }
func (*RepeatedMapKeyReason) ID() string                  { return "repeated_map_key_reason" }
func (r *RepeatedMapKeyReason) String() string            { return r.Message() }

func (r *RepeatedMapKeyReason) Message() string {
	return "Map literal " + trimmedTag(r.info) + " might contain the key twice."
}

// VerifierError.scala:497.
// DivisionByZeroReason has an optional argument, unlike the other reasons, because the source
// information of a division by zero cannot always be retrieved, e.g. in
// src/test/resources/regressions/features/fractional_permissions/fields/fail3.gobra.
type DivisionByZeroReason struct {
	node rt.Option[*SourceVerifierInfo]
}

func NewDivisionByZeroReason(node rt.Option[*SourceVerifierInfo]) *DivisionByZeroReason {
	return &DivisionByZeroReason{node: node}
}

func (r *DivisionByZeroReason) Node() rt.Option[*SourceVerifierInfo] { return r.node }
func (*DivisionByZeroReason) ID() string                             { return "division_by_zero" }
func (r *DivisionByZeroReason) String() string                       { return r.Message() }

func (r *DivisionByZeroReason) Message() string {
	divisor := "expression"
	if info, ok := r.node.Unpack(); ok {
		divisor = trimmedTag(info)
	}
	return "Divisor " + divisor + " might be zero."
}

// VerifierError.scala:502.
type OverflowErrorReason struct {
	node *SourceVerifierInfo
}

func NewOverflowErrorReason(node *SourceVerifierInfo) *OverflowErrorReason {
	return &OverflowErrorReason{node: node}
}

func (r *OverflowErrorReason) Node() *SourceVerifierInfo { return r.node }
func (*OverflowErrorReason) ID() string                  { return "integer_overflow_error" }
func (r *OverflowErrorReason) String() string            { return r.Message() }

func (r *OverflowErrorReason) Message() string {
	return "Expression " + trimmedTag(r.node) + " might cause integer overflow."
}

// VerifierError.scala:507.
type InterfaceReceiverIsNilReason struct {
	node *SourceVerifierInfo
}

func NewInterfaceReceiverIsNilReason(node *SourceVerifierInfo) *InterfaceReceiverIsNilReason {
	return &InterfaceReceiverIsNilReason{node: node}
}

func (r *InterfaceReceiverIsNilReason) Node() *SourceVerifierInfo { return r.node }
func (*InterfaceReceiverIsNilReason) ID() string                  { return "receiver_is_nil_error" }
func (r *InterfaceReceiverIsNilReason) String() string            { return r.Message() }

func (*InterfaceReceiverIsNilReason) Message() string {
	return "The receiver might be nil"
}

// VerifierError.scala:512.
type DynamicValueNotASubtypeReason struct {
	node *SourceVerifierInfo
}

func NewDynamicValueNotASubtypeReason(node *SourceVerifierInfo) *DynamicValueNotASubtypeReason {
	return &DynamicValueNotASubtypeReason{node: node}
}

func (r *DynamicValueNotASubtypeReason) Node() *SourceVerifierInfo { return r.node }
func (*DynamicValueNotASubtypeReason) ID() string                  { return "failed_type_assertion" }
func (r *DynamicValueNotASubtypeReason) String() string            { return r.Message() }

func (*DynamicValueNotASubtypeReason) Message() string {
	return "Dynamic value might not be a subtype of the target type."
}

// VerifierError.scala:517.
type SafeTypeAssertionsToInterfaceNotSucceedingReason struct {
	node *SourceVerifierInfo
}

func NewSafeTypeAssertionsToInterfaceNotSucceedingReason(node *SourceVerifierInfo) *SafeTypeAssertionsToInterfaceNotSucceedingReason {
	return &SafeTypeAssertionsToInterfaceNotSucceedingReason{node: node}
}

func (r *SafeTypeAssertionsToInterfaceNotSucceedingReason) Node() *SourceVerifierInfo { return r.node }
func (*SafeTypeAssertionsToInterfaceNotSucceedingReason) ID() string                  { return "failed_safe_type_assertion" }
func (r *SafeTypeAssertionsToInterfaceNotSucceedingReason) String() string            { return r.Message() }

func (r *SafeTypeAssertionsToInterfaceNotSucceedingReason) Message() string {
	return "The type assertion " + trimmedTag(r.node) + " might fail. Safe type assertions to interfaces must succeed."
}

// VerifierError.scala:522.
type ComparisonOnIncomparableInterfaces struct {
	node *SourceVerifierInfo
}

func NewComparisonOnIncomparableInterfaces(node *SourceVerifierInfo) *ComparisonOnIncomparableInterfaces {
	return &ComparisonOnIncomparableInterfaces{node: node}
}

func (r *ComparisonOnIncomparableInterfaces) Node() *SourceVerifierInfo { return r.node }
func (*ComparisonOnIncomparableInterfaces) ID() string                  { return "incomparable_error" }
func (r *ComparisonOnIncomparableInterfaces) String() string            { return r.Message() }

func (r *ComparisonOnIncomparableInterfaces) Message() string {
	return "Both operands of " + trimmedTag(r.node) + " might not have comparable values."
}

// VerifierError.scala:527.
type SynthesizedAssertionFalseReason struct {
	info *SourceVerifierInfo
}

func NewSynthesizedAssertionFalseReason(info *SourceVerifierInfo) *SynthesizedAssertionFalseReason {
	return &SynthesizedAssertionFalseReason{info: info}
}

func (r *SynthesizedAssertionFalseReason) Info() *SourceVerifierInfo { return r.info }
func (*SynthesizedAssertionFalseReason) ID() string                  { return "assertion_error" }
func (r *SynthesizedAssertionFalseReason) String() string            { return r.Message() }

// Message joins the comments. Scala's reduce throws if there is none.
func (r *SynthesizedAssertionFalseReason) Message() string {
	comments := r.info.Comment()
	if len(comments) == 0 {
		panic(rt.NewThrowableOf("java.lang.UnsupportedOperationException", "empty.reduceLeft"))
	}
	return strings.Join(comments, "; ")
}

// VerifierError.scala:532.
type MagicWandChunkNotFound struct {
	info *SourceVerifierInfo
}

func NewMagicWandChunkNotFound(info *SourceVerifierInfo) *MagicWandChunkNotFound {
	return &MagicWandChunkNotFound{info: info}
}

func (r *MagicWandChunkNotFound) Info() *SourceVerifierInfo { return r.info }
func (*MagicWandChunkNotFound) ID() string                  { return "wand.not.found" }
func (r *MagicWandChunkNotFound) String() string            { return r.Message() }

func (*MagicWandChunkNotFound) Message() string {
	return "Magic wand instance not found."
}

// VerifierError.scala:537.
type NegativePermissionReason struct {
	info *SourceVerifierInfo
}

func NewNegativePermissionReason(info *SourceVerifierInfo) *NegativePermissionReason {
	return &NegativePermissionReason{info: info}
}

func (r *NegativePermissionReason) Info() *SourceVerifierInfo { return r.info }
func (*NegativePermissionReason) ID() string                  { return "negative_permission_error" }
func (r *NegativePermissionReason) String() string            { return r.Message() }

func (r *NegativePermissionReason) Message() string {
	return "Expression " + trimmedTag(r.info) + " might be negative."
}

// VerifierError.scala:542.
type QPAssertionNotInjective struct {
	info *SourceVerifierInfo
}

func NewQPAssertionNotInjective(info *SourceVerifierInfo) *QPAssertionNotInjective {
	return &QPAssertionNotInjective{info: info}
}

func (r *QPAssertionNotInjective) Info() *SourceVerifierInfo { return r.info }
func (*QPAssertionNotInjective) ID() string                  { return "qp_assertion_not_injective" }
func (r *QPAssertionNotInjective) String() string            { return r.Message() }

func (r *QPAssertionNotInjective) Message() string {
	return "Quantified resource " + trimmedTag(r.info) + " might not be injective."
}

// VerifierError.scala:547.
type GoCallPreconditionReason struct {
	node *SourceVerifierInfo
}

func NewGoCallPreconditionReason(node *SourceVerifierInfo) *GoCallPreconditionReason {
	return &GoCallPreconditionReason{node: node}
}

func (r *GoCallPreconditionReason) Node() *SourceVerifierInfo { return r.node }
func (*GoCallPreconditionReason) ID() string                  { return "go_call_precondition_error" }
func (r *GoCallPreconditionReason) String() string            { return r.Message() }

func (r *GoCallPreconditionReason) Message() string {
	return trimmedTag(r.node) + " might not satisfy the precondition of the callee."
}

// VerifierError.scala:552.
type TerminationConditionFalseError struct {
	info *SourceVerifierInfo
}

func NewTerminationConditionFalseError(info *SourceVerifierInfo) *TerminationConditionFalseError {
	return &TerminationConditionFalseError{info: info}
}

func (r *TerminationConditionFalseError) Info() *SourceVerifierInfo { return r.info }
func (*TerminationConditionFalseError) ID() string                  { return "termination_condition_false_error" }
func (r *TerminationConditionFalseError) String() string            { return r.Message() }

func (*TerminationConditionFalseError) Message() string {
	return "Required termination condition might not hold."
}

// VerifierError.scala:557.
type ImplMeasureHigherThanInterfaceReason struct {
	info *SourceVerifierInfo
}

func NewImplMeasureHigherThanInterfaceReason(info *SourceVerifierInfo) *ImplMeasureHigherThanInterfaceReason {
	return &ImplMeasureHigherThanInterfaceReason{info: info}
}

func (r *ImplMeasureHigherThanInterfaceReason) Info() *SourceVerifierInfo { return r.info }
func (*ImplMeasureHigherThanInterfaceReason) ID() string                  { return "term_measure_impl_higher_than_interface" }
func (r *ImplMeasureHigherThanInterfaceReason) String() string            { return r.Message() }

func (*ImplMeasureHigherThanInterfaceReason) Message() string {
	return "The termination measure of this method might exceed the termination measure of the corresponding interface method."
}

// VerifierError.scala:562.
type TupleConditionFalseError struct {
	info *SourceVerifierInfo
}

func NewTupleConditionFalseError(info *SourceVerifierInfo) *TupleConditionFalseError {
	return &TupleConditionFalseError{info: info}
}

func (r *TupleConditionFalseError) Info() *SourceVerifierInfo { return r.info }
func (*TupleConditionFalseError) ID() string                  { return "tuple_condition_false_error" }
func (r *TupleConditionFalseError) String() string            { return r.Message() }

func (*TupleConditionFalseError) Message() string {
	return "Required tuple condition might not hold."
}

// VerifierError.scala:567.
type TupleSimpleFalseError struct {
	info *SourceVerifierInfo
}

func NewTupleSimpleFalseError(info *SourceVerifierInfo) *TupleSimpleFalseError {
	return &TupleSimpleFalseError{info: info}
}

func (r *TupleSimpleFalseError) Info() *SourceVerifierInfo { return r.info }
func (*TupleSimpleFalseError) ID() string                  { return "tuple_simple_false_error" }
func (r *TupleSimpleFalseError) String() string            { return r.Message() }

func (*TupleSimpleFalseError) Message() string {
	return "Termination measure might not decrease or might not be bounded."
}

// VerifierError.scala:572.
type TupleDecreasesFalseError struct {
	info *SourceVerifierInfo
}

func NewTupleDecreasesFalseError(info *SourceVerifierInfo) *TupleDecreasesFalseError {
	return &TupleDecreasesFalseError{info: info}
}

func (r *TupleDecreasesFalseError) Info() *SourceVerifierInfo { return r.info }
func (*TupleDecreasesFalseError) ID() string                  { return "tuple_decreases_false_error" }
func (r *TupleDecreasesFalseError) String() string            { return r.Message() }

func (*TupleDecreasesFalseError) Message() string {
	return "Termination measure might not decrease."
}

// VerifierError.scala:577.
type TupleBoundedFalseError struct {
	info *SourceVerifierInfo
}

func NewTupleBoundedFalseError(info *SourceVerifierInfo) *TupleBoundedFalseError {
	return &TupleBoundedFalseError{info: info}
}

func (r *TupleBoundedFalseError) Info() *SourceVerifierInfo { return r.info }
func (*TupleBoundedFalseError) ID() string                  { return "tuple_bounded_false_error" }
func (r *TupleBoundedFalseError) String() string            { return r.Message() }

func (*TupleBoundedFalseError) Message() string {
	return "Termination measure might not be bounded."
}

// VerifierError.scala:582.
type LabelledStateNotReached struct {
	info *SourceVerifierInfo
}

func NewLabelledStateNotReached(info *SourceVerifierInfo) *LabelledStateNotReached {
	return &LabelledStateNotReached{info: info}
}

func (r *LabelledStateNotReached) Info() *SourceVerifierInfo { return r.info }
func (*LabelledStateNotReached) ID() string                  { return "labelled_state_not_reached" }
func (r *LabelledStateNotReached) String() string            { return r.Message() }

func (r *LabelledStateNotReached) Message() string {
	return "Did not reach labelled state required to evaluate " + trimmedTag(r.info)
}

// VerifierError.scala:587.
type SpecNotImplementedByClosure struct {
	info    *SourceVerifierInfo
	closure string
	spec    string
}

func NewSpecNotImplementedByClosure(info *SourceVerifierInfo, closure string, spec string) *SpecNotImplementedByClosure {
	return &SpecNotImplementedByClosure{info: info, closure: closure, spec: spec}
}

func (r *SpecNotImplementedByClosure) Info() *SourceVerifierInfo { return r.info }
func (r *SpecNotImplementedByClosure) Closure() string           { return r.closure }
func (r *SpecNotImplementedByClosure) Spec() string              { return r.spec }
func (*SpecNotImplementedByClosure) ID() string                  { return "spec_not_implemented" }
func (r *SpecNotImplementedByClosure) String() string            { return r.Message() }

func (r *SpecNotImplementedByClosure) Message() string {
	return r.closure + " might not implement " + r.spec + "."
}

// VerifierError.scala:592.
type SIFGotoNotLowEvent struct {
	info *SourceVerifierInfo
}

func NewSIFGotoNotLowEvent(info *SourceVerifierInfo) *SIFGotoNotLowEvent {
	return &SIFGotoNotLowEvent{info: info}
}

func (r *SIFGotoNotLowEvent) Info() *SourceVerifierInfo { return r.info }
func (*SIFGotoNotLowEvent) ID() string                  { return "sif_goto_not_low_event" }
func (r *SIFGotoNotLowEvent) String() string            { return r.Message() }

func (r *SIFGotoNotLowEvent) Message() string {
	return trimmedTag(r.info) + " might not be executed by both executions."
}
