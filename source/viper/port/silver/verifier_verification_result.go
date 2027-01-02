// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/verifier/VerificationResult.scala

package silver

import (
	"fmt"
	"os"
	"strings"

	"gobra-direct/viper/rt"
)

// VerificationResult describes the outcome of a verification attempt of a Viper program.
type VerificationResult interface {
	Is_VerificationResult()
	TransformedResult() VerificationResult
}

// SuccessT is a successful verification.
type SuccessT struct{ _ byte }

var Success = &SuccessT{}

func (*SuccessT) Is_VerificationResult() {}
func (*SuccessT) String() string         { return "Verification successful." }
func (s *SuccessT) TransformedResult() VerificationResult {
	return s
}

// Failure is a non-successful verification.
//
// errors: The errors encountered during parsing, translation or verification.
type Failure struct {
	errors []AbstractError
    sourceFailure *sourceVerificationFailureOwner
}

func NewFailure(errors []AbstractError) *Failure { return &Failure{errors:errors} }

func (*Failure) Is_VerificationResult()    {}
func (f *Failure) Errors() []AbstractError {if f.sourceFailure!=nil{if _,k:=ScopedSourceVerificationFailureErrors(f);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Verification Failure errors"})}};return f.errors}
func (f *Failure) String() string {
 if f.sourceFailure!=nil{v,k:=sourceVerificationFailureString(f);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Failure formatter"})};return v}
	parts := make([]string, 0, len(f.errors))
	for _, e := range f.errors {
		parts = append(parts, "["+e.FullId()+"] "+e.ReadableMessage())
	}
	return fmt.Sprintf("Verification failed with %d errors:\n  ", len(f.errors)) +
		strings.Join(parts, "\n  ")
}
func (f *Failure) TransformedResult() VerificationResult {
 if f.sourceFailure!=nil{v,k:=sourceVerificationFailureTransformed(f);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Failure transformedResult"})};return v}
	out := make([]AbstractError, 0, len(f.errors))
	for _, e := range f.errors {
		out = append(out, e.TransformedError())
	}
	return NewFailure(out)
}
func (*Failure) ProductPrefix() string    { return "Failure" }
func (f *Failure) ProductElements() []any {if f.sourceFailure!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Failure product held"})};return []any{f.errors}}

// AbstractError is a common super-trait for errors that occur during parsing, translation or verification.
type AbstractError interface {
	Is_AbstractError()
	// Pos is the position where the error occured.
	Pos() Position
	// FullId is a short and unique identifier for this error.
	FullId() string
	// ReadableMessage is a readable message describing the error.
	ReadableMessage() string
	// Cached is the val cached of the trait; false unless an error overrides it.
	Cached() bool
	// Scope is the var scope of the trait.
	Scope() rt.Option[Member]
	SetScope(s rt.Option[Member])
	TransformedError() AbstractError
	String() string
}

// AbstractErrorBase holds the state and default behaviour of the AbstractError trait.
type AbstractErrorBase struct {
	rt.SelfHolder
	scope rt.Option[Member]
}

// InitAbstractErrorBase initialises the trait base with its self reference.
func (b *AbstractErrorBase) InitAbstractErrorBase(self AbstractError) {
	b.InitSelf(self)
}

func (*AbstractErrorBase) Is_AbstractError() {}

// Cached is the default val cached = false.
func (*AbstractErrorBase) Cached() bool { return false }

// Scope is the var scope.
func (b *AbstractErrorBase) Scope() rt.Option[Member] { return b.scope }

// SetScope sets the var scope.
func (b *AbstractErrorBase) SetScope(s rt.Option[Member]) { if e,k:=b.Self().(AbstractVerificationError);k&&sourceVerificationErrorMarked(e){panic(SourceAnnotationInfoUnavailable{Stage:"source verification scope native mutation held"})};if e,k:=b.Self().(*TimeoutOccurred);k&&e!=nil&&e.sourceTimeout!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source timeout native scope mutation held"})};if e,k:=b.Self().(*AbortedExceptionally);k&&e!=nil&&e.sourceAborted!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source aborted native scope mutation held"})};b.scope = s }

// TransformedError is the default: this.
func (b *AbstractErrorBase) TransformedError() AbstractError { return b.Self().(AbstractError) }

// String is the toString of the trait.
func (b *AbstractErrorBase) String() string {
	return AbstractError_String(b.Self().(AbstractError))
}

// AbstractError_String is the toString override of trait AbstractError.
// TODO: Simply looking for pos in message is rather fragile
func AbstractError_String(self AbstractError) string {
 if sourceDiagnosticErrorMarked(self){v,k:=sourceDiagnosticErrorString(self);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source diagnostic String"})};return v}
	msg := self.ReadableMessage()
	posStr := rt.Str(self.Pos())

	s := fmt.Sprintf("%s (%s)", msg, posStr)
	if strings.Contains(msg, posStr) {
		s = msg
	}
	if self.Cached() {
		s += " - cached"
	}
	return s
}

// AbstractError_GetMemberForNode is the protected def getMemberForNode of trait AbstractError.
// This method could be used for implementing the scope filed via an offending node.
// TODO: make scope a mandatory field (do not provide a default value for it).
func AbstractError_GetMemberForNode(self AbstractError, ast *Program, node Node) Member {
	var membersWithThisNode []Member
	for _, m := range ast.Members() {
		if len(Node_DeepCollect(m, func(n Node) (bool, bool) {
			return rt.Equal(n, node), true
		})) > 0 {
			membersWithThisNode = append(membersWithThisNode, m)
		}
	}
	rt.Assert(len(membersWithThisNode) == 1, nil)
	return membersWithThisNode[len(membersWithThisNode)-1]
}

// ParseReport is an abstract class for parser reports; its constructor parameters are unused.
type ParseReport interface {
	AbstractError
	Is_ParseReport()
}

// ParseReportBase is the (stateless) base of the abstract class ParseReport.
type ParseReportBase struct {
	AbstractErrorBase
}

func (*ParseReportBase) Is_ParseReport() {}

// ParseError is a parser error.
type ParseError struct {
 sourceReport *sourceDiagnosticReportOwner
	AbstractErrorBase
	message string
	pos     Position
}

func NewParseError(message string, pos Position) *ParseError {
	x := &ParseError{message: message, pos: pos}
	x.InitAbstractErrorBase(x)
	return x
}

func (*ParseError) Is_ParseReport()   {}
func (e *ParseError) Message() string { return e.message }
func (e *ParseError) Pos() Position   { return e.pos }
func (*ParseError) FullId() string    { return "parser.error" }
func (e *ParseError) ReadableMessage() string {
 if e.sourceReport!=nil{v,k:=sourceDiagnosticReportReadable(e);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source diagnostic readableMessage"})};return v}
	return fmt.Sprintf("Parse error: %s (%s)", e.message, rt.Str(e.pos))
}
func (e *ParseError) ProductPrefix() string  { return "ParseError" }
func (e *ParseError) ProductElements() []any { return []any{e.message, e.pos} }

// ParseWarning is a case class used for treating certain parser reports as non-critical.
type ParseWarning struct {
 sourceReport *sourceDiagnosticReportOwner
	AbstractErrorBase
	message string
	pos     Position
}

func NewParseWarning(message string, pos Position) *ParseWarning {
	x := &ParseWarning{message: message, pos: pos}
	x.InitAbstractErrorBase(x)
	return x
}

func (*ParseWarning) Is_ParseReport()   {}
func (e *ParseWarning) Message() string { return e.message }
func (e *ParseWarning) Pos() Position   { return e.pos }
func (*ParseWarning) FullId() string    { return "parser.warning" }
func (e *ParseWarning) ReadableMessage() string {
 if e.sourceReport!=nil{v,k:=sourceDiagnosticReportReadable(e);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source diagnostic readableMessage"})};return v}
	return fmt.Sprintf("Parse warning: %s (%s)", e.message, rt.Str(e.pos))
}
func (e *ParseWarning) ProductPrefix() string  { return "ParseWarning" }
func (e *ParseWarning) ProductElements() []any { return []any{e.message, e.pos} }

// TypecheckerWarning is a case class used for treating certain type checker reports as non-critical.
type TypecheckerWarning struct {
 sourceReport *sourceDiagnosticReportOwner
	AbstractErrorBase
	message string
	pos     Position
}

func NewTypecheckerWarning(message string, pos Position) *TypecheckerWarning {
	x := &TypecheckerWarning{message: message, pos: pos}
	x.InitAbstractErrorBase(x)
	return x
}

func (e *TypecheckerWarning) Message() string { return e.message }
func (e *TypecheckerWarning) Pos() Position   { return e.pos }
func (*TypecheckerWarning) FullId() string    { return "typechecker.warning" }
func (e *TypecheckerWarning) ReadableMessage() string {
 if e.sourceReport!=nil{v,k:=sourceDiagnosticReportReadable(e);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source diagnostic readableMessage"})};return v}
	return fmt.Sprintf("Type checker warning: %s (%s)", e.message, rt.Str(e.pos))
}
func (e *TypecheckerWarning) ProductPrefix() string  { return "TypecheckerWarning" }
func (e *TypecheckerWarning) ProductElements() []any { return []any{e.message, e.pos} }

// VerifierWarning is a case class used for treating certain verifier reports as non-critical.
type VerifierWarning struct {
	AbstractErrorBase
	message string
	pos     Position
}

func NewVerifierWarning(message string, pos Position) *VerifierWarning {
	x := &VerifierWarning{message: message, pos: pos}
	x.InitAbstractErrorBase(x)
	return x
}

func (e *VerifierWarning) Message() string { return e.message }
func (e *VerifierWarning) Pos() Position   { return e.pos }
func (*VerifierWarning) FullId() string    { return "verifier.warning" }
func (e *VerifierWarning) ReadableMessage() string {
	return fmt.Sprintf("Verifier warning: %s (%s)", e.message, rt.Str(e.pos))
}
func (e *VerifierWarning) ProductPrefix() string  { return "VerifierWarning" }
func (e *VerifierWarning) ProductElements() []any { return []any{e.message, e.pos} }

// ConsistencyError is an error during consistency-checking an AST node.
type ConsistencyError struct {
 sourceConsistency *sourceConsistencyErrorOwner
	AbstractErrorBase
	message string
	pos     Position
}

func NewConsistencyError(message string, pos Position) *ConsistencyError {
	x := &ConsistencyError{message: message, pos: pos}
	x.InitAbstractErrorBase(x)
	return x
}

func (e *ConsistencyError) Message() string { return e.message }
func (e *ConsistencyError) Pos() Position   { return e.pos }
func (*ConsistencyError) FullId() string    { return "consistency.error" }
func (e *ConsistencyError) ReadableMessage() string {
 if e.sourceConsistency!=nil{v,k:=sourceConsistencyReadable(e);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ConsistencyError readableMessage"})};return v}
	return fmt.Sprintf("Consistency error: %s (%s)", e.message, rt.Str(e.pos))
}
func (e *ConsistencyError) ProductPrefix() string  { return "ConsistencyError" }
func (e *ConsistencyError) ProductElements() []any { return []any{e.message, e.pos} }

// TypecheckerError is a typechecker error.
type TypecheckerError struct {
 sourceReport *sourceDiagnosticReportOwner
	AbstractErrorBase
	message string
	pos     Position
}

func NewTypecheckerError(message string, pos Position) *TypecheckerError {
	x := &TypecheckerError{message: message, pos: pos}
	x.InitAbstractErrorBase(x)
	return x
}

func (e *TypecheckerError) Message() string { return e.message }
func (e *TypecheckerError) Pos() Position   { return e.pos }
func (*TypecheckerError) FullId() string    { return "typechecker.error" }
func (e *TypecheckerError) ReadableMessage() string {
 if e.sourceReport!=nil{v,k:=sourceDiagnosticReportReadable(e);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source diagnostic readableMessage"})};return v}
	return fmt.Sprintf("%s (%s)", e.message, rt.Str(e.pos))
}
func (e *TypecheckerError) ProductPrefix() string  { return "TypecheckerError" }
func (e *TypecheckerError) ProductElements() []any { return []any{e.message, e.pos} }

// CliOptionError is an error during command-line option parsing.
type CliOptionError struct {
	AbstractErrorBase
	message string
}

func NewCliOptionError(message string) *CliOptionError {
	x := &CliOptionError{message: message}
	x.InitAbstractErrorBase(x)
	return x
}

func (e *CliOptionError) Message() string         { return e.message }
func (*CliOptionError) Pos() Position             { return NoPosition }
func (*CliOptionError) FullId() string            { return "clioption.error" }
func (e *CliOptionError) ReadableMessage() string { return "Command-line interface: " + e.message }
func (e *CliOptionError) ProductPrefix() string   { return "CliOptionError" }
func (e *CliOptionError) ProductElements() []any  { return []any{e.message} }

// DependencyNotFoundError is an error indicating that a dependency couldn't be found.
type DependencyNotFoundError struct {
	AbstractErrorBase
	message string
}

func NewDependencyNotFoundError(message string) *DependencyNotFoundError {
	x := &DependencyNotFoundError{message: message}
	x.InitAbstractErrorBase(x)
	return x
}

func (e *DependencyNotFoundError) Message() string { return e.message }
func (*DependencyNotFoundError) Pos() Position     { return NoPosition }
func (*DependencyNotFoundError) FullId() string    { return "dependencynotfound.error" }
func (e *DependencyNotFoundError) ReadableMessage() string {
	return "Dependency not found: " + e.message
}
func (e *DependencyNotFoundError) ProductPrefix() string  { return "DependencyNotFoundError" }
func (e *DependencyNotFoundError) ProductElements() []any { return []any{e.message} }

// TimeoutOccurred is a timeout. RFC: [Malte] If we want to be more fine-grained, for example, by having a
// timeout per method/member, or even per proof obligation, then we should
// consider subclassing AbstractVerificationError, or use an Internal error
// in combination with a TimeoutReason.
type TimeoutOccurred struct {
 sourceTimeout *sourceTimeoutErrorOwner
	AbstractErrorBase
	n     int64
	units string
}

func NewTimeoutOccurred(n int64, units string) *TimeoutOccurred {
	x := &TimeoutOccurred{n: n, units: units}
	x.InitAbstractErrorBase(x)
	return x
}

func (e *TimeoutOccurred) N() int64      { return e.n }
func (e *TimeoutOccurred) Units() string { return e.units }
func (*TimeoutOccurred) Pos() Position   { return NoPosition }
func (*TimeoutOccurred) FullId() string  { return "timeout.error" }
func (e *TimeoutOccurred) ReadableMessage() string {
 if e.sourceTimeout!=nil{v,k:=sourceTimeoutReadable(e);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source timeout readable"})};return v}
	return fmt.Sprintf("Timeout occurred after %d %s", e.n, e.units)
}
func (e *TimeoutOccurred) ProductPrefix() string  { return "TimeoutOccurred" }
func (e *TimeoutOccurred) ProductElements() []any { if e.sourceTimeout!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source timeout native product held"})};return []any{e.n, e.units} }

// AbortedExceptionally is a verification aborted by an exception.
type AbortedExceptionally struct {
 sourceAborted *sourceAbortedErrorOwner
	AbstractErrorBase
	cause any
}

func NewAbortedExceptionally(cause any) *AbortedExceptionally {
	x := &AbortedExceptionally{cause: cause}
	x.InitAbstractErrorBase(x)
	return x
}

func (e *AbortedExceptionally) Cause() any   { return e.cause }
func (*AbortedExceptionally) Pos() Position  { return NoPosition }
func (*AbortedExceptionally) FullId() string { return "exceptional.error" }
func (e *AbortedExceptionally) ReadableMessage() string {
 if e.sourceAborted!=nil{v,k:=sourceAbortedReadable(e);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source aborted readable"})};return v}
	// Scala: cause.printStackTrace(), then cause.getStackTrace().tail.head.toString().
	rt.PrintStackTrace(os.Stderr, e.cause)
	top := rt.Head(rt.Tail(rt.StackTraceOf(e.cause)))
	return fmt.Sprintf("Verification aborted exceptionally (%s, %s)", rt.Str(e.cause), top)
}
func (e *AbortedExceptionally) ProductPrefix() string  { return "AbortedExceptionally" }
func (e *AbortedExceptionally) ProductElements() []any { if e.sourceAborted!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source aborted native product held"})};return []any{e.cause} }
