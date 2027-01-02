// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/reporting/Message.scala
// at Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06, blob 81c00947ca927e7df6a5a9f6bf2e55eb99b09c4b.
//
// Package split: Message.scala refers to packages that themselves import reporting, which Go
// forbids. Messages carrying a frontend or internal AST are therefore declared elsewhere:
//   - ParsedInputMessage is in package frontend, whose parser reports it;
//   - TypeCheckSuccessMessage, TypeCheckFailureMessage and TypeCheckDebugMessage are in
//     reporting/context_messages (the first carries a TypeInfo: frontend/info -> frontend ->
//     reporting);
//   - DesugaredMessage and AppliedInternalTransformsMessage, which carry an internal Program
//     (ast/internal -> reporting), are in reporting/context_messages too.
// This file refers to them only through interfaces that do not mention an AST type. Every
// other declaration of Message.scala is in this file.
//
// Translation notes:
//   - Case classes are value structs with exported fields named after the Scala parameters.
//     Type switches must therefore match the value types, not pointers to them.
//   - `val name` and `toString` are the methods Name and String. Members that a sealed trait
//     declares and a case class implements by a parameter are Get* methods, because a Go type
//     cannot have a field and a method of the same name.
//   - Scala's `sealed` spans two Go packages here, so GobraMessage has only exported methods.
//   - Trait-level defaults (toString = name; names "verification_result", "type_check_message" and
//     "simple_message"; TypeCheckMessage's toString) are the *Default* functions below, because a Go
//     interface has no method bodies. Every message of the pinned source overrides them, so no
//     message calls them.
//   - Interpolated Vector[String] renders as Vector(a, b); see VectorString.
//
// The flat Silver package supplies Message, Time, Member, Program and FastPrettyPrinter.
package reporting

import (
    "gobra-direct/util"
	"fmt"
	"reflect"
	"slices"
	"strings"
	"sync"

	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// GobraMessage is the sealed trait of the messages reported by GobraReporter.
type GobraMessage interface {
	fmt.Stringer
	Name() string
}

// GobraMessageDefaultString is GobraMessage's `toString = name` (Message.scala:23).
func GobraMessageDefaultString(m GobraMessage) string { return m.Name() }

// GobraVerificationResultMessage is the sealed trait of messages carrying a verification result.
type GobraVerificationResultMessage interface {
	GobraMessage
	GetResult() VerifierResult
	GetVerifier() string
}

// GobraVerificationResultMessageDefaultName is GobraVerificationResultMessage's name (Message.scala:28).
func GobraVerificationResultMessageDefaultName() string { return "verification_result" }

// VerificationTaskFinishedMessage is reported once a Gobra verification task is finished. It differs
// from GobraOverallFailureMessage and GobraOverallSuccessMessage, since they mark when a backend
// verification job is finished.
type VerificationTaskFinishedMessage struct {
	TaskName string
    scopedLifetime *ScopedStatsTaskLifetime
}

func NewVerificationTaskFinishedMessage(taskName string) VerificationTaskFinishedMessage {
	return VerificationTaskFinishedMessage{TaskName: taskName}
}

// This constructs the same source message for the exact dormant scoped
// request. Only the actual outer verification owner may report it at the
// source TaskFinished branch; no producer or request forces retirement.
func NewScopedVerificationTaskFinishedMessage(lifetime *ScopedStatsTaskLifetime) VerificationTaskFinishedMessage {
    if lifetime==nil{util.Violation("scoped task-finished requires task lifetime")}
    return VerificationTaskFinishedMessage{TaskName:lifetime.taskName,scopedLifetime:lifetime}
}

func (VerificationTaskFinishedMessage) Name() string { return "verification_task_finished" }
func (m VerificationTaskFinishedMessage) String() string {
	return fmt.Sprintf("verification_task_finished(taskName=%s)", m.TaskName)
}

type GobraOverallSuccessMessage struct {
	Verifier string
}

func NewGobraOverallSuccessMessage(verifier string) GobraOverallSuccessMessage {
	return GobraOverallSuccessMessage{Verifier: verifier}
}

func (GobraOverallSuccessMessage) Name() string              { return "overall_success_message" }
func (GobraOverallSuccessMessage) GetResult() VerifierResult { return Success }
func (m GobraOverallSuccessMessage) GetVerifier() string     { return m.Verifier }
func (m GobraOverallSuccessMessage) String() string {
	return fmt.Sprintf("overall_success_message(verifier=%s)", m.Verifier)
}

type GobraOverallFailureMessage struct {
	Verifier string
	Result   VerifierResult
}

func NewGobraOverallFailureMessage(verifier string, result VerifierResult) GobraOverallFailureMessage {
	return GobraOverallFailureMessage{Verifier: verifier, Result: result}
}

func (GobraOverallFailureMessage) Name() string                { return "overall_failure_message" }
func (m GobraOverallFailureMessage) GetResult() VerifierResult { return m.Result }
func (m GobraOverallFailureMessage) GetVerifier() string       { return m.Verifier }
func (m GobraOverallFailureMessage) String() string {
	return fmt.Sprintf("overall_failure_message(verifier=%s, failure=%s)", m.Verifier, verifierResultString(m.Result))
}

// GobraEntityResultMessage is the sealed trait of verification results of a single Viper member.
type GobraEntityResultMessage interface {
	GobraVerificationResultMessage
	GetEntity() vpr.Member
	GetConcerning() *SourceVerifierInfo
	GetCached() bool
}

type GobraEntitySuccessMessage struct {
    scopedLifetime *ScopedStatsTaskLifetime
	TaskName   string
	Verifier   string
	Entity     vpr.Member
	Concerning *SourceVerifierInfo
	Time       vpr.Time
	Cached     bool
}

func NewGobraEntitySuccessMessage(taskName, verifier string, entity vpr.Member, concerning *SourceVerifierInfo, time vpr.Time, cached bool) GobraEntitySuccessMessage {
	return GobraEntitySuccessMessage{TaskName: taskName, Verifier: verifier, Entity: entity, Concerning: concerning, Time: time, Cached: cached}
}

func (m GobraEntitySuccessMessage) withScopedStatsLifetime(lifetime *ScopedStatsTaskLifetime) GobraEntitySuccessMessage {
    if (lifetime!=nil&&lifetime.taskName!=m.TaskName)||(m.scopedLifetime!=nil&&m.scopedLifetime!=lifetime){util.Violation("scoped entity success task mismatch")}
    m.scopedLifetime=lifetime
    return m
}

func (GobraEntitySuccessMessage) Name() string                         { return "entity_success_message" }
func (GobraEntitySuccessMessage) GetResult() VerifierResult            { return Success }
func (m GobraEntitySuccessMessage) GetVerifier() string                { return m.Verifier }
func (m GobraEntitySuccessMessage) GetEntity() vpr.Member              { return m.Entity }
func (m GobraEntitySuccessMessage) GetConcerning() *SourceVerifierInfo { return m.Concerning }
func (m GobraEntitySuccessMessage) GetCached() bool                    { return m.Cached }
func (m GobraEntitySuccessMessage) String() string {
	return fmt.Sprintf("entity_success_message(taskName=%s, verifier=%s, concerning=%s, cached=%t)",
		m.TaskName, m.Verifier, sourceVerifierInfoString(m.Concerning), m.Cached)
}

type GobraEntityFailureMessage struct {
    scopedLifetime *ScopedStatsTaskLifetime
	TaskName   string
	Verifier   string
	Entity     vpr.Member
	Concerning *SourceVerifierInfo
	Result     VerifierResult
	Time       vpr.Time
	Cached     bool
}

func NewGobraEntityFailureMessage(taskName, verifier string, entity vpr.Member, concerning *SourceVerifierInfo, result VerifierResult, time vpr.Time, cached bool) GobraEntityFailureMessage {
	return GobraEntityFailureMessage{TaskName: taskName, Verifier: verifier, Entity: entity, Concerning: concerning, Result: result, Time: time, Cached: cached}
}

func (m GobraEntityFailureMessage) withScopedStatsLifetime(lifetime *ScopedStatsTaskLifetime) GobraEntityFailureMessage {
    if (lifetime!=nil&&lifetime.taskName!=m.TaskName)||(m.scopedLifetime!=nil&&m.scopedLifetime!=lifetime){util.Violation("scoped entity failure task mismatch")}
    m.scopedLifetime=lifetime
    return m
}

func (GobraEntityFailureMessage) Name() string                         { return "entity_failure_message" }
func (m GobraEntityFailureMessage) GetResult() VerifierResult          { return m.Result }
func (m GobraEntityFailureMessage) GetVerifier() string                { return m.Verifier }
func (m GobraEntityFailureMessage) GetEntity() vpr.Member              { return m.Entity }
func (m GobraEntityFailureMessage) GetConcerning() *SourceVerifierInfo { return m.Concerning }
func (m GobraEntityFailureMessage) GetCached() bool                    { return m.Cached }
func (m GobraEntityFailureMessage) String() string {
	return fmt.Sprintf("entity_failure_message(taskName=%s, verifier=%s, concerning=%s, failure=%s, cached=%t)",
		m.TaskName, m.Verifier, sourceVerifierInfoString(m.Concerning), verifierResultString(m.Result), m.Cached)
}

type ChoppedProgressMessage struct {
	Status  int
	Total   int
	TaskIdx int
}

func NewChoppedProgressMessage(status, total, taskIdx int) ChoppedProgressMessage {
	return ChoppedProgressMessage{Status: status, Total: total, TaskIdx: taskIdx}
}

func (ChoppedProgressMessage) Name() string { return "chopped_progress_message" }
func (m ChoppedProgressMessage) String() string {
	return fmt.Sprintf("%s(progress=%d/%d,taskId=%d)", m.Name(), m.Status, m.Total, m.TaskIdx)
}

type PreprocessedInputMessage struct {
	Input               string
	PreprocessedContent func() string
}

func NewPreprocessedInputMessage(input string, preprocessedContent func() string) PreprocessedInputMessage {
	return PreprocessedInputMessage{Input: input, PreprocessedContent: preprocessedContent}
}

func (PreprocessedInputMessage) Name() string { return "preprocessed_input_message" }
func (m PreprocessedInputMessage) String() string {
	return fmt.Sprintf("preprocessed_input_message(file=%s)", m.Input)
}

type ParserErrorMessage struct {
	Input  *rt.Path
	Result []*ParserError
}

func NewParserErrorMessage(input *rt.Path, result []*ParserError) ParserErrorMessage {
	return ParserErrorMessage{Input: input, Result: slices.Clone(result)}
}

func (ParserErrorMessage) Name() string { return "parser_error_message" }

// String has the source's unbalanced parenthesis after the file.
func (m ParserErrorMessage) String() string {
	return fmt.Sprintf("parser_error_message(file=%s), errors=%s)", rt.Str(m.Input), CommaSeparated(m.Result))
}

// TypeCheckMessage is the sealed trait of type-checking messages. Its cases are in context_messages.
// Scala's `ast: () => PPackage` is the field Ast of each case; here it is only visible formatted:
// GetAstFormatted returns `() => ast().formatted`. The package must not be computed before that
// function is called.
type TypeCheckMessage interface {
	GobraMessage
	GetInputs() []string
	GetAstFormatted() func() string
}

// TypeCheckMessageDefaultName is TypeCheckMessage's name (Message.scala:114).
func TypeCheckMessageDefaultName() string { return "type_check_message" }

// TypeCheckMessageDefaultString is TypeCheckMessage's toString (Message.scala:118-119).
func TypeCheckMessageDefaultString(m TypeCheckMessage) string {
	return fmt.Sprintf("type_check_message(files=%s)", VectorString(m.GetInputs()))
}

// GeneratedViperMessage must be created by NewGeneratedViperMessage, which sets up its lazy val.
type GeneratedViperMessage struct {
    scopedLifetime *ScopedStatsTaskLifetime
	TaskName        string
	Inputs          []string
	VprAst          func() *vpr.Program
	Backtrack       func() BackTrackInfo
	vprAstFormatted *lazyString
}

func NewGeneratedViperMessage(taskName string, inputs []string, vprAst func() *vpr.Program, backtrack func() BackTrackInfo) GeneratedViperMessage {
	return GeneratedViperMessage{TaskName: taskName, Inputs: slices.Clone(inputs), VprAst: vprAst, Backtrack: backtrack, vprAstFormatted: formattedVprAst(vprAst)}
}

// Attach only the actual source request identity. Preserve all original
// lazy values and metadata (including the formatted AST memo).
func (m GeneratedViperMessage) WithScopedStatsLifetime(lifetime *ScopedStatsTaskLifetime) GeneratedViperMessage {
    if (lifetime!=nil&&lifetime.taskName!=m.TaskName)||(m.scopedLifetime!=nil&&m.scopedLifetime!=lifetime){util.Violation("scoped generated Viper task mismatch")}
    m.scopedLifetime=lifetime
    return m
}

func (GeneratedViperMessage) Name() string { return "generated_viper_message" }
func (m GeneratedViperMessage) String() string {
	return fmt.Sprintf("generated_viper_message(taskName=%s, files=%s)", m.TaskName, VectorString(m.Inputs))
}

// VprAstFormatted is `lazy val vprAstFormatted`.
func (m GeneratedViperMessage) VprAstFormatted() string { return m.vprAstFormatted.get() }

type TransformerFailureMessage struct {
	Inputs []string
	Result []VerifierError
}

func NewTransformerFailureMessage(inputs []string, result []VerifierError) TransformerFailureMessage {
	return TransformerFailureMessage{Inputs: slices.Clone(inputs), Result: slices.Clone(result)}
}

func (TransformerFailureMessage) Name() string { return "transformer_failure_message" }
func (m TransformerFailureMessage) String() string {
	return fmt.Sprintf("transformer_failure_message(files=%s, failures=%s)", VectorString(m.Inputs), CommaSeparated(m.Result))
}

// ChoppedViperMessage must be created by NewChoppedViperMessage, which sets up its lazy val.
type ChoppedViperMessage struct {
	Inputs          []string
	Idx             int
	VprAst          func() *vpr.Program
	Backtrack       func() BackTrackInfo
	vprAstFormatted *lazyString
}

func NewChoppedViperMessage(inputs []string, idx int, vprAst func() *vpr.Program, backtrack func() BackTrackInfo) ChoppedViperMessage {
	return ChoppedViperMessage{Inputs: slices.Clone(inputs), Idx: idx, VprAst: vprAst, Backtrack: backtrack, vprAstFormatted: formattedVprAst(vprAst)}
}

func (ChoppedViperMessage) Name() string { return "chopped_viper_message" }
func (m ChoppedViperMessage) String() string {
	return fmt.Sprintf("chopped_viper_message(file=%s)", VectorString(m.Inputs))
}

// VprAstFormatted is `lazy val vprAstFormatted`.
func (m ChoppedViperMessage) VprAstFormatted() string { return m.vprAstFormatted.get() }

// SIFEncodedViperMessage must be created by NewSIFEncodedViperMessage, which sets up its lazy val.
type SIFEncodedViperMessage struct {
	TaskName        string
	Inputs          []string
	VprAst          func() *vpr.Program
	vprAstFormatted *lazyString
}

func NewSIFEncodedViperMessage(taskName string, inputs []string, vprAst func() *vpr.Program) SIFEncodedViperMessage {
	return SIFEncodedViperMessage{TaskName: taskName, Inputs: slices.Clone(inputs), VprAst: vprAst, vprAstFormatted: formattedVprAst(vprAst)}
}

func (SIFEncodedViperMessage) Name() string { return "SIF_encoded_viper_message" }
func (m SIFEncodedViperMessage) String() string {
	return fmt.Sprintf("%s(taskName=%s, files=%s)", m.Name(), m.TaskName, VectorString(m.Inputs))
}

// VprAstFormatted is `lazy val vprAstFormatted`.
func (m SIFEncodedViperMessage) VprAstFormatted() string { return m.vprAstFormatted.get() }

type RawMessage struct {
	Msg vpr.Message
}

func NewRawMessage(msg vpr.Message) RawMessage { return RawMessage{Msg: msg} }

func (RawMessage) Name() string { return "raw_message" }
func (m RawMessage) String() string {
	return fmt.Sprintf("raw_message(msg=%s)", m.Msg.String())
}

// SimpleMessage is the abstract class of messages that contain just one text field.
type SimpleMessage interface {
	GobraMessage
	GetText() string
}

// SimpleMessageDefaultName is SimpleMessage's name (Message.scala:208).
func SimpleMessageDefaultName() string { return "simple_message" }

type CopyrightReport struct {
	Text string
}

func NewCopyrightReport(text string) CopyrightReport { return CopyrightReport{Text: text} }

func (CopyrightReport) Name() string      { return "copyright_report" }
func (m CopyrightReport) GetText() string { return m.Text }
func (m CopyrightReport) String() string  { return fmt.Sprintf("copyright_report(text=%s)", m.Text) }

var (
	_ GobraMessage                   = VerificationTaskFinishedMessage{}
	_ GobraVerificationResultMessage = GobraOverallSuccessMessage{}
	_ GobraVerificationResultMessage = GobraOverallFailureMessage{}
	_ GobraEntityResultMessage       = GobraEntitySuccessMessage{}
	_ GobraEntityResultMessage       = GobraEntityFailureMessage{}
	_ GobraMessage                   = ChoppedProgressMessage{}
	_ GobraMessage                   = PreprocessedInputMessage{}
	_ GobraMessage                   = ParserErrorMessage{}
	_ GobraMessage                   = GeneratedViperMessage{}
	_ GobraMessage                   = TransformerFailureMessage{}
	_ GobraMessage                   = ChoppedViperMessage{}
	_ GobraMessage                   = SIFEncodedViperMessage{}
	_ GobraMessage                   = RawMessage{}
	_ SimpleMessage                  = CopyrightReport{}
)

// ---- lazy vals ---------------------------------------------------------------------------------

// lazyString is a Scala lazy val: computed on first access, at most once, and retried by the next
// access if the initializer panics. Copies of a message share it.
type lazyString struct {
	mu   sync.Mutex
	done bool
	init func() string
	val  string
}

func (l *lazyString) get() string {
	l.mu.Lock()
	defer l.mu.Unlock()
	if !l.done {
		l.val = l.init()
		l.done = true
	}
	return l.val
}

func formattedVprAst(vprAst func() *vpr.Program) *lazyString {
	return &lazyString{init: func() string { return vpr.FastPrettyPrinter.Pretty2(vprAst()) }}
}

// ---- toString of interpolated values -----------------------------------------------------------

// VectorString is Vector[String].toString.
func VectorString(elems []string) string { return "Vector(" + strings.Join(elems, ", ") + ")" }

// CommaSeparated is `v.map(_.toString).mkString(",")`.
func CommaSeparated[E fmt.Stringer](elems []E) string {
	out := make([]string, len(elems))
	for i, elem := range elems {
		out[i] = elem.String()
	}
	return strings.Join(out, ",")
}

// verifierResultString is VerifierResult.toString, as generated for its case objects and class.
func verifierResultString(result VerifierResult) string {
	switch r := result.(type) {
	case success:
		return "Success"
	case aborted:
		return "Aborted"
	case skipped:
		return "Skipped"
	case Failure:
		errs := make([]string, len(r.errors))
		for i, err := range r.errors {
			errs[i] = err.String()
		}
		return "Failure(" + VectorString(errs) + ")"
	default:
		panic(fmt.Sprintf("unmatched VerifierResult %T", result))
	}
}

// sourceVerifierInfoString is the case-class toString of Source.Verifier.Info.
func sourceVerifierInfoString(info *SourceVerifierInfo) string {
	return fmt.Sprintf("Info(%s,%s,%s,%s)", rt.Str(info.PNode), rt.Str(info.Node),
		originString(info.Origin), VectorString(info.Comment()))
}

func originString(origin AbstractOrigin) string {
	switch o := origin.(type) {
	case Origin:
		pos := "null"
		if o.Pos != nil {
			pos = o.Pos.String()
		}
		return fmt.Sprintf("Origin(%s,%s)", pos, o.SourceTag)
	case *Origin:
		return originString(*o)
	case AnnotatedOrigin:
		return fmt.Sprintf("AnnotatedOrigin(%s,%s)", originString(o.Origin), annotationString(o.Annotation))
	case *AnnotatedOrigin:
		return originString(*o)
	default:
		panic(fmt.Sprintf("unmatched AbstractOrigin %T", origin))
	}
}

// annotationString is Annotation.toString. The port uses annotations both by value and by pointer.
func annotationString(annotation Annotation) string {
	v := reflect.ValueOf(annotation)
	if v.Kind() == reflect.Pointer {
		v = v.Elem()
	}
	switch a := v.Interface().(type) {
	// case objects
	case OverflowCheckAnnotation, ReceiverNotNilCheckAnnotation, ImportPreNotEstablished, MainPreNotEstablished,
		LoopInvariantNotEstablishedAnnotation:
		return v.Type().Name()
	// case classes
	case NoPermissionToRangeExpressionAnnotation, InsufficientPermissionToRangeExpressionAnnotation,
		InvalidImplTermMeasureAnnotation, IsInvariantAnnotation, InvariantMightBeOpenAnnotation,
		InvariantNotRestoredAnnotation:
		return v.Type().Name() + "()"
	case AutoImplProofAnnotation:
		return fmt.Sprintf("AutoImplProofAnnotation(%s,%s)", a.SubT, a.SuperT)
	// Not a case class: Object.toString, i.e. class name and identity hash. As on the JVM, the
	// hash is an arbitrary number that differs between runs; here it is derived from NewError.
	case OverwriteErrorAnnotation:
		return fmt.Sprintf("viper.gobra.reporting.Source$OverwriteErrorAnnotation@%x", uint32(reflect.ValueOf(a.NewError).Pointer()))
	default:
		panic(fmt.Sprintf("unmatched Annotation %T", annotation))
	}
}
