// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/verifier/VerificationError.scala

package silver

import (
	"fmt"
	"strconv"
	"strings"

	"gobra-direct/viper/deps/fastparse"
	"gobra-direct/viper/rt"
)

/*
  IMPORTANT:
  After changing this file, please edit the corresponding JSON convertors in:
   viper/server/frontends/http/jsonWriters/ViperIDEProtocol.scala
   https://github.com/viperproject/viperserver
*/

// ModelEntry is the sealed trait of model entries.
type ModelEntry interface {
	Is_ModelEntry()
}

// ValueEntry is the sealed trait of value entries.
type ValueEntry interface {
	ModelEntry
	Is_ValueEntry()
}

// UnspecifiedEntryT is the case object UnspecifiedEntry.
type UnspecifiedEntryT struct{ _ byte }

var UnspecifiedEntry = &UnspecifiedEntryT{}

func (*UnspecifiedEntryT) Is_ModelEntry() {}
func (*UnspecifiedEntryT) Is_ValueEntry() {}
func (*UnspecifiedEntryT) String() string { return "#unspecified" }
func (*UnspecifiedEntryT) ProductPrefix() string {
	return "UnspecifiedEntry"
}
func (*UnspecifiedEntryT) ProductElements() []any { return nil }

// ConstantEntry is the case class ConstantEntry(value).
type ConstantEntry struct {
	value string
}

func NewConstantEntry(value string) *ConstantEntry { return &ConstantEntry{value: value} }

func (*ConstantEntry) Is_ModelEntry()           {}
func (*ConstantEntry) Is_ValueEntry()           {}
func (x *ConstantEntry) Value() string          { return x.value }
func (x *ConstantEntry) String() string         { return x.value }
func (*ConstantEntry) ProductPrefix() string    { return "ConstantEntry" }
func (x *ConstantEntry) ProductElements() []any { return []any{x.value} }

// ApplicationEntry is the case class ApplicationEntry(name, arguments).
type ApplicationEntry struct {
	name      string
	arguments []ValueEntry
}

func NewApplicationEntry(name string, arguments []ValueEntry) *ApplicationEntry {
	return &ApplicationEntry{name: name, arguments: arguments}
}

func (*ApplicationEntry) Is_ModelEntry()            {}
func (*ApplicationEntry) Is_ValueEntry()            {}
func (x *ApplicationEntry) Name() string            { return x.name }
func (x *ApplicationEntry) Arguments() []ValueEntry { return x.arguments }
func (x *ApplicationEntry) String() string {
	return "(" + x.name + " " + rt.MkString(x.arguments, "", " ", "") + ")"
}
func (*ApplicationEntry) ProductPrefix() string { return "ApplicationEntry" }
func (x *ApplicationEntry) ProductElements() []any {
	return []any{x.name, x.arguments}
}

// MapEntry is the case class MapEntry(options, default).
type MapEntry struct {
	options  rt.Map[[]ValueEntry, ValueEntry]
	default_ ValueEntry
}

func NewMapEntry(options rt.Map[[]ValueEntry, ValueEntry], default_ ValueEntry) *MapEntry {
	return &MapEntry{options: options, default_: default_}
}

func (*MapEntry) Is_ModelEntry()                              {}
func (x *MapEntry) Options() rt.Map[[]ValueEntry, ValueEntry] { return x.options }
func (x *MapEntry) Default() ValueEntry                       { return x.default_ }
func (x *MapEntry) String() string {
	if x.options.NonEmpty() {
		parts := make([]string, 0)
		for _, o := range x.options.Entries() {
			parts = append(parts, "    "+rt.MkString(o.F1, "", " ", "")+" -> "+rt.Str(o.F2))
		}
		return "{\n" + strings.Join(parts, "\n") + "\n    else -> " + rt.Str(x.default_) + "\n}"
	}
	return "{\n    " + rt.Str(x.default_) + "\n}"
}
func (*MapEntry) ProductPrefix() string { return "MapEntry" }
func (x *MapEntry) ProductElements() []any {
	return []any{x.options, x.default_}
}

// ResolveFunctionDefinition tries to parse this entry as a function definition, e.g.
//
//	name -> {  (or
//	               (and (= (:var 0) v1) (= (:var 1) v2))
//	               (and (= (:var 0) v3) (= (:var 1) v4))
//	            )
//	}
//
// If this succeeds, converts the entry to the "normal" form
//
//	name -> {
//	  v1 v2 -> true
//	  v3 v4 -> true
//	  else -> false
//	}
//
// Otherwise returns the original entry unchanged.
func (x *MapEntry) ResolveFunctionDefinition() *MapEntry {
	if _, isApp := x.default_.(*ApplicationEntry); x.options.IsEmpty() && isApp {
		vvs, ok := x.ParseArgConstraintDisjunction(x.default_).Unpack()
		if !ok {
			return x
		}
		m := rt.EmptyMap[[]ValueEntry, ValueEntry]()
		for _, args := range vvs {
			m = m.Updated(args, NewConstantEntry("true"))
		}
		return NewMapEntry(m, NewConstantEntry("false"))
	}
	return x
}

func (x *MapEntry) ParseArgConstraintDisjunction(e ValueEntry) rt.Option[[][]ValueEntry] {
	if app, ok := e.(*ApplicationEntry); ok && app.name == "or" {
		args := rt.Map1(app.arguments, x.ParseArgConstraintConjunction)
		if rt.Forall(args, func(a rt.Option[[]ValueEntry]) bool { return a.IsDefined() }) {
			return rt.Some(rt.FlattenOptions(args))
		}
		return rt.None[[][]ValueEntry]()
	}
	if vs, ok := x.ParseArgConstraintConjunction(e).Unpack(); ok {
		return rt.Some([][]ValueEntry{vs})
	}
	return rt.None[[][]ValueEntry]()
}

func (x *MapEntry) ParseArgConstraintConjunction(ae ValueEntry) rt.Option[[]ValueEntry] {
	if app, ok := ae.(*ApplicationEntry); ok && app.name == "and" {
		args := rt.Map1(app.arguments, x.ParseSingleArgConstraint)
		if !rt.Forall(args, func(a rt.Option[rt.Tuple2[string, ValueEntry]]) bool { return a.IsDefined() }) {
			return rt.None[[]ValueEntry]()
		}
		// We expect the arguments in the order 0, 1, ..., n-1; if we get something else, reject.
		// TODO: Find out if this order is always guaranteed,
		indices, values := rt.Unzip(rt.FlattenOptions(args))
		for i, index := range indices { // indices != (0 until indices.size).map(_.toString)
			if index != strconv.Itoa(i) {
				return rt.None[[]ValueEntry]()
			}
		}
		return rt.Some(values)
	}
	if p, ok := x.ParseSingleArgConstraint(ae).Unpack(); ok && p.F1 == "0" {
		return rt.Some([]ValueEntry{p.F2})
	}
	return rt.None[[]ValueEntry]()
}

func (x *MapEntry) ParseSingleArgConstraint(ae ValueEntry) rt.Option[rt.Tuple2[string, ValueEntry]] {
	if app, ok := ae.(*ApplicationEntry); ok && app.name == "=" && len(app.arguments) == 2 {
		if lhs, ok := app.arguments[0].(*ApplicationEntry); ok && lhs.name == ":var" && len(lhs.arguments) == 1 {
			if index, ok := lhs.arguments[0].(*ConstantEntry); ok {
				return rt.Some(rt.T2(index.value, app.arguments[1]))
			}
		}
	}
	return rt.None[rt.Tuple2[string, ValueEntry]]()
}

// Model is the case class Model(entries).
type Model struct {
	entries rt.Map[string, ModelEntry]
}

func NewModel(entries rt.Map[string, ModelEntry]) *Model { return &Model{entries: entries} }

func (x *Model) Entries() rt.Map[string, ModelEntry] { return x.entries }
func (x *Model) String() string {
	parts := make([]string, 0)
	for _, e := range x.entries.Entries() {
		parts = append(parts, e.F1+" -> "+rt.Str(e.F2))
	}
	return strings.Join(parts, "\n")
}
func (*Model) ProductPrefix() string    { return "Model" }
func (x *Model) ProductElements() []any { return []any{x.entries} }

// Counterexample is the trait Counterexample.
type Counterexample interface {
	Is_Counterexample()
	Model() *Model
	String() string
}

// SimpleCounterexample is the case class SimpleCounterexample(model).
type SimpleCounterexample struct {
	model *Model
}

func NewSimpleCounterexample(model *Model) *SimpleCounterexample {
	return &SimpleCounterexample{model: model}
}

func (*SimpleCounterexample) Is_Counterexample()       {}
func (x *SimpleCounterexample) Model() *Model          { return x.model }
func (x *SimpleCounterexample) String() string         { return rt.Str(x.model) }
func (*SimpleCounterexample) ProductPrefix() string    { return "SimpleCounterexample" }
func (x *SimpleCounterexample) ProductElements() []any { return []any{x.model} }

// CounterexampleTransformer is the trait CounterexampleTransformer.
type CounterexampleTransformer interface {
	Is_CounterexampleTransformer()
	F() func(Counterexample) Counterexample
}

// counterexampleTransformerImpl is the anonymous class inside CounterexampleTransformer.apply.
type counterexampleTransformerImpl struct {
	f func(Counterexample) Counterexample
}

func (*counterexampleTransformerImpl) Is_CounterexampleTransformer() {}
func (x *counterexampleTransformerImpl) F() func(Counterexample) Counterexample {
	return x.f
}

// CounterexampleTransformerObjT is the object CounterexampleTransformer.
type CounterexampleTransformerObjT struct{ _ byte }

var CounterexampleTransformerObj = &CounterexampleTransformerObjT{}

// Apply is CounterexampleTransformer.apply(ff).
func (*CounterexampleTransformerObjT) Apply(ff func(Counterexample) Counterexample) CounterexampleTransformer {
	return &counterexampleTransformerImpl{f: ff}
}

// ModelObjT is the object Model.
type ModelObjT struct{ _ byte }

var ModelObj = &ModelObjT{}

// Apply is the object Model's apply(modelString: String): Model.
func (*ModelObjT) Apply(modelString string) *Model {
	r := fastparse.Parse(modelString, ModelParser.Model(), FastParserCompanion.Whitespace(), false, 0)
	if r.IsSuccess() {
		return r.Value()
	}
	panic(rt.NewException(r.Failure().String()))
}

// ErrorMessage is the trait ErrorMessage.
type ErrorMessage interface {
	Is_ErrorMessage()
	Id() string
	OffendingNode() ErrorNode
	Pos() Position
	ReadableMessage() string
	// WithNode is ErrorMessage.withNode(offendingNode = this.offendingNode).
	// Should consider refactoring as a transformer, if/once we make the error message structure recursive
	WithNode(offendingNode ErrorNode) ErrorMessage
	// IsExpected is ErrorMessage.isExpected.
	IsExpected() bool
}

// errorMessageIsExpected is the default member isExpected of the trait ErrorMessage:
// check if the offendingNode contains any `FailureExpectedInfo` info tags
func errorMessageIsExpected(self ErrorMessage) bool {
	if i, ok := self.OffendingNode().(Infoed); ok {
		return Info_GetUniqueInfo[FailureExpectedInfo](i.Info()).IsDefined()
	}
	return false
}

// VerificationError is the sealed trait VerificationError extends AbstractError with ErrorMessage.
type VerificationError interface {
	AbstractError
	ErrorMessage
	Is_VerificationError()
	Reason() ErrorReason
	// ReadableMessage2 is readableMessage(withId, withPosition).
	ReadableMessage2(withId bool, withPosition bool) string
	LoggableMessage() string
	FullId() string
	FailureContexts() []FailureContext
	SetFailureContexts(fcs []FailureContext)
}

// VerificationErrorBase holds the state and default behaviour of the trait VerificationError.
type VerificationErrorBase struct {
	AbstractErrorBase
	failureContexts []FailureContext
}

// InitVerificationErrorBase initialises the trait base with its self reference.
func (b *VerificationErrorBase) InitVerificationErrorBase(self VerificationError) {
	b.InitAbstractErrorBase(self)
}

func (*VerificationErrorBase) Is_VerificationError() {}
func (*VerificationErrorBase) Is_ErrorMessage()      {}

// IsExpected is ErrorMessage.isExpected.
func (b *VerificationErrorBase) IsExpected() bool {
 if x,k:=b.Self().(*AssertFailed);k&&x.sourceAssertFailed!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"selected AssertFailed native isExpected held"})}
	return errorMessageIsExpected(b.Self().(ErrorMessage))
}

// ReadableMessage is the override def readableMessage of VerificationError.
func (b *VerificationErrorBase) ReadableMessage() string {
	self := b.Self().(VerificationError)
 if x,k:=self.(AbstractVerificationError);k&&sourceVerificationErrorMarked(x){v,k:=sourceVerificationReadable(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source verification readableMessage"})};return v}
	msg := self.ReadableMessage2(false, true)
	if len(self.FailureContexts()) == 0 {
		return msg
	}
	parts := make([]string, 0, len(self.FailureContexts()))
	for _, e := range self.FailureContexts() {
		parts = append(parts, e.String())
	}
	return msg + "\n" + strings.Join(parts, "\n")
}

// LoggableMessage is VerificationError.loggableMessage.
func (b *VerificationErrorBase) LoggableMessage() string {
	self := b.Self().(VerificationError)
 if x,k:=self.(AbstractVerificationError);k&&sourceVerificationErrorMarked(x){v,k:=sourceVerificationLoggable(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source verification loggableMessage"})};return v}
	s := self.FullId() + "-" + rt.Str(self.Pos())
	if self.Cached() {
		s += "-cached"
	}
	return s
}

// FullId is VerificationError.fullId = s"$id:${reason.id}".
func (b *VerificationErrorBase) FullId() string {
	self := b.Self().(VerificationError)
	return self.Id() + ":" + self.Reason().Id()
}

// FailureContexts is the var failureContexts of VerificationError.
// TODO: make immutable
func (b *VerificationErrorBase) FailureContexts() []FailureContext {
 if x,k:=b.Self().(*AssertFailed);k&&x.sourceAssertFailed!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"selected AssertFailed native contexts getter held"})}
 return b.failureContexts
}

// SetFailureContexts sets the var failureContexts.
func (b *VerificationErrorBase) SetFailureContexts(fcs []FailureContext) {
 if x,k:=b.Self().(*AssertFailed);k&&x.sourceAssertFailed!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"selected AssertFailed native contexts setter held"})}
	b.failureContexts = fcs
}

// FailureContext is the trait FailureContext.
type FailureContext interface {
	Is_FailureContext()
	CounterExample() rt.Option[Counterexample]
	String() string
}

// ErrorNode is the type alias errors.ErrorNode = Node with Positioned with TransformableErrors with Rewritable.
type ErrorNode interface {
	Node
	Positioned
	TransformableErrors
}

// DummyNodeT is the case object DummyNode: used when an error/reason has no sensible node to use.
type DummyNodeT struct {
	NodeBase
	_ byte
}

// DummyNode is the singleton value of the case object DummyNode.
var DummyNode = newDummyNodeT()

func newDummyNodeT() *DummyNodeT {
	x := &DummyNodeT{}
	x.InitSelf(x)
	return x
}

func (*DummyNodeT) Is_Node()                {}
func (*DummyNodeT) Pos() Position           { return NoPosition }
func (*DummyNodeT) Info() Info              { return NoInfo }
func (*DummyNodeT) ErrT() ErrorTrafo        { return NoTrafos }
func (*DummyNodeT) Is_TransformableErrors() {}
func (x *DummyNodeT) TransformError(e AbstractVerificationError) AbstractVerificationError {
	return TransformableErrors_TransformError(x, e)
}
func (x *DummyNodeT) TransformReason(e ErrorReason) ErrorReason {
	return TransformableErrors_TransformReason(x, e)
}
func (x *DummyNodeT) TransformNode(n ErrorNode) ErrorNode {
	return TransformableErrors_TransformNode(x, n)
}
func (*DummyNodeT) ProductPrefix() string  { return "DummyNode" }
func (*DummyNodeT) ProductElements() []any { return nil }

// DummyReasonT is the case object DummyReason: used when an error has no sensible reason.
type DummyReasonT struct {
	AbstractErrorReasonBase
	_ byte
}

// DummyReason is the singleton value of the case object DummyReason.
var DummyReason = newDummyReasonT()

func newDummyReasonT() *DummyReasonT {
	x := &DummyReasonT{}
	x.InitSelf(x)
	return x
}

func (*DummyReasonT) Id() string               { return "?" }
func (*DummyReasonT) ReadableMessage() string  { return "?" }
func (*DummyReasonT) OffendingNode() ErrorNode { return DummyNode }
func (x *DummyReasonT) WithNode(offendingNode ErrorNode) ErrorMessage {
	return DummyReason
}
func (*DummyReasonT) ProductPrefix() string  { return "DummyReason" }
func (*DummyReasonT) ProductElements() []any { return nil }

// ErrorReason is the sealed trait ErrorReason extends ErrorMessage.
type ErrorReason interface {
	ErrorMessage
	Is_ErrorReason()
}

// PartialVerificationError is the trait PartialVerificationError.
type PartialVerificationError interface {
	Is_PartialVerificationError()
	F() func(ErrorReason) VerificationError
	DueTo(reason ErrorReason) VerificationError
	WithReasonNodeTransformed(t func(ErrorNode) ErrorNode) PartialVerificationError
	String() string
}

// PartialVerificationErrorBase holds the default members of the trait.
type PartialVerificationErrorBase struct {
	rt.SelfHolder
 sourcePredicatePartial *sourcePredicatePartialOwner
 sourceAssertPartial *sourceAssertPartialOwner
 sourceFunctionPartial *sourceFunctionPartialOwner
	toString rt.Lazy[string]
}

func (*PartialVerificationErrorBase) Is_PartialVerificationError() {}

// DueTo is PartialVerificationError.dueTo(reason).
func (b *PartialVerificationErrorBase) DueTo(reason ErrorReason) VerificationError {
 b.requireOrdinaryPredicatePartial()
	return b.Self().(PartialVerificationError).F()(reason)
}

// WithReasonNodeTransformed is PartialVerificationError.withReasonNodeTransformed(t): apply a transformation to the
// node attached to the eventually-supplied error reason (note: not currently to other parameters, nor to the node
// attached to the error itself)
func (b *PartialVerificationErrorBase) WithReasonNodeTransformed(t func(ErrorNode) ErrorNode) PartialVerificationError {
 b.requireOrdinaryPredicatePartial()
	f := b.Self().(PartialVerificationError).F()
	return PartialVerificationErrorObj.Apply(func(r ErrorReason) VerificationError {
		return f(rt.As[ErrorReason](r.WithNode(t(r.OffendingNode()))))
	})
}

// String is the lazy val toString = f(DummyReason).readableMessage(true, true) of PartialVerificationError.
func (b *PartialVerificationErrorBase) String() string {
 b.requireOrdinaryPredicatePartial()
	return b.toString.Get(func() string {
		return b.Self().(PartialVerificationError).F()(DummyReason).ReadableMessage2(true, true)
	})
}

// partialVerificationErrorImpl is the anonymous class inside PartialVerificationError.apply.
type partialVerificationErrorImpl struct {
	PartialVerificationErrorBase
	f func(ErrorReason) VerificationError
}

func (x *partialVerificationErrorImpl) F() func(ErrorReason) VerificationError { x.requireOrdinaryPredicatePartial();return x.f }

// PartialVerificationErrorObjT is the object PartialVerificationError.
type PartialVerificationErrorObjT struct{ _ byte }

var PartialVerificationErrorObj = &PartialVerificationErrorObjT{}

// Apply is PartialVerificationError.apply(ff).
// Note: the apply method is used here to instantiate the kind of PartialVerificationError, not to apply it to an
// ErrorReason (for which we have dueTo(..))
func (*PartialVerificationErrorObjT) Apply(ff func(ErrorReason) VerificationError) PartialVerificationError {
	x := &partialVerificationErrorImpl{f: ff}
	x.InitSelf(x)
	return x
}

// NullPartialVerificationErrorT is the case object NullPartialVerificationError.
type NullPartialVerificationErrorT struct {
	PartialVerificationErrorBase
	_ byte
}

// NullPartialVerificationError is the singleton value of the case object NullPartialVerificationError.
var NullPartialVerificationError = newNullPartialVerificationErrorT()

func newNullPartialVerificationErrorT() *NullPartialVerificationErrorT {
	x := &NullPartialVerificationErrorT{}
	x.InitSelf(x)
	return x
}

func (*NullPartialVerificationErrorT) F() func(ErrorReason) VerificationError {
	return func(ErrorReason) VerificationError { return nil }
}
func (*NullPartialVerificationErrorT) ProductPrefix() string  { return "NullPartialVerificationError" }
func (*NullPartialVerificationErrorT) ProductElements() []any { return nil }

// AbstractVerificationError is the sealed abstract class AbstractVerificationError extends VerificationError.
type AbstractVerificationError interface {
	VerificationError
	Is_AbstractVerificationError()
	// Text is the protected def text.
	Text() string
	WithReason(reason ErrorReason) AbstractVerificationError
}

// AbstractVerificationErrorBase holds the shared members of AbstractVerificationError.
type AbstractVerificationErrorBase struct {
	VerificationErrorBase
}

func (*AbstractVerificationErrorBase) Is_AbstractVerificationError() {}

// Pos is def pos = offendingNode.pos.
func (b *AbstractVerificationErrorBase) Pos() Position {
	return b.Self().(AbstractVerificationError).OffendingNode().Pos()
}

// ReadableMessage2 is AbstractVerificationError.readableMessage(withId, withPosition).
func (b *AbstractVerificationErrorBase) ReadableMessage2(withId bool, withPosition bool) string {
	self := b.Self().(AbstractVerificationError)
 if sourceVerificationErrorMarked(self){v,k:=sourceVerificationReadable2(self,withId,withPosition);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source verification readableMessage2"})};return v}
	idStr := ""
	if withId {
		idStr = "[" + self.FullId() + "] "
	}
	posStr := ""
	if withPosition {
		posStr = " (" + rt.Str(self.Pos()) + ")"
	}
	return fmt.Sprintf("%s%s %s%s", idStr, self.Text(), self.Reason().ReadableMessage(), posStr)
}

// TransformedError is AbstractVerificationError.transformedError(): transform the error back
// according to the specified error transformations.
func (b *AbstractVerificationErrorBase) TransformedError() AbstractError {
	self := b.Self().(AbstractVerificationError)
 if sourceVerificationErrorMarked(self){v,k:=sourceTransformedSelectedError(self);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source transformed verification error"})};return v}
	errorT := self.OffendingNode().TransformError(self)
	reasonT := errorT.Reason().OffendingNode().TransformReason(errorT.Reason())
	res := errorT.WithReason(reasonT)
	res.SetFailureContexts(self.FailureContexts())
	return res
}

// String is the override def toString = readableMessage(true, true) + (if (cached) " - cached" else "")
func (b *AbstractVerificationErrorBase) String() string {
	self := b.Self().(AbstractVerificationError)
 if sourceVerificationErrorMarked(self){v,k:=sourceVerificationErrorString(self);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source verification String"})};return v}
	s := self.ReadableMessage2(true, true)
	if self.Cached() {
		s += " - cached"
	}
	return s
}

// ExtensionAbstractVerificationError is the abstract class ExtensionAbstractVerificationError.
type ExtensionAbstractVerificationError interface {
	AbstractVerificationError
	Is_ExtensionAbstractVerificationError()
}

// AbstractErrorReason is the sealed abstract class AbstractErrorReason extends ErrorReason.
type AbstractErrorReason interface {
	ErrorReason
	Is_AbstractErrorReason()
	Pos() Position
}

// AbstractErrorReasonBase holds the shared members of AbstractErrorReason.
type AbstractErrorReasonBase struct {
	rt.SelfHolder
}

func (*AbstractErrorReasonBase) Is_AbstractErrorReason() {}
func (*AbstractErrorReasonBase) Is_ErrorReason()         {}
func (*AbstractErrorReasonBase) Is_ErrorMessage()        {}

// IsExpected is ErrorMessage.isExpected.
func (b *AbstractErrorReasonBase) IsExpected() bool {
	return errorMessageIsExpected(b.Self().(ErrorMessage))
}

// Pos is def pos = offendingNode.pos.
func (b *AbstractErrorReasonBase) Pos() Position {
	return b.Self().(AbstractErrorReason).OffendingNode().Pos()
}

// String is the override def toString = readableMessage.
func (b *AbstractErrorReasonBase) String() string {
	return b.Self().(AbstractErrorReason).ReadableMessage()
}

// ExtensionAbstractErrorReason is the abstract class ExtensionAbstractErrorReason.
type ExtensionAbstractErrorReason interface {
	AbstractErrorReason
	Is_ExtensionAbstractErrorReason()
}

// ErrorsT is the object errors.
type ErrorsT struct{ _ byte }

// Errors is the singleton value of object errors.
var Errors = &ErrorsT{}

// Internal is the case class errors.Internal(offendingNode, reason, cached).
type Internal struct {
	AbstractVerificationErrorBase
 sourceSiliconInternal *sourceSiliconInternalOwner
	offendingNode ErrorNode
	reason        ErrorReason
	cached        bool
}

func NewInternal(offendingNode ErrorNode, reason ErrorReason, cached bool) *Internal {
	x := &Internal{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*Internal) Is_ErrorMessage()                   {}
func (x *Internal) OffendingNode() ErrorNode { return x.offendingNode }
func (x *Internal) Reason() ErrorReason      { return x.reason }
func (x *Internal) Cached() bool             { return x.cached }
func (*Internal) Id() string                 { return "internal" }
func (*Internal) Text() string               { return "An internal error occurred." }
func (x *Internal) WithNode(offendingNode ErrorNode) ErrorMessage {
 if x.sourceSiliconInternal!=nil{if !sourceSiliconInternalKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Internal owner"})};v,k:=sourceNewSiliconInternal(offendingNode,x.reason,x.cached);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Internal withNode"})};return v}
	return NewInternal(offendingNode, x.reason, x.cached)
}
func (x *Internal) WithReason(r ErrorReason) AbstractVerificationError {
 if x.sourceSiliconInternal!=nil{if !sourceSiliconInternalKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Internal owner"})};v,k:=sourceNewSiliconInternal(x.offendingNode,r,x.cached);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Internal withReason"})};return v}
	return NewInternal(x.offendingNode, r, x.cached)
}
func (*Internal) ProductPrefix() string { return "Internal" }
func (x *Internal) ProductElements() []any {
 if x.sourceSiliconInternal!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Internal product held"})}
	return []any{x.offendingNode, x.reason, x.cached}
}

// Internal is def Internal(reason: ErrorReason): Internal.
// internal errors can be created with dummy nodes
func (*ErrorsT) Internal(reason ErrorReason) *Internal {
	return NewInternal(DummyNode, reason, false)
}

// Internal2 is def Internal(offendingNode: ErrorNode = DummyNode): PartialVerificationError.
func (*ErrorsT) Internal2(offendingNode ErrorNode) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewInternal(offendingNode, reason, false)
	})
}

// AssignmentFailed is the case class errors.AssignmentFailed.
type AssignmentFailed struct {
	AbstractVerificationErrorBase
	offendingNode AbstractAssign
	reason        ErrorReason
	cached        bool
}

func NewAssignmentFailed(offendingNode AbstractAssign, reason ErrorReason, cached bool) *AssignmentFailed {
	x := &AssignmentFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*AssignmentFailed) Is_ErrorMessage()                   {}
func (x *AssignmentFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *AssignmentFailed) Reason() ErrorReason      { return x.reason }
func (x *AssignmentFailed) Cached() bool             { return x.cached }
func (*AssignmentFailed) Id() string                 { return "assignment.failed" }
func (*AssignmentFailed) Text() string               { return "Assignment might fail." }
func (x *AssignmentFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewAssignmentFailed(offendingNode.(AbstractAssign), x.reason, x.cached)
}
func (x *AssignmentFailed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewAssignmentFailed(x.offendingNode, r, x.cached)
}
func (*AssignmentFailed) ProductPrefix() string { return "AssignmentFailed" }
func (x *AssignmentFailed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// AssignmentFailed is object errors.AssignmentFailed(offendingNode).
func (*ErrorsT) AssignmentFailed(offendingNode AbstractAssign) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewAssignmentFailed(offendingNode, reason, false)
	})
}

// CallFailed is the case class errors.CallFailed(offendingNode: MethodCall, reason, cached).
type CallFailed struct {
	AbstractVerificationErrorBase
	offendingNode *MethodCall
	reason        ErrorReason
	cached        bool
}

func NewCallFailed(offendingNode *MethodCall, reason ErrorReason, cached bool) *CallFailed {
	x := &CallFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*CallFailed) Is_ErrorMessage()                   {}
func (x *CallFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *CallFailed) Reason() ErrorReason      { return x.reason }
func (x *CallFailed) Cached() bool             { return x.cached }
func (*CallFailed) Id() string                 { return "call.failed" }
func (*CallFailed) Text() string               { return "Method call might fail." }
func (x *CallFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewCallFailed(offendingNode.(*MethodCall), x.reason, x.cached)
}
func (x *CallFailed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewCallFailed(x.offendingNode, r, x.cached)
}
func (*CallFailed) ProductPrefix() string { return "CallFailed" }
func (x *CallFailed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// CallFailed is object errors.CallFailed(offendingNode).
func (*ErrorsT) CallFailed(offendingNode *MethodCall) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewCallFailed(offendingNode, reason, false)
	})
}

// ContractNotWellformed is the case class errors.ContractNotWellformed(offendingNode: Exp, reason, cached).
type ContractNotWellformed struct {
	AbstractVerificationErrorBase
	offendingNode Exp
	reason        ErrorReason
	cached        bool
}

func NewContractNotWellformed(offendingNode Exp, reason ErrorReason, cached bool) *ContractNotWellformed {
	x := &ContractNotWellformed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*ContractNotWellformed) Is_ErrorMessage()                   {}
func (x *ContractNotWellformed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *ContractNotWellformed) Reason() ErrorReason      { return x.reason }
func (x *ContractNotWellformed) Cached() bool             { return x.cached }
func (*ContractNotWellformed) Id() string                 { return "not.wellformed" }
func (*ContractNotWellformed) Text() string               { return "Contract might not be well-formed." }
func (x *ContractNotWellformed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewContractNotWellformed(offendingNode.(Exp), x.reason, x.cached)
}
func (x *ContractNotWellformed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewContractNotWellformed(x.offendingNode, r, x.cached)
}
func (*ContractNotWellformed) ProductPrefix() string { return "ContractNotWellformed" }
func (x *ContractNotWellformed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// ContractNotWellformed is object errors.ContractNotWellformed(offendingNode).
func (*ErrorsT) ContractNotWellformed(offendingNode Exp) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewContractNotWellformed(offendingNode, reason, false)
	})
}

// PreconditionInCallFalse is the case class errors.PreconditionInCallFalse(offendingNode: MethodCall, reason, cached).
type PreconditionInCallFalse struct {
	AbstractVerificationErrorBase
	offendingNode *MethodCall
	reason        ErrorReason
	cached        bool
}

func NewPreconditionInCallFalse(offendingNode *MethodCall, reason ErrorReason, cached bool) *PreconditionInCallFalse {
	x := &PreconditionInCallFalse{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*PreconditionInCallFalse) Is_ErrorMessage()                   {}
func (x *PreconditionInCallFalse) OffendingNode() ErrorNode { return x.offendingNode }
func (x *PreconditionInCallFalse) Reason() ErrorReason      { return x.reason }
func (x *PreconditionInCallFalse) Cached() bool             { return x.cached }
func (*PreconditionInCallFalse) Id() string                 { return "call.precondition" }
func (x *PreconditionInCallFalse) Text() string {
	return "The precondition of method " + x.offendingNode.MethodName() + " might not hold."
}
func (x *PreconditionInCallFalse) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewPreconditionInCallFalse(offendingNode.(*MethodCall), x.reason, x.cached)
}
func (x *PreconditionInCallFalse) WithReason(r ErrorReason) AbstractVerificationError {
	return NewPreconditionInCallFalse(x.offendingNode, r, x.cached)
}
func (*PreconditionInCallFalse) ProductPrefix() string { return "PreconditionInCallFalse" }
func (x *PreconditionInCallFalse) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// PreconditionInCallFalse is object errors.PreconditionInCallFalse(offendingNode).
func (*ErrorsT) PreconditionInCallFalse(offendingNode *MethodCall) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewPreconditionInCallFalse(offendingNode, reason, false)
	})
}

// PreconditionInAppFalse is the case class errors.PreconditionInAppFalse(offendingNode: FuncApp, reason, cached).
type PreconditionInAppFalse struct {
 sourcePrecondition *sourcePreconditionErrorOwner
	AbstractVerificationErrorBase
	offendingNode *FuncApp
	reason        ErrorReason
	cached        bool
}

func NewPreconditionInAppFalse(offendingNode *FuncApp, reason ErrorReason, cached bool) *PreconditionInAppFalse {
	x := &PreconditionInAppFalse{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*PreconditionInAppFalse) Is_ErrorMessage()                   {}
func (x *PreconditionInAppFalse) OffendingNode() ErrorNode { return x.offendingNode }
func (x *PreconditionInAppFalse) Reason() ErrorReason      { return x.reason }
func (x *PreconditionInAppFalse) Cached() bool             { return x.cached }
func (*PreconditionInAppFalse) Id() string                 { return "application.precondition" }
func (x *PreconditionInAppFalse) Text() string {
 if x.sourcePrecondition!=nil{if !sourcePreconditionErrorKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Precondition error text"})};return x.sourcePrecondition.text}
	return "Precondition of function " + x.offendingNode.Funcname() + " might not hold."
}
func (x *PreconditionInAppFalse) WithNode(offendingNode ErrorNode) ErrorMessage {
 if x.sourcePrecondition!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source Precondition error native copy held"})}
	return NewPreconditionInAppFalse(offendingNode.(*FuncApp), x.reason, x.cached)
}
func (x *PreconditionInAppFalse) WithReason(r ErrorReason) AbstractVerificationError {
 if x.sourcePrecondition!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source Precondition error native copy held"})}
	return NewPreconditionInAppFalse(x.offendingNode, r, x.cached)
}
func (*PreconditionInAppFalse) ProductPrefix() string { return "PreconditionInAppFalse" }
func (x *PreconditionInAppFalse) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// PreconditionInAppFalse is object errors.PreconditionInAppFalse(offendingNode).
func (*ErrorsT) PreconditionInAppFalse(offendingNode *FuncApp) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewPreconditionInAppFalse(offendingNode, reason, false)
	})
}

// ErrorWrapperWithExampleTransformer is the case class errors.ErrorWrapperWithExampleTransformer(wrappedError, transformer).
type ErrorWrapperWithExampleTransformer struct {
	AbstractVerificationErrorBase
	wrappedError AbstractVerificationError
	transformer  CounterexampleTransformer
}

func NewErrorWrapperWithExampleTransformer(wrappedError AbstractVerificationError, transformer CounterexampleTransformer) *ErrorWrapperWithExampleTransformer {
	x := &ErrorWrapperWithExampleTransformer{wrappedError: wrappedError, transformer: transformer}
	x.InitSelf(x)
	return x
}

func (*ErrorWrapperWithExampleTransformer) Is_ErrorMessage() {}
func (x *ErrorWrapperWithExampleTransformer) WrappedError() AbstractVerificationError {
	return x.wrappedError
}
func (x *ErrorWrapperWithExampleTransformer) Transformer() CounterexampleTransformer {
	return x.transformer
}
func (x *ErrorWrapperWithExampleTransformer) Id() string { return x.wrappedError.Id() }
func (*ErrorWrapperWithExampleTransformer) Text() string {
	return "Wrapped error, should be unwrapped"
}
func (x *ErrorWrapperWithExampleTransformer) OffendingNode() ErrorNode {
	return x.wrappedError.OffendingNode()
}
func (x *ErrorWrapperWithExampleTransformer) Reason() ErrorReason { return x.wrappedError.Reason() }
func (x *ErrorWrapperWithExampleTransformer) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewErrorWrapperWithExampleTransformer(x.wrappedError.WithNode(offendingNode).(AbstractVerificationError), x.transformer)
}
func (x *ErrorWrapperWithExampleTransformer) WithReason(r ErrorReason) AbstractVerificationError {
	return NewErrorWrapperWithExampleTransformer(x.wrappedError.WithReason(r), x.transformer)
}
func (x *ErrorWrapperWithExampleTransformer) ReadableMessage2(withId bool, withPosition bool) string {
	return x.wrappedError.ReadableMessage2(withId, withPosition)
}
func (*ErrorWrapperWithExampleTransformer) ProductPrefix() string {
	return "ErrorWrapperWithExampleTransformer"
}
func (x *ErrorWrapperWithExampleTransformer) ProductElements() []any {
	return []any{x.wrappedError, x.transformer}
}

// ErrorWrapperWithExampleTransformer is object errors.ErrorWrapperWithExampleTransformer(pve, transformer).
func (*ErrorsT) ErrorWrapperWithExampleTransformer(pve PartialVerificationError, transformer CounterexampleTransformer) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewErrorWrapperWithExampleTransformer(pve.F()(reason).(AbstractVerificationError), transformer)
	})
}

// ExhaleFailed is the case class errors.ExhaleFailed(offendingNode: Exhale, reason, cached).
type ExhaleFailed struct {
	AbstractVerificationErrorBase
	offendingNode *Exhale
	reason        ErrorReason
	cached        bool
}

func NewExhaleFailed(offendingNode *Exhale, reason ErrorReason, cached bool) *ExhaleFailed {
	x := &ExhaleFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*ExhaleFailed) Is_ErrorMessage()                   {}
func (x *ExhaleFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *ExhaleFailed) Reason() ErrorReason      { return x.reason }
func (x *ExhaleFailed) Cached() bool             { return x.cached }
func (*ExhaleFailed) Id() string                 { return "exhale.failed" }
func (*ExhaleFailed) Text() string               { return "Exhale might fail." }
func (x *ExhaleFailed) Pos() Position            { return x.offendingNode.Exp().Pos() }
func (x *ExhaleFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewExhaleFailed(offendingNode.(*Exhale), x.reason, x.cached)
}
func (x *ExhaleFailed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewExhaleFailed(x.offendingNode, r, x.cached)
}
func (*ExhaleFailed) ProductPrefix() string { return "ExhaleFailed" }
func (x *ExhaleFailed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// ExhaleFailed is object errors.ExhaleFailed(offendingNode).
func (*ErrorsT) ExhaleFailed(offendingNode *Exhale) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewExhaleFailed(offendingNode, reason, false)
	})
}

// InhaleFailed is the case class errors.InhaleFailed(offendingNode: Inhale, reason, cached).
type InhaleFailed struct {
	AbstractVerificationErrorBase
	offendingNode *Inhale
	reason        ErrorReason
	cached        bool
}

func NewInhaleFailed(offendingNode *Inhale, reason ErrorReason, cached bool) *InhaleFailed {
	x := &InhaleFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*InhaleFailed) Is_ErrorMessage()                   {}
func (x *InhaleFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *InhaleFailed) Reason() ErrorReason      { return x.reason }
func (x *InhaleFailed) Cached() bool             { return x.cached }
func (*InhaleFailed) Id() string                 { return "inhale.failed" }
func (*InhaleFailed) Text() string               { return "Inhale might fail." }
func (x *InhaleFailed) Pos() Position            { return x.offendingNode.Exp().Pos() }
func (x *InhaleFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewInhaleFailed(offendingNode.(*Inhale), x.reason, x.cached)
}
func (x *InhaleFailed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewInhaleFailed(x.offendingNode, r, x.cached)
}
func (*InhaleFailed) ProductPrefix() string { return "InhaleFailed" }
func (x *InhaleFailed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// InhaleFailed is object errors.InhaleFailed(offendingNode).
func (*ErrorsT) InhaleFailed(offendingNode *Inhale) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewInhaleFailed(offendingNode, reason, false)
	})
}

// IfFailed is the case class errors.IfFailed(offendingNode: Exp, reason, cached).
type IfFailed struct {
	AbstractVerificationErrorBase
	offendingNode Exp
	reason        ErrorReason
	cached        bool
}

func NewIfFailed(offendingNode Exp, reason ErrorReason, cached bool) *IfFailed {
	x := &IfFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*IfFailed) Is_ErrorMessage()                   {}
func (x *IfFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *IfFailed) Reason() ErrorReason      { return x.reason }
func (x *IfFailed) Cached() bool             { return x.cached }
func (*IfFailed) Id() string                 { return "if.failed" }
func (*IfFailed) Text() string               { return "Conditional statement might fail." }
func (x *IfFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewIfFailed(offendingNode.(Exp), x.reason, x.cached)
}
func (x *IfFailed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewIfFailed(x.offendingNode, r, x.cached)
}
func (*IfFailed) ProductPrefix() string { return "IfFailed" }
func (x *IfFailed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// IfFailed is object errors.IfFailed(offendingNode).
func (*ErrorsT) IfFailed(offendingNode Exp) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewIfFailed(offendingNode, reason, false)
	})
}

// WhileFailed is the case class errors.WhileFailed(offendingNode: Exp, reason, cached).
type WhileFailed struct {
	AbstractVerificationErrorBase
	offendingNode Exp
	reason        ErrorReason
	cached        bool
}

func NewWhileFailed(offendingNode Exp, reason ErrorReason, cached bool) *WhileFailed {
	x := &WhileFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*WhileFailed) Is_ErrorMessage()                   {}
func (x *WhileFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *WhileFailed) Reason() ErrorReason      { return x.reason }
func (x *WhileFailed) Cached() bool             { return x.cached }
func (*WhileFailed) Id() string                 { return "while.failed" }
func (*WhileFailed) Text() string               { return "While statement might fail." }
func (x *WhileFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewWhileFailed(offendingNode.(Exp), x.reason, x.cached)
}
func (x *WhileFailed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewWhileFailed(x.offendingNode, r, x.cached)
}
func (*WhileFailed) ProductPrefix() string { return "WhileFailed" }
func (x *WhileFailed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// WhileFailed is object errors.WhileFailed(offendingNode).
func (*ErrorsT) WhileFailed(offendingNode Exp) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewWhileFailed(offendingNode, reason, false)
	})
}

// AssertFailed is the case class errors.AssertFailed(offendingNode: Assert, reason, cached).
type AssertFailed struct {
 sourceAssertFailed *sourceAssertFailedOwner
	AbstractVerificationErrorBase
	offendingNode *Assert
	reason        ErrorReason
	cached        bool
}

func NewAssertFailed(offendingNode *Assert, reason ErrorReason, cached bool) *AssertFailed {
	x := &AssertFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*AssertFailed) Is_ErrorMessage()                   {}
func (x *AssertFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *AssertFailed) Reason() ErrorReason      { return x.reason }
func (x *AssertFailed) Cached() bool             { return x.cached }
func (*AssertFailed) Id() string                 { return "assert.failed" }
func (*AssertFailed) Text() string               { return "Assert might fail." }
func (x *AssertFailed) Pos() Position            { return x.offendingNode.Exp().Pos() }
func (x *AssertFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
 if x.sourceAssertFailed!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source AssertFailed copy held"})}
	return NewAssertFailed(offendingNode.(*Assert), x.reason, x.cached)
}
func (x *AssertFailed) WithReason(r ErrorReason) AbstractVerificationError {
 if x.sourceAssertFailed!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source AssertFailed copy held"})}
	return NewAssertFailed(x.offendingNode, r, x.cached)
}
func (*AssertFailed) ProductPrefix() string { return "AssertFailed" }
func (x *AssertFailed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// AssertFailed is object errors.AssertFailed(offendingNode).
func (*ErrorsT) AssertFailed(offendingNode *Assert) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewAssertFailed(offendingNode, reason, false)
	})
}

// TerminationFailed is the case class errors.TerminationFailed(offendingNode: Function, reason, cached).
type TerminationFailed struct {
	AbstractVerificationErrorBase
	offendingNode *Function
	reason        ErrorReason
	cached        bool
}

func NewTerminationFailed(offendingNode *Function, reason ErrorReason, cached bool) *TerminationFailed {
	x := &TerminationFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*TerminationFailed) Is_ErrorMessage()                   {}
func (x *TerminationFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *TerminationFailed) Reason() ErrorReason      { return x.reason }
func (x *TerminationFailed) Cached() bool             { return x.cached }
func (*TerminationFailed) Id() string                 { return "termination.failed" }
func (x *TerminationFailed) Text() string {
	return "Function " + x.offendingNode.Name() + " might not terminate."
}
func (x *TerminationFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewTerminationFailed(offendingNode.(*Function), x.reason, x.cached)
}
func (x *TerminationFailed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewTerminationFailed(x.offendingNode, r, x.cached)
}
func (*TerminationFailed) ProductPrefix() string { return "TerminationFailed" }
func (x *TerminationFailed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// TerminationFailed is object errors.TerminationFailed(offendingNode).
func (*ErrorsT) TerminationFailed(offendingNode *Function) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(r ErrorReason) VerificationError {
		return NewTerminationFailed(offendingNode, r, false)
	})
}

// PostconditionViolated is the case class errors.PostconditionViolated(offendingNode: Exp, member, reason, cached).
type PostconditionViolated struct {
	AbstractVerificationErrorBase
	offendingNode Exp
	member        Contracted
	reason        ErrorReason
	cached        bool
}

func NewPostconditionViolated(offendingNode Exp, member Contracted, reason ErrorReason, cached bool) *PostconditionViolated {
	x := &PostconditionViolated{offendingNode: offendingNode, member: member, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*PostconditionViolated) Is_ErrorMessage()                   {}
func (x *PostconditionViolated) OffendingNode() ErrorNode { return x.offendingNode }
func (x *PostconditionViolated) Member() Contracted       { return x.member }
func (x *PostconditionViolated) Reason() ErrorReason      { return x.reason }
func (x *PostconditionViolated) Cached() bool             { return x.cached }
func (*PostconditionViolated) Id() string                 { return "postcondition.violated" }
func (x *PostconditionViolated) Text() string {
	return "Postcondition of " + x.member.Name() + " might not hold."
}
func (x *PostconditionViolated) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewPostconditionViolated(offendingNode.(Exp), x.member, x.reason, x.cached)
}
func (x *PostconditionViolated) WithReason(r ErrorReason) AbstractVerificationError {
	return NewPostconditionViolated(x.offendingNode, x.member, r, x.cached)
}
func (*PostconditionViolated) ProductPrefix() string { return "PostconditionViolated" }
func (x *PostconditionViolated) ProductElements() []any {
	return []any{x.offendingNode, x.member, x.reason, x.cached}
}

// PostconditionViolated is object errors.PostconditionViolated(offendingNode, member).
func (*ErrorsT) PostconditionViolated(offendingNode Exp, member Contracted) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewPostconditionViolated(offendingNode, member, reason, false)
	})
}

// FoldFailed is the case class errors.FoldFailed(offendingNode: Fold, reason, cached).
type FoldFailed struct {
	AbstractVerificationErrorBase
	offendingNode *Fold
	reason        ErrorReason
	cached        bool
}

func NewFoldFailed(offendingNode *Fold, reason ErrorReason, cached bool) *FoldFailed {
	x := &FoldFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*FoldFailed) Is_ErrorMessage()                   {}
func (x *FoldFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *FoldFailed) Reason() ErrorReason      { return x.reason }
func (x *FoldFailed) Cached() bool             { return x.cached }
func (*FoldFailed) Id() string                 { return "fold.failed" }
func (x *FoldFailed) Text() string {
	return "Folding " + rt.Str(x.offendingNode.Acc().Loc()) + " might fail."
}
func (x *FoldFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewFoldFailed(offendingNode.(*Fold), x.reason, x.cached)
}
func (x *FoldFailed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewFoldFailed(x.offendingNode, r, x.cached)
}
func (*FoldFailed) ProductPrefix() string { return "FoldFailed" }
func (x *FoldFailed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// FoldFailed is object errors.FoldFailed(offendingNode).
func (*ErrorsT) FoldFailed(offendingNode *Fold) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewFoldFailed(offendingNode, reason, false)
	})
}

// UnfoldFailed is the case class errors.UnfoldFailed(offendingNode: Unfold, reason, cached).
type UnfoldFailed struct {
	AbstractVerificationErrorBase
	offendingNode *Unfold
	reason        ErrorReason
	cached        bool
}

func NewUnfoldFailed(offendingNode *Unfold, reason ErrorReason, cached bool) *UnfoldFailed {
	x := &UnfoldFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*UnfoldFailed) Is_ErrorMessage()                   {}
func (x *UnfoldFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *UnfoldFailed) Reason() ErrorReason      { return x.reason }
func (x *UnfoldFailed) Cached() bool             { return x.cached }
func (*UnfoldFailed) Id() string                 { return "unfold.failed" }
func (x *UnfoldFailed) Text() string {
	return "Unfolding " + rt.Str(x.offendingNode.Acc().Loc()) + " might fail."
}
func (x *UnfoldFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewUnfoldFailed(offendingNode.(*Unfold), x.reason, x.cached)
}
func (x *UnfoldFailed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewUnfoldFailed(x.offendingNode, r, x.cached)
}
func (*UnfoldFailed) ProductPrefix() string { return "UnfoldFailed" }
func (x *UnfoldFailed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// UnfoldFailed is object errors.UnfoldFailed(offendingNode).
func (*ErrorsT) UnfoldFailed(offendingNode *Unfold) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewUnfoldFailed(offendingNode, reason, false)
	})
}

// PackageFailed is the case class errors.PackageFailed(offendingNode: Package, reason, cached).
type PackageFailed struct {
	AbstractVerificationErrorBase
	offendingNode *Package
	reason        ErrorReason
	cached        bool
}

func NewPackageFailed(offendingNode *Package, reason ErrorReason, cached bool) *PackageFailed {
	x := &PackageFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*PackageFailed) Is_ErrorMessage()                   {}
func (x *PackageFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *PackageFailed) Reason() ErrorReason      { return x.reason }
func (x *PackageFailed) Cached() bool             { return x.cached }
func (*PackageFailed) Id() string                 { return "package.failed" }
func (x *PackageFailed) Text() string             { return "Packaging wand might fail." }
func (x *PackageFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewPackageFailed(offendingNode.(*Package), x.reason, x.cached)
}
func (x *PackageFailed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewPackageFailed(x.offendingNode, r, x.cached)
}
func (*PackageFailed) ProductPrefix() string { return "PackageFailed" }
func (x *PackageFailed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// PackageFailed is object errors.PackageFailed(offendingNode).
func (*ErrorsT) PackageFailed(offendingNode *Package) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewPackageFailed(offendingNode, reason, false)
	})
}

// ApplyFailed is the case class errors.ApplyFailed(offendingNode: Apply, reason, cached).
type ApplyFailed struct {
	AbstractVerificationErrorBase
	offendingNode *Apply
	reason        ErrorReason
	cached        bool
}

func NewApplyFailed(offendingNode *Apply, reason ErrorReason, cached bool) *ApplyFailed {
	x := &ApplyFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*ApplyFailed) Is_ErrorMessage()                   {}
func (x *ApplyFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *ApplyFailed) Reason() ErrorReason      { return x.reason }
func (x *ApplyFailed) Cached() bool             { return x.cached }
func (*ApplyFailed) Id() string                 { return "apply.failed" }
func (x *ApplyFailed) Text() string             { return "Applying wand might fail." }
func (x *ApplyFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewApplyFailed(offendingNode.(*Apply), x.reason, x.cached)
}
func (x *ApplyFailed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewApplyFailed(x.offendingNode, r, x.cached)
}
func (*ApplyFailed) ProductPrefix() string { return "ApplyFailed" }
func (x *ApplyFailed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// ApplyFailed is object errors.ApplyFailed(offendingNode).
func (*ErrorsT) ApplyFailed(offendingNode *Apply) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewApplyFailed(offendingNode, reason, false)
	})
}

// LoopInvariantNotPreserved is the case class errors.LoopInvariantNotPreserved(offendingNode: Exp, reason, cached).
type LoopInvariantNotPreserved struct {
	AbstractVerificationErrorBase
	offendingNode Exp
	reason        ErrorReason
	cached        bool
}

func NewLoopInvariantNotPreserved(offendingNode Exp, reason ErrorReason, cached bool) *LoopInvariantNotPreserved {
	x := &LoopInvariantNotPreserved{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*LoopInvariantNotPreserved) Is_ErrorMessage()                   {}
func (x *LoopInvariantNotPreserved) OffendingNode() ErrorNode { return x.offendingNode }
func (x *LoopInvariantNotPreserved) Reason() ErrorReason      { return x.reason }
func (x *LoopInvariantNotPreserved) Cached() bool             { return x.cached }
func (*LoopInvariantNotPreserved) Id() string                 { return "invariant.not.preserved" }
func (x *LoopInvariantNotPreserved) Text() string {
	return "Loop invariant " + rt.Str(x.offendingNode) + " might not be preserved."
}
func (x *LoopInvariantNotPreserved) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewLoopInvariantNotPreserved(offendingNode.(Exp), x.reason, x.cached)
}
func (x *LoopInvariantNotPreserved) WithReason(r ErrorReason) AbstractVerificationError {
	return NewLoopInvariantNotPreserved(x.offendingNode, r, x.cached)
}
func (*LoopInvariantNotPreserved) ProductPrefix() string { return "LoopInvariantNotPreserved" }
func (x *LoopInvariantNotPreserved) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// LoopInvariantNotPreserved is object errors.LoopInvariantNotPreserved(offendingNode).
func (*ErrorsT) LoopInvariantNotPreserved(offendingNode Exp) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewLoopInvariantNotPreserved(offendingNode, reason, false)
	})
}

// LoopInvariantNotEstablished is the case class errors.LoopInvariantNotEstablished(offendingNode: Exp, reason, cached).
type LoopInvariantNotEstablished struct {
	AbstractVerificationErrorBase
	offendingNode Exp
	reason        ErrorReason
	cached        bool
}

func NewLoopInvariantNotEstablished(offendingNode Exp, reason ErrorReason, cached bool) *LoopInvariantNotEstablished {
	x := &LoopInvariantNotEstablished{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*LoopInvariantNotEstablished) Is_ErrorMessage()                   {}
func (x *LoopInvariantNotEstablished) OffendingNode() ErrorNode { return x.offendingNode }
func (x *LoopInvariantNotEstablished) Reason() ErrorReason      { return x.reason }
func (x *LoopInvariantNotEstablished) Cached() bool             { return x.cached }
func (*LoopInvariantNotEstablished) Id() string                 { return "invariant.not.established" }
func (x *LoopInvariantNotEstablished) Text() string {
	return "Loop invariant " + rt.Str(x.offendingNode) + " might not hold on entry."
}
func (x *LoopInvariantNotEstablished) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewLoopInvariantNotEstablished(offendingNode.(Exp), x.reason, x.cached)
}
func (x *LoopInvariantNotEstablished) WithReason(r ErrorReason) AbstractVerificationError {
	return NewLoopInvariantNotEstablished(x.offendingNode, r, x.cached)
}
func (*LoopInvariantNotEstablished) ProductPrefix() string { return "LoopInvariantNotEstablished" }
func (x *LoopInvariantNotEstablished) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// LoopInvariantNotEstablished is object errors.LoopInvariantNotEstablished(offendingNode).
func (*ErrorsT) LoopInvariantNotEstablished(offendingNode Exp) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewLoopInvariantNotEstablished(offendingNode, reason, false)
	})
}

// FunctionNotWellformed is the case class errors.FunctionNotWellformed(offendingNode: Function, reason, cached).
type FunctionNotWellformed struct {
	AbstractVerificationErrorBase
	offendingNode *Function
	reason        ErrorReason
	cached        bool
}

func NewFunctionNotWellformed(offendingNode *Function, reason ErrorReason, cached bool) *FunctionNotWellformed {
	x := &FunctionNotWellformed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*FunctionNotWellformed) Is_ErrorMessage()                   {}
func (x *FunctionNotWellformed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *FunctionNotWellformed) Reason() ErrorReason      { return x.reason }
func (x *FunctionNotWellformed) Cached() bool             { return x.cached }
func (*FunctionNotWellformed) Id() string                 { return "function.not.wellformed" }
func (x *FunctionNotWellformed) Text() string             { return "Function might not be well-formed." }
func (x *FunctionNotWellformed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewFunctionNotWellformed(offendingNode.(*Function), x.reason, x.cached)
}
func (x *FunctionNotWellformed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewFunctionNotWellformed(x.offendingNode, r, x.cached)
}
func (*FunctionNotWellformed) ProductPrefix() string { return "FunctionNotWellformed" }
func (x *FunctionNotWellformed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// FunctionNotWellformed is object errors.FunctionNotWellformed(offendingNode).
func (*ErrorsT) FunctionNotWellformed(offendingNode *Function) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewFunctionNotWellformed(offendingNode, reason, false)
	})
}

// PredicateNotWellformed is the case class errors.PredicateNotWellformed(offendingNode: Predicate, reason, cached).
type PredicateNotWellformed struct {
	AbstractVerificationErrorBase
	offendingNode *Predicate
	reason        ErrorReason
	cached        bool
}

func NewPredicateNotWellformed(offendingNode *Predicate, reason ErrorReason, cached bool) *PredicateNotWellformed {
	x := &PredicateNotWellformed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*PredicateNotWellformed) Is_ErrorMessage()                   {}
func (x *PredicateNotWellformed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *PredicateNotWellformed) Reason() ErrorReason      { return x.reason }
func (x *PredicateNotWellformed) Cached() bool             { return x.cached }
func (*PredicateNotWellformed) Id() string                 { return "predicate.not.wellformed" }
func (x *PredicateNotWellformed) Text() string             { return "Predicate might not be well-formed." }
func (x *PredicateNotWellformed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewPredicateNotWellformed(offendingNode.(*Predicate), x.reason, x.cached)
}
func (x *PredicateNotWellformed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewPredicateNotWellformed(x.offendingNode, r, x.cached)
}
func (*PredicateNotWellformed) ProductPrefix() string { return "PredicateNotWellformed" }
func (x *PredicateNotWellformed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// PredicateNotWellformed is object errors.PredicateNotWellformed(offendingNode).
func (*ErrorsT) PredicateNotWellformed(offendingNode *Predicate) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewPredicateNotWellformed(offendingNode, reason, false)
	})
}

// MagicWandNotWellformed is the case class errors.MagicWandNotWellformed(offendingNode: MagicWand, reason, cached).
type MagicWandNotWellformed struct {
	AbstractVerificationErrorBase
	offendingNode *MagicWand
	reason        ErrorReason
	cached        bool
}

func NewMagicWandNotWellformed(offendingNode *MagicWand, reason ErrorReason, cached bool) *MagicWandNotWellformed {
	x := &MagicWandNotWellformed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*MagicWandNotWellformed) Is_ErrorMessage()                   {}
func (x *MagicWandNotWellformed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *MagicWandNotWellformed) Reason() ErrorReason      { return x.reason }
func (x *MagicWandNotWellformed) Cached() bool             { return x.cached }
func (*MagicWandNotWellformed) Id() string                 { return "wand.not.wellformed" }
func (x *MagicWandNotWellformed) Text() string             { return "Magic wand might not be well-formed." }
func (x *MagicWandNotWellformed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewMagicWandNotWellformed(offendingNode.(*MagicWand), x.reason, x.cached)
}
func (x *MagicWandNotWellformed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewMagicWandNotWellformed(x.offendingNode, r, x.cached)
}
func (*MagicWandNotWellformed) ProductPrefix() string { return "MagicWandNotWellformed" }
func (x *MagicWandNotWellformed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// MagicWandNotWellformed is object errors.MagicWandNotWellformed(offendingNode).
func (*ErrorsT) MagicWandNotWellformed(offendingNode *MagicWand) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewMagicWandNotWellformed(offendingNode, reason, false)
	})
}

// LetWandFailed is the case class errors.LetWandFailed(offendingNode: LocalVarAssign, reason, cached).
type LetWandFailed struct {
	AbstractVerificationErrorBase
	offendingNode *LocalVarAssign
	reason        ErrorReason
	cached        bool
}

func NewLetWandFailed(offendingNode *LocalVarAssign, reason ErrorReason, cached bool) *LetWandFailed {
	x := &LetWandFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*LetWandFailed) Is_ErrorMessage()                   {}
func (x *LetWandFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *LetWandFailed) Reason() ErrorReason      { return x.reason }
func (x *LetWandFailed) Cached() bool             { return x.cached }
func (*LetWandFailed) Id() string                 { return "letwand.failed" }
func (x *LetWandFailed) Text() string             { return "Referencing a wand might fail." }
func (x *LetWandFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewLetWandFailed(offendingNode.(*LocalVarAssign), x.reason, x.cached)
}
func (x *LetWandFailed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewLetWandFailed(x.offendingNode, r, x.cached)
}
func (*LetWandFailed) ProductPrefix() string { return "LetWandFailed" }
func (x *LetWandFailed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// LetWandFailed is object errors.LetWandFailed(offendingNode).
func (*ErrorsT) LetWandFailed(offendingNode *LocalVarAssign) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewLetWandFailed(offendingNode, reason, false)
	})
}

// QuasihavocFailed is the case class errors.QuasihavocFailed(offendingNode: Quasihavoc, reason, cached).
type QuasihavocFailed struct {
	AbstractVerificationErrorBase
	offendingNode *Quasihavoc
	reason        ErrorReason
	cached        bool
}

func NewQuasihavocFailed(offendingNode *Quasihavoc, reason ErrorReason, cached bool) *QuasihavocFailed {
	x := &QuasihavocFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*QuasihavocFailed) Is_ErrorMessage()                   {}
func (x *QuasihavocFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *QuasihavocFailed) Reason() ErrorReason      { return x.reason }
func (x *QuasihavocFailed) Cached() bool             { return x.cached }
func (*QuasihavocFailed) Id() string                 { return "quasihavoc.failed" }
func (x *QuasihavocFailed) Text() string             { return "Quasihavoc might fail." }
func (x *QuasihavocFailed) Pos() Position            { return x.offendingNode.Exp().Pos() }
func (x *QuasihavocFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewQuasihavocFailed(offendingNode.(*Quasihavoc), x.reason, x.cached)
}
func (x *QuasihavocFailed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewQuasihavocFailed(x.offendingNode, r, x.cached)
}
func (*QuasihavocFailed) ProductPrefix() string { return "QuasihavocFailed" }
func (x *QuasihavocFailed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// QuasihavocFailed is object errors.QuasihavocFailed(offendingNode).
func (*ErrorsT) QuasihavocFailed(offendingNode *Quasihavoc) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewQuasihavocFailed(offendingNode, reason, false)
	})
}

// HavocallFailed is the case class errors.HavocallFailed(offendingNode: Quasihavocall, reason, cached).
type HavocallFailed struct {
	AbstractVerificationErrorBase
	offendingNode *Quasihavocall
	reason        ErrorReason
	cached        bool
}

func NewHavocallFailed(offendingNode *Quasihavocall, reason ErrorReason, cached bool) *HavocallFailed {
	x := &HavocallFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*HavocallFailed) Is_ErrorMessage()                   {}
func (x *HavocallFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *HavocallFailed) Reason() ErrorReason      { return x.reason }
func (x *HavocallFailed) Cached() bool             { return x.cached }
func (*HavocallFailed) Id() string                 { return "quasihavocall.failed" }
func (x *HavocallFailed) Text() string             { return "Quasihavocall might fail." }
func (x *HavocallFailed) Pos() Position            { return x.offendingNode.Exp().Pos() }
func (x *HavocallFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewHavocallFailed(offendingNode.(*Quasihavocall), x.reason, x.cached)
}
func (x *HavocallFailed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewHavocallFailed(x.offendingNode, r, x.cached)
}
func (*HavocallFailed) ProductPrefix() string { return "HavocallFailed" }
func (x *HavocallFailed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// HavocallFailed is object errors.HavocallFailed(offendingNode).
func (*ErrorsT) HavocallFailed(offendingNode *Quasihavocall) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewHavocallFailed(offendingNode, reason, false)
	})
}

// HeuristicsFailed is the case class errors.HeuristicsFailed(offendingNode: ErrorNode, reason, cached).
type HeuristicsFailed struct {
	AbstractVerificationErrorBase
	offendingNode ErrorNode
	reason        ErrorReason
	cached        bool
}

func NewHeuristicsFailed(offendingNode ErrorNode, reason ErrorReason, cached bool) *HeuristicsFailed {
	x := &HeuristicsFailed{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (*HeuristicsFailed) Is_ErrorMessage()                   {}
func (x *HeuristicsFailed) OffendingNode() ErrorNode { return x.offendingNode }
func (x *HeuristicsFailed) Reason() ErrorReason      { return x.reason }
func (x *HeuristicsFailed) Cached() bool             { return x.cached }
func (*HeuristicsFailed) Id() string                 { return "heuristics.failed" }
func (x *HeuristicsFailed) Text() string             { return "Applying heuristics failed." }
func (x *HeuristicsFailed) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewHeuristicsFailed(offendingNode, x.reason, x.cached)
}
func (x *HeuristicsFailed) WithReason(r ErrorReason) AbstractVerificationError {
	return NewHeuristicsFailed(x.offendingNode, r, x.cached)
}
func (*HeuristicsFailed) ProductPrefix() string { return "HeuristicsFailed" }
func (x *HeuristicsFailed) ProductElements() []any {
	return []any{x.offendingNode, x.reason, x.cached}
}

// HeuristicsFailed is object errors.HeuristicsFailed(offendingNode).
func (*ErrorsT) HeuristicsFailed(offendingNode ErrorNode) PartialVerificationError {
	return PartialVerificationErrorObj.Apply(func(reason ErrorReason) VerificationError {
		return NewHeuristicsFailed(offendingNode, reason, false)
	})
}

// VerificationErrorWithCounterexample is the case class
// errors.VerificationErrorWithCounterexample(ve, model, symState, currentMember, cached).
type VerificationErrorWithCounterexample struct {
	AbstractVerificationErrorBase
	ve            AbstractVerificationError
	model         string
	symState      string
	currentMember string
	cached        bool
}

func NewVerificationErrorWithCounterexample(ve AbstractVerificationError, model string, symState string, currentMember string, cached bool) *VerificationErrorWithCounterexample {
	x := &VerificationErrorWithCounterexample{ve: ve, model: model, symState: symState, currentMember: currentMember, cached: cached}
	x.InitSelf(x)
	return x
}

func (*VerificationErrorWithCounterexample) Is_ErrorMessage()                        {}
func (x *VerificationErrorWithCounterexample) Ve() AbstractVerificationError { return x.ve }
func (x *VerificationErrorWithCounterexample) Model() string                 { return x.model }
func (x *VerificationErrorWithCounterexample) SymState() string              { return x.symState }
func (x *VerificationErrorWithCounterexample) CurrentMember() string         { return x.currentMember }
func (x *VerificationErrorWithCounterexample) Cached() bool                  { return x.cached }
func (x *VerificationErrorWithCounterexample) Id() string                    { return x.ve.Id() }

// Text is null upstream: not used since readableMessage is overridden.
func (*VerificationErrorWithCounterexample) Text() string { return "" }
func (x *VerificationErrorWithCounterexample) ReadableMessage2(withId bool, withPosition bool) string {
	return x.ve.ReadableMessage2(withId, withPosition)
}
func (x *VerificationErrorWithCounterexample) OffendingNode() ErrorNode { return x.ve.OffendingNode() }
func (x *VerificationErrorWithCounterexample) Reason() ErrorReason      { return x.ve.Reason() }
func (x *VerificationErrorWithCounterexample) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewVerificationErrorWithCounterexample(x.ve.WithNode(offendingNode).(AbstractVerificationError), x.model, x.symState, x.currentMember, x.cached)
}
func (x *VerificationErrorWithCounterexample) WithReason(r ErrorReason) AbstractVerificationError {
	return NewVerificationErrorWithCounterexample(x.ve.WithReason(r), x.model, x.symState, x.currentMember, x.cached)
}
func (*VerificationErrorWithCounterexample) ProductPrefix() string {
	return "VerificationErrorWithCounterexample"
}
func (x *VerificationErrorWithCounterexample) ProductElements() []any {
	return []any{x.ve, x.model, x.symState, x.currentMember, x.cached}
}

// ReasonsT is the object reasons.
type ReasonsT struct{ _ byte }

// Reasons is the singleton value of object reasons.
var Reasons = &ReasonsT{}

// InternalReason is the case class reasons.InternalReason(offendingNode, explanation).
type InternalReason struct {
	AbstractErrorReasonBase
	offendingNode ErrorNode
	explanation   string
}

func NewInternalReason(offendingNode ErrorNode, explanation string) *InternalReason {
	x := &InternalReason{offendingNode: offendingNode, explanation: explanation}
	x.InitSelf(x)
	return x
}

func (*InternalReason) Is_ErrorMessage()           {}
func (*InternalReason) Id() string                 { return "internal" }
func (x *InternalReason) OffendingNode() ErrorNode { return x.offendingNode }
func (x *InternalReason) Explanation() string      { return x.explanation }
func (x *InternalReason) ReadableMessage() string  { return x.explanation }
func (x *InternalReason) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewInternalReason(offendingNode, x.explanation)
}
func (*InternalReason) ProductPrefix() string { return "InternalReason" }
func (x *InternalReason) ProductElements() []any {
	return []any{x.offendingNode, x.explanation}
}

// FeatureUnsupported is the case class reasons.FeatureUnsupported(offendingNode, explanation).
type FeatureUnsupported struct {
	AbstractErrorReasonBase
 sourceSiliconUnsupported *sourceSiliconUnsupportedOwner
	offendingNode ErrorNode
	explanation   string
}

func NewFeatureUnsupported(offendingNode ErrorNode, explanation string) *FeatureUnsupported {
	x := &FeatureUnsupported{offendingNode: offendingNode, explanation: explanation}
	x.InitSelf(x)
	return x
}

func (*FeatureUnsupported) Is_ErrorMessage()           {}
func (*FeatureUnsupported) Id() string                 { return "feature.unsupported" }
func (x *FeatureUnsupported) OffendingNode() ErrorNode { return x.offendingNode }
func (x *FeatureUnsupported) Explanation() string      { return x.explanation }
func (x *FeatureUnsupported) ReadableMessage() string {
 if x.sourceSiliconUnsupported!=nil{v,k:=sourceSiliconUnsupportedReadable(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source FeatureUnsupported format"})};return v}
	return rt.Str(x.offendingNode) + " is not supported. " + x.explanation
}
func (x *FeatureUnsupported) WithNode(offendingNode ErrorNode) ErrorMessage {
 if x.sourceSiliconUnsupported!=nil{if !sourceSiliconUnsupportedKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source FeatureUnsupported owner"})};v,k:=sourceNewSiliconUnsupported(offendingNode,x.explanation);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source FeatureUnsupported withNode"})};return v}
	return NewFeatureUnsupported(offendingNode, x.explanation)
}
func (*FeatureUnsupported) ProductPrefix() string { return "FeatureUnsupported" }
func (x *FeatureUnsupported) ProductElements() []any {
 if x.sourceSiliconUnsupported!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source FeatureUnsupported product held"})}
	return []any{x.offendingNode, x.explanation}
}

// UnexpectedNode is the case class reasons.UnexpectedNode(offendingNode, explanation, stackTrace).
type UnexpectedNode struct {
	AbstractErrorReasonBase
	offendingNode ErrorNode
	explanation   string
	stackTrace    []any
}

func NewUnexpectedNode(offendingNode ErrorNode, explanation string, stackTrace []any) *UnexpectedNode {
	x := &UnexpectedNode{offendingNode: offendingNode, explanation: explanation, stackTrace: stackTrace}
	x.InitSelf(x)
	return x
}

func (*UnexpectedNode) Is_ErrorMessage()           {}
func (*UnexpectedNode) Id() string                 { return "unexpected.node" }
func (x *UnexpectedNode) OffendingNode() ErrorNode { return x.offendingNode }
func (x *UnexpectedNode) Explanation() string      { return x.explanation }
func (x *UnexpectedNode) StackTrace() []any        { return x.stackTrace }
func (x *UnexpectedNode) ReadableMessage() string {
	return rt.Str(x.offendingNode) + " occurred unexpectedly. " + x.explanation
}
func (x *UnexpectedNode) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewUnexpectedNode(offendingNode, x.explanation, x.stackTrace)
}
func (*UnexpectedNode) ProductPrefix() string { return "UnexpectedNode" }
func (x *UnexpectedNode) ProductElements() []any {
	return []any{x.offendingNode, x.explanation, x.stackTrace}
}

// AssertionFalse is the case class reasons.AssertionFalse(offendingNode: Exp).
type AssertionFalse struct {
 sourceAssertionFalse *sourceAssertionFalseOwner
	AbstractErrorReasonBase
	offendingNode Exp
}

func NewAssertionFalse(offendingNode Exp) *AssertionFalse {
	x := &AssertionFalse{offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}

func (*AssertionFalse) Is_ErrorMessage()           {}
func (*AssertionFalse) Id() string                 { return "assertion.false" }
func (x *AssertionFalse) OffendingNode() ErrorNode { return x.offendingNode }
func (x *AssertionFalse) ReadableMessage() string {
 if x.sourceAssertionFalse!=nil{v,k:=sourceVerificationReasonReadable(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source reason readableMessage"})};return v}
	return "Assertion " + rt.Str(x.offendingNode) + " might not hold."
}
func (x *AssertionFalse) WithNode(offendingNode ErrorNode) ErrorMessage {
 if x.sourceAssertionFalse!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source AssertionFalse formatter/copy held"})}
	return NewAssertionFalse(offendingNode.(Exp))
}
func (*AssertionFalse) ProductPrefix() string    { return "AssertionFalse" }
func (x *AssertionFalse) ProductElements() []any { return []any{x.offendingNode} }

// EpsilonAsParam is the case class reasons.EpsilonAsParam(offendingNode: Exp).
// Note: this class should be deprecated/removed - we no longer support epsilon permissions in the language
type EpsilonAsParam struct {
	AbstractErrorReasonBase
	offendingNode Exp
}

func NewEpsilonAsParam(offendingNode Exp) *EpsilonAsParam {
	x := &EpsilonAsParam{offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}

func (*EpsilonAsParam) Is_ErrorMessage()           {}
func (*EpsilonAsParam) Id() string                 { return "epsilon.as.param" }
func (x *EpsilonAsParam) OffendingNode() ErrorNode { return x.offendingNode }
func (x *EpsilonAsParam) ReadableMessage() string {
	return "The parameter " + rt.Str(x.offendingNode) + " might be an epsilon permission, which is not allowed for method parameters."
}
func (x *EpsilonAsParam) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewEpsilonAsParam(offendingNode.(Exp))
}
func (*EpsilonAsParam) ProductPrefix() string    { return "EpsilonAsParam" }
func (x *EpsilonAsParam) ProductElements() []any { return []any{x.offendingNode} }

// ReceiverNull is the case class reasons.ReceiverNull(offendingNode: LocationAccess).
type ReceiverNull struct {
	AbstractErrorReasonBase
	offendingNode LocationAccess
}

func NewReceiverNull(offendingNode LocationAccess) *ReceiverNull {
	x := &ReceiverNull{offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}

func (*ReceiverNull) Is_ErrorMessage()           {}
func (*ReceiverNull) Id() string                 { return "receiver.null" }
func (x *ReceiverNull) OffendingNode() ErrorNode { return x.offendingNode }
func (x *ReceiverNull) ReadableMessage() string {
	return "Receiver of " + rt.Str(x.offendingNode) + " might be null."
}
func (x *ReceiverNull) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewReceiverNull(offendingNode.(LocationAccess))
}
func (*ReceiverNull) ProductPrefix() string    { return "ReceiverNull" }
func (x *ReceiverNull) ProductElements() []any { return []any{x.offendingNode} }

// DivisionByZero is the case class reasons.DivisionByZero(offendingNode: Exp).
type DivisionByZero struct {
	AbstractErrorReasonBase
	offendingNode Exp
}

func NewDivisionByZero(offendingNode Exp) *DivisionByZero {
	x := &DivisionByZero{offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}

func (*DivisionByZero) Is_ErrorMessage()           {}
func (*DivisionByZero) Id() string                 { return "division.by.zero" }
func (x *DivisionByZero) OffendingNode() ErrorNode { return x.offendingNode }
func (x *DivisionByZero) ReadableMessage() string {
	return "Divisor " + rt.Str(x.offendingNode) + " might be zero."
}
func (x *DivisionByZero) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewDivisionByZero(offendingNode.(Exp))
}
func (*DivisionByZero) ProductPrefix() string    { return "DivisionByZero" }
func (x *DivisionByZero) ProductElements() []any { return []any{x.offendingNode} }

// NegativePermission is the case class reasons.NegativePermission(offendingNode: Exp).
type NegativePermission struct {
	AbstractErrorReasonBase
	offendingNode Exp
}

func NewNegativePermission(offendingNode Exp) *NegativePermission {
	x := &NegativePermission{offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}

func (*NegativePermission) Is_ErrorMessage()           {}
func (*NegativePermission) Id() string                 { return "negative.permission" }
func (x *NegativePermission) OffendingNode() ErrorNode { return x.offendingNode }
func (x *NegativePermission) ReadableMessage() string {
	return "Fraction " + rt.Str(x.offendingNode) + " might be negative."
}
func (x *NegativePermission) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewNegativePermission(offendingNode.(Exp))
}
func (*NegativePermission) ProductPrefix() string    { return "NegativePermission" }
func (x *NegativePermission) ProductElements() []any { return []any{x.offendingNode} }

// NonPositivePermission is the case class reasons.NonPositivePermission(offendingNode: Exp).
type NonPositivePermission struct {
	AbstractErrorReasonBase
	offendingNode Exp
}

func NewNonPositivePermission(offendingNode Exp) *NonPositivePermission {
	x := &NonPositivePermission{offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}

func (*NonPositivePermission) Is_ErrorMessage()           {}
func (*NonPositivePermission) Id() string                 { return "permission.not.positive" }
func (x *NonPositivePermission) OffendingNode() ErrorNode { return x.offendingNode }
func (x *NonPositivePermission) ReadableMessage() string {
	return "Fraction " + rt.Str(x.offendingNode) + " might not be positive."
}
func (x *NonPositivePermission) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewNonPositivePermission(offendingNode.(Exp))
}
func (*NonPositivePermission) ProductPrefix() string    { return "NonPositivePermission" }
func (x *NonPositivePermission) ProductElements() []any { return []any{x.offendingNode} }

// InsufficientPermission is the case class reasons.InsufficientPermission(offendingNode: LocationAccess).
type InsufficientPermission struct {
 sourcePermissionError *sourceInsufficientPermissionOwner
	AbstractErrorReasonBase
	offendingNode LocationAccess
}

func NewInsufficientPermission(offendingNode LocationAccess) *InsufficientPermission {
	x := &InsufficientPermission{offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}

func (*InsufficientPermission) Is_ErrorMessage()           {}
func (*InsufficientPermission) Id() string                 { return "insufficient.permission" }
func (x *InsufficientPermission) OffendingNode() ErrorNode { return x.offendingNode }
func (x *InsufficientPermission) ReadableMessage() string {
 if x.sourcePermissionError!=nil{v,k:=sourceVerificationReasonReadable(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source reason readableMessage"})};return v}
	return "There might be insufficient permission to access " + rt.Str(x.offendingNode)
}
func (x *InsufficientPermission) WithNode(offendingNode ErrorNode) ErrorMessage {
 if x.sourcePermissionError!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source InsufficientPermission native copy held"})}
	return NewInsufficientPermission(offendingNode.(LocationAccess))
}
func (*InsufficientPermission) ProductPrefix() string    { return "InsufficientPermission" }
func (x *InsufficientPermission) ProductElements() []any { return []any{x.offendingNode} }

// InvalidPermMultiplication is the case class reasons.InvalidPermMultiplication(offendingNode: PermMul).
type InvalidPermMultiplication struct {
	AbstractErrorReasonBase
	offendingNode *PermMul
}

func NewInvalidPermMultiplication(offendingNode *PermMul) *InvalidPermMultiplication {
	x := &InvalidPermMultiplication{offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}

func (*InvalidPermMultiplication) Is_ErrorMessage()           {}
func (*InvalidPermMultiplication) Id() string                 { return "invalid.perm.multiplication" }
func (x *InvalidPermMultiplication) OffendingNode() ErrorNode { return x.offendingNode }
func (x *InvalidPermMultiplication) ReadableMessage() string {
	return "Permission multiplication might not be possible, as an operand might contain epsilons."
}
func (x *InvalidPermMultiplication) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewInvalidPermMultiplication(offendingNode.(*PermMul))
}
func (*InvalidPermMultiplication) ProductPrefix() string    { return "InvalidPermMultiplication" }
func (x *InvalidPermMultiplication) ProductElements() []any { return []any{x.offendingNode} }

// MagicWandChunkNotFound is the case class reasons.MagicWandChunkNotFound(offendingNode: MagicWand).
type MagicWandChunkNotFound struct {
	AbstractErrorReasonBase
	offendingNode *MagicWand
}

func NewMagicWandChunkNotFound(offendingNode *MagicWand) *MagicWandChunkNotFound {
	x := &MagicWandChunkNotFound{offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}

func (*MagicWandChunkNotFound) Is_ErrorMessage()           {}
func (*MagicWandChunkNotFound) Id() string                 { return "wand.not.found" }
func (x *MagicWandChunkNotFound) OffendingNode() ErrorNode { return x.offendingNode }
func (x *MagicWandChunkNotFound) ReadableMessage() string {
	return "Magic wand instance not found."
}
func (x *MagicWandChunkNotFound) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewMagicWandChunkNotFound(offendingNode.(*MagicWand))
}
func (*MagicWandChunkNotFound) ProductPrefix() string    { return "MagicWandChunkNotFound" }
func (x *MagicWandChunkNotFound) ProductElements() []any { return []any{x.offendingNode} }

// QPAssertionNotInjective is the case class reasons.QPAssertionNotInjective(offendingNode: ResourceAccess).
type QPAssertionNotInjective struct {
	AbstractErrorReasonBase
	offendingNode ResourceAccess
}

func NewQPAssertionNotInjective(offendingNode ResourceAccess) *QPAssertionNotInjective {
	x := &QPAssertionNotInjective{offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}

func (*QPAssertionNotInjective) Is_ErrorMessage()           {}
func (*QPAssertionNotInjective) Id() string                 { return "qp.not.injective" }
func (x *QPAssertionNotInjective) OffendingNode() ErrorNode { return x.offendingNode }
func (x *QPAssertionNotInjective) ReadableMessage() string {
	return "Quantified resource " + rt.Str(x.offendingNode) + " might not be injective."
}
func (x *QPAssertionNotInjective) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewQPAssertionNotInjective(offendingNode.(ResourceAccess))
}
func (*QPAssertionNotInjective) ProductPrefix() string    { return "QPAssertionNotInjective" }
func (x *QPAssertionNotInjective) ProductElements() []any { return []any{x.offendingNode} }

// QuasihavocallNotInjective is the case class reasons.QuasihavocallNotInjective(offendingNode: Quasihavocall).
type QuasihavocallNotInjective struct {
	AbstractErrorReasonBase
	offendingNode *Quasihavocall
}

func NewQuasihavocallNotInjective(offendingNode *Quasihavocall) *QuasihavocallNotInjective {
	x := &QuasihavocallNotInjective{offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}

func (*QuasihavocallNotInjective) Is_ErrorMessage()           {}
func (*QuasihavocallNotInjective) Id() string                 { return "quasihavocall.not.injective" }
func (x *QuasihavocallNotInjective) OffendingNode() ErrorNode { return x.offendingNode }
func (x *QuasihavocallNotInjective) ReadableMessage() string {
	return "Quasihavocall statement " + rt.Str(x.offendingNode) + " might not be injective."
}
func (x *QuasihavocallNotInjective) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewQuasihavocallNotInjective(offendingNode.(*Quasihavocall))
}
func (*QuasihavocallNotInjective) ProductPrefix() string { return "QuasihavocallNotInjective" }
func (x *QuasihavocallNotInjective) ProductElements() []any {
	return []any{x.offendingNode}
}

// LabelledStateNotReached is the case class reasons.LabelledStateNotReached(offendingNode: LabelledOld).
type LabelledStateNotReached struct {
	AbstractErrorReasonBase
	offendingNode *LabelledOld
	lbl           string
}

func NewLabelledStateNotReached(offendingNode *LabelledOld) *LabelledStateNotReached {
	x := &LabelledStateNotReached{offendingNode: offendingNode, lbl: offendingNode.OldLabel()}
	x.InitSelf(x)
	return x
}

func (*LabelledStateNotReached) Is_ErrorMessage()           {}
func (*LabelledStateNotReached) Id() string                 { return "labelled.state.not.reached" }
func (x *LabelledStateNotReached) OffendingNode() ErrorNode { return x.offendingNode }
func (x *LabelledStateNotReached) Lbl() string              { return x.lbl }
func (x *LabelledStateNotReached) ReadableMessage() string {
	return "Did not reach labelled state " + x.lbl + " required to evaluate " + rt.Str(x.offendingNode) + "."
}
func (x *LabelledStateNotReached) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewLabelledStateNotReached(offendingNode.(*LabelledOld))
}
func (*LabelledStateNotReached) ProductPrefix() string    { return "LabelledStateNotReached" }
func (x *LabelledStateNotReached) ProductElements() []any { return []any{x.offendingNode} }

// SeqIndexNegative is the case class reasons.SeqIndexNegative(seq, offendingNode).
type SeqIndexNegative struct {
	AbstractErrorReasonBase
	seq           Exp
	offendingNode Exp
}

func NewSeqIndexNegative(seq Exp, offendingNode Exp) *SeqIndexNegative {
	x := &SeqIndexNegative{seq: seq, offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}

func (*SeqIndexNegative) Is_ErrorMessage()           {}
func (*SeqIndexNegative) Id() string                 { return "seq.index.negative" }
func (x *SeqIndexNegative) Seq() Exp                 { return x.seq }
func (x *SeqIndexNegative) OffendingNode() ErrorNode { return x.offendingNode }
func (x *SeqIndexNegative) ReadableMessage() string {
	return "Index " + rt.Str(x.offendingNode) + " into " + rt.Str(x.seq) + " might be negative."
}
func (x *SeqIndexNegative) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewSeqIndexNegative(x.seq, offendingNode.(Exp))
}
func (*SeqIndexNegative) ProductPrefix() string    { return "SeqIndexNegative" }
func (x *SeqIndexNegative) ProductElements() []any { return []any{x.seq, x.offendingNode} }

// SeqIndexExceedsLength is the case class reasons.SeqIndexExceedsLength(seq, offendingNode).
type SeqIndexExceedsLength struct {
	AbstractErrorReasonBase
	seq           Exp
	offendingNode Exp
}

func NewSeqIndexExceedsLength(seq Exp, offendingNode Exp) *SeqIndexExceedsLength {
	x := &SeqIndexExceedsLength{seq: seq, offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}

func (*SeqIndexExceedsLength) Is_ErrorMessage()           {}
func (*SeqIndexExceedsLength) Id() string                 { return "seq.index.length" }
func (x *SeqIndexExceedsLength) Seq() Exp                 { return x.seq }
func (x *SeqIndexExceedsLength) OffendingNode() ErrorNode { return x.offendingNode }
func (x *SeqIndexExceedsLength) ReadableMessage() string {
	return "Index " + rt.Str(x.offendingNode) + " into " + rt.Str(x.seq) + " might exceed sequence length."
}
func (x *SeqIndexExceedsLength) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewSeqIndexExceedsLength(x.seq, offendingNode.(Exp))
}
func (*SeqIndexExceedsLength) ProductPrefix() string    { return "SeqIndexExceedsLength" }
func (x *SeqIndexExceedsLength) ProductElements() []any { return []any{x.seq, x.offendingNode} }

// MapKeyNotContained is the case class reasons.MapKeyNotContained(map, offendingNode).
type MapKeyNotContained struct {
	AbstractErrorReasonBase
	map_          Exp
	offendingNode Exp
}

func NewMapKeyNotContained(map_ Exp, offendingNode Exp) *MapKeyNotContained {
	x := &MapKeyNotContained{map_: map_, offendingNode: offendingNode}
	x.InitSelf(x)
	return x
}

func (*MapKeyNotContained) Is_ErrorMessage()           {}
func (*MapKeyNotContained) Id() string                 { return "map.key.contains" }
func (x *MapKeyNotContained) Map() Exp                 { return x.map_ }
func (x *MapKeyNotContained) OffendingNode() ErrorNode { return x.offendingNode }
func (x *MapKeyNotContained) ReadableMessage() string {
	return "Map " + rt.Str(x.map_) + " might not contain an entry at key " + rt.Str(x.offendingNode) + "."
}
func (x *MapKeyNotContained) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewMapKeyNotContained(x.map_, offendingNode.(Exp))
}
func (*MapKeyNotContained) ProductPrefix() string    { return "MapKeyNotContained" }
func (x *MapKeyNotContained) ProductElements() []any { return []any{x.map_, x.offendingNode} }

// QueryTimedOut is the case class reasons.QueryTimedOut(innerReason, queryTime).
type QueryTimedOut struct {
	AbstractErrorReasonBase
	innerReason ErrorReason
	queryTime   int
}

func NewQueryTimedOut(innerReason ErrorReason, queryTime int) *QueryTimedOut {
	x := &QueryTimedOut{innerReason: innerReason, queryTime: queryTime}
	x.InitSelf(x)
	return x
}

func (*QueryTimedOut) Is_ErrorMessage()           {}
func (x *QueryTimedOut) Id() string               { return x.innerReason.Id() }
func (x *QueryTimedOut) InnerReason() ErrorReason { return x.innerReason }
func (x *QueryTimedOut) QueryTime() int           { return x.queryTime }
func (x *QueryTimedOut) OffendingNode() ErrorNode { return x.innerReason.OffendingNode() }
func (x *QueryTimedOut) ReadableMessage() string {
	return x.innerReason.ReadableMessage() + " An SMT query timed out after " + fmt.Sprint(x.queryTime) + "ms."
}
func (x *QueryTimedOut) WithNode(offendingNode ErrorNode) ErrorMessage {
	return NewQueryTimedOut(x.innerReason.WithNode(offendingNode).(ErrorReason), x.queryTime)
}
func (*QueryTimedOut) ProductPrefix() string    { return "QueryTimedOut" }
func (x *QueryTimedOut) ProductElements() []any { return []any{x.innerReason, x.queryTime} }
