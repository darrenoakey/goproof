// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/reporting/MultiRunRecorder.scala

package silicon

import (
	"fmt"
	"strings"

	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// WARNING: The recording functionality provided by this file is *not thread-safe*!
// It is advised to run Silicon with --numberOfParallelVerifiers 1 when using recorders.
//
// NOTE: Running the full test suite, i.e. `sbt> test`, runs multiple unit tests, and each of these runs
// is likely to overwrite the previous recordings. If you're interested in recording data from the core test
// suite (i.e. all Viper test files), the run `sbt> testOnly viper.silicon.tests.SiliconTests`.

// WARNING: Not thread-safe!
//
// TODO: Investigate if it is possible to base this class on a logging framework (e.g. slf4j) or a Viper reporter
//
// TODO: Investigate if the recorders can be unified with the loggers that are used if command-line
//       option -L<logger> is provided

// MultiRunRecorder is the trait of recorders that persist data across multiple verification runs.
type MultiRunRecorder interface {
	silver.StatefulComponent
	Is_MultiRunRecorder()
	Source() rt.Option[string]
	detectSourceChange() bool
	onSourceChanged(previousSource rt.Option[string], currentSource rt.Option[string])
}

// MultiRunRecorderBase holds the state and default behaviour of the MultiRunRecorder trait.
type MultiRunRecorderBase struct {
	rt.SelfHolder
	// Left() means we haven't seen a source yet
	lastSeenSource rt.Either[any, rt.Option[string]]
}

// InitMultiRunRecorderBase initialises the trait base with its self reference.
func (b *MultiRunRecorderBase) InitMultiRunRecorderBase(self MultiRunRecorder) {
	b.InitSelf(self)
	b.lastSeenSource = rt.Left[any, rt.Option[string]](nil)
}

func (*MultiRunRecorderBase) Is_MultiRunRecorder() {}

func (b *MultiRunRecorderBase) detectSourceChange() bool {
	var previousSource rt.Option[string]
	if b.lastSeenSource.IsRight() {
		previousSource = b.lastSeenSource.RightGet()
	} else {
		previousSource = rt.None[string]()
	}
	currentSource := b.Self().(MultiRunRecorder).Source()
	changed := !rt.Equal(previousSource, currentSource)

	if changed {
		b.lastSeenSource = rt.Right[any, rt.Option[string]](currentSource)

		b.Self().(MultiRunRecorder).onSourceChanged(previousSource, currentSource)
	}

	return changed
}

func (*MultiRunRecorderBase) Start() { /* nothing to do */ }
func (*MultiRunRecorderBase) Reset() { /* nothing to do */ }
func (*MultiRunRecorderBase) Stop()  { /* nothing to do */ }

// PrintWriterBasedMultiRunRecorder is the abstract class of recorders that write to a PrintWriter.
type PrintWriterBasedMultiRunRecorder interface {
	MultiRunRecorder
	Is_PrintWriterBasedMultiRunRecorder()
	Sink() *silver.JPrintWriter
	formatNewSource(newSource rt.Option[string]) string
}

// PrintWriterBasedMultiRunRecorderBase holds the state and default behaviour of PrintWriterBasedMultiRunRecorder.
type PrintWriterBasedMultiRunRecorderBase struct {
	MultiRunRecorderBase
}

func (*PrintWriterBasedMultiRunRecorderBase) Is_PrintWriterBasedMultiRunRecorder() {}

func (b *PrintWriterBasedMultiRunRecorderBase) formatNewSource(newSource rt.Option[string]) string {
	sep := strings.Repeat("-", 10)

	if newSource.IsDefined() {
		s := newSource.Get()
		return fmt.Sprintf("\n%s %s %s\n", sep, s, sep)
	}
	return fmt.Sprintf("\n%s New unnamed source %s\n", sep, sep)
}

func (b *PrintWriterBasedMultiRunRecorderBase) Reset() {
	b.Self().(PrintWriterBasedMultiRunRecorder).Sink().Flush()

	b.MultiRunRecorderBase.Reset()
}

// BufferingPrintWriterBasedMultiRunRecorder is the abstract class of recorders that buffer data per source.
type BufferingPrintWriterBasedMultiRunRecorder interface {
	PrintWriterBasedMultiRunRecorder
	Is_BufferingPrintWriterBasedMultiRunRecorder()
	writeAndClearRecordedData()
}

// BufferingPrintWriterBasedMultiRunRecorderBase holds the state and default behaviour of BufferingPrintWriterBasedMultiRunRecorder.
type BufferingPrintWriterBasedMultiRunRecorderBase struct {
	PrintWriterBasedMultiRunRecorderBase
}

func (*BufferingPrintWriterBasedMultiRunRecorderBase) Is_BufferingPrintWriterBasedMultiRunRecorder() {
}

func (b *BufferingPrintWriterBasedMultiRunRecorderBase) onSourceChanged(previousSource rt.Option[string], currentSource rt.Option[string]) {
	b.Self().(BufferingPrintWriterBasedMultiRunRecorder).writeAndClearRecordedData()

	b.Self().(PrintWriterBasedMultiRunRecorder).Sink().Println(b.Self().(PrintWriterBasedMultiRunRecorder).formatNewSource(currentSource))
}

func (b *BufferingPrintWriterBasedMultiRunRecorderBase) Stop() {
	b.Self().(BufferingPrintWriterBasedMultiRunRecorder).writeAndClearRecordedData()

	b.PrintWriterBasedMultiRunRecorderBase.MultiRunRecorderBase.Stop()
}

// MultiRunRecordersT is the object that keeps track of all named recorders.
type MultiRunRecordersT struct {
 sourceRecorders *sourceMultiRunRecordersOwner
 sourceNativeAccess bool
	recorders *rt.MutMap[string, MultiRunRecorder]
	sinks     *rt.Buffer[*silver.JPrintWriter]
	// The source is set by the Silicon verifier (in method [[viper.silicon.Silicon.verify]]) after parsing and type
	// checking but before consistency checks and verification.
	source rt.Option[string]
}

// MultiRunRecorders is the singleton of MultiRunRecordersT.
var MultiRunRecorders = newMultiRunRecorders()

func newMultiRunRecorders() *MultiRunRecordersT {
	return &MultiRunRecordersT{
		recorders: rt.NewMutMap[string, MultiRunRecorder](),
		sinks:     rt.NewBuffer[*silver.JPrintWriter](),
		source:    rt.None[string](),
	}
}

func (m *MultiRunRecordersT) Source() rt.Option[string]     { m.requireOrdinarySourceMultiRunRecorders(); return m.source }
func (m *MultiRunRecordersT) SetSource(s rt.Option[string]) { m.requireOrdinarySourceMultiRunRecorders(); m.source = s }
func (m *MultiRunRecordersT) config() *Config               { m.requireOrdinarySourceMultiRunRecorders(); return VerifierObj.Config() }

func (m *MultiRunRecordersT) Start() {
 if m.sourceRecorders!=nil{if !sourceMultiRunRecordersLifecycle(m,"Start"){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected MultiRunRecorders lifecycle held"})};return};m.requireOrdinarySourceMultiRunRecorders()
	rt.Assert(m.recorders.IsEmpty(), nil)
	rt.Assert(m.sinks.IsEmpty(), nil)
}

func (m *MultiRunRecordersT) sink(name string) *silver.JPrintWriter { m.requireOrdinarySourceMultiRunRecorders();
	writer := silver.Common.PrintWriter(
		rt.NewPath(m.config().TempDirectory().Apply(), name+".log"), false, false)

	m.sinks.Append(writer)

	return writer
}

// Get returns the recorder named name, creating it with newRecorder (the Go counterpart of the reflective
// construction of R with the (PrintWriter, () => Option[String]) constructor) on first use.
// The caller casts the result to the concrete recorder type with rt.As.
func (m *MultiRunRecordersT) Get(name string, newRecorder func(sink *silver.JPrintWriter, sourceProvider func() rt.Option[string]) MultiRunRecorder) MultiRunRecorder { m.requireOrdinarySourceMultiRunRecorders();
	recorder := m.recorders.GetOrElseUpdate(name, func() MultiRunRecorder {
		return newRecorder(m.sink(name), func() rt.Option[string] { return m.Source() })
	})

	return recorder
}

func (m *MultiRunRecordersT) Reset() {
 if m.sourceRecorders!=nil{if !sourceMultiRunRecordersLifecycle(m,"Reset"){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected MultiRunRecorders lifecycle held"})};return};m.requireOrdinarySourceMultiRunRecorders()
	for _, r := range m.recorders.Values() {
		r.Reset()
	}
	for _, s := range m.sinks.ToSeq() {
		s.Flush()
	}
}

func (m *MultiRunRecordersT) Stop() {
 if m.sourceRecorders!=nil{if !sourceMultiRunRecordersLifecycle(m,"Stop"){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected MultiRunRecorders lifecycle held"})};return};m.requireOrdinarySourceMultiRunRecorders()
	for _, r := range m.recorders.Values() {
		r.Stop()
	}
	for _, s := range m.sinks.ToSeq() {
		s.Close()
	}

	m.recorders.Clear()
	m.sinks.Clear()
}
