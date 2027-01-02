// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/reporter/Reporter.scala

package silver

import (
	"bufio"
	"errors"
	"fmt"
	"os"
	"strconv"
	"strings"
	"sync"

	"gobra-direct/viper/rt"
)

// Reporter is the trait of reporters.
type Reporter interface {
	Is_Reporter()
	// Name is the val name.
	Name() string
	Report(msg Message)
}

// NoopReporterT is the object NoopReporter.
type NoopReporterT struct{ _ byte }

var NoopReporter = &NoopReporterT{}

func (*NoopReporterT) Is_Reporter()       {}
func (*NoopReporterT) Name() string       { return "NoopReporter" }
func (*NoopReporterT) Report(msg Message) {}

// ConfigurableReporter is the trait of reporters that accept a frontend configuration.
type ConfigurableReporter interface {
	Reporter
	Is_ConfigurableReporter()
	SetConfig(c rt.Option[SilFrontendConfig])
}

// PluginAwareReporter is the trait of reporters that transform messages through plugins before reporting.
type PluginAwareReporter interface {
	Reporter
	Is_PluginAwareReporter()
	SetPluginManager(pm rt.Option[*SilverPluginManager])
	// Report is final in the trait; it dispatches to DoReport after the plugin transformation.
	DoReport(msg Message)
}

// PluginAwareReporterBase holds the state and the final report method of the PluginAwareReporter trait.
type PluginAwareReporterBase struct {
	rt.SelfHolder
	plugins rt.Option[*SilverPluginManager]
}

// InitPluginAwareReporterBase initialises the trait base with its self reference.
func (b *PluginAwareReporterBase) InitPluginAwareReporterBase(self PluginAwareReporter) {
	b.InitSelf(self)
}

func (*PluginAwareReporterBase) Is_Reporter()            {}
func (*PluginAwareReporterBase) Is_PluginAwareReporter() {}

// SetPluginManager sets the plugin manager.
func (b *PluginAwareReporterBase) SetPluginManager(pm rt.Option[*SilverPluginManager]) {
	b.plugins = pm
}

// Report is the final override of report: messages are transformed by the plugins, then reported through doReport.
func (b *PluginAwareReporterBase) Report(msg Message) {
	self := b.Self().(PluginAwareReporter)
	plgns, ok := b.plugins.Unpack()
	if !ok {
		self.DoReport(msg)
		return
	}
	switch m := msg.(type) {
	// We transform only EntrySuccessMessage and EntityFailureMessage, not OverallSuccessMessage and
	// OverallFailureMessage here, since the overall verification results are already transformed by the verifier
	// *before* reporting the corresponding message.
	case *EntitySuccessMessage:
		newResult := plgns.MapEntityVerificationResult(m.concerning, Success)
		self.DoReport(NewVerificationResultMessageFromResult(m.verifier, m.concerning, m.verificationTime, newResult, m.cached))
	case *EntityFailureMessage:
		newResult := plgns.MapEntityVerificationResult(m.concerning, m.result)
		self.DoReport(NewVerificationResultMessageFromResult(m.verifier, m.concerning, m.verificationTime, newResult, m.cached))
	default:
		self.DoReport(msg)
	}
}

// NewVerificationResultMessageFromResult is VerificationResultMessage.apply(verifier, entity, time, result, cached).
func NewVerificationResultMessageFromResult(verifier string, entity Entity, verificationTime Time, result VerificationResult, cached bool) VerificationResultMessage {
	return VerificationResultMessageObj.Apply3(verifier, entity, verificationTime, result, cached)
}

// CSVReporter is the case class CSVReporter(name, path) reporting into a CSV file.
type CSVReporter struct {
	PluginAwareReporterBase
	name    string
	path    string
	csvFile *bufio.Writer
	csvOS   *os.File
}

// NewCSVReporter opens the file at path in append mode, like new FileWriter(path, true).
func NewCSVReporter(name string, path string) *CSVReporter {
	f, err := os.OpenFile(path, os.O_WRONLY|os.O_CREATE|os.O_APPEND, 0o666)
	if err != nil {
		panic(rt.NewFileNotFoundException(path, err))
	}
	r := &CSVReporter{name: name, path: path, csvOS: f, csvFile: bufio.NewWriter(f)}
	r.InitPluginAwareReporterBase(r)
	return r
}

// NewCSVReporter2 is the auxiliary constructor def this() = this("csv_reporter", "report.csv").
func NewCSVReporter2() *CSVReporter {
	return NewCSVReporter("csv_reporter", "report.csv")
}

// This is the auxiliary constructor def this() = this("csv_reporter", "report.csv").
func (r *CSVReporter) This() *CSVReporter {
	return NewCSVReporter("csv_reporter", "report.csv")
}

func (r *CSVReporter) Name() string { return r.name }
func (r *CSVReporter) Path() string { return r.path }

// DoReport writes the message to the CSV file.
func (r *CSVReporter) DoReport(msg Message) {
	w := r.csvFile
	switch m := msg.(type) {
	case *AstConstructionFailureMessage:
		w.WriteString(fmt.Sprintf("AstConstructionFailureMessage,%d\n", m.astConstructionTime))
	case *AstConstructionSuccessMessage:
		w.WriteString(fmt.Sprintf("AstConstructionSuccessMessage,%d\n", m.astConstructionTime))
	case *OverallFailureMessage:
		w.WriteString(fmt.Sprintf("OverallFailureMessage,%d\n", m.verificationTime))
	case *OverallSuccessMessage:
		w.WriteString(fmt.Sprintf("OverallSuccessMessage,%d\n", m.verificationTime))
	case *ExceptionReport:
		w.WriteString(fmt.Sprintf("ExceptionReport,%s\n", m.e.Error()))
	case *ExternalDependenciesReport:
		for _, dep := range m.deps {
			w.WriteString(fmt.Sprintf("ExternalDependenciesReport,%s %s located at %s\n", dep.Name(), dep.Version(), dep.Location()))
		}
	case *AnnotationWarning:
		w.WriteString(fmt.Sprintf("AnnotationWarning,%s\n", m.text))
	case *WarningsDuringParsing:
		for _, report := range m.warnings {
			w.WriteString(fmt.Sprintf("WarningsDuringParsing,%s\n", rt.Str(report)))
		}
	case *WarningsDuringTypechecking:
		for _, report := range m.warnings {
			w.WriteString(fmt.Sprintf("WarningsDuringTypechecking,%s\n", rt.Str(report)))
		}
	case *WarningsDuringVerification:
		for _, report := range m.warnings {
			w.WriteString(fmt.Sprintf("WarningsDuringVerification,%s\n", rt.Str(report)))
		}
	case *InvalidArgumentsReport:
		for _, e := range m.errors {
			w.WriteString(fmt.Sprintf("WarningsDuringParsing,%s\n", e.String()))
		}
	case *EntitySuccessMessage:
		w.WriteString(fmt.Sprintf("EntitySuccessMessage,%s,%d, %t\n", m.concerning.Name(), m.verificationTime, m.cached))
	case *EntityFailureMessage:
		w.WriteString(fmt.Sprintf("EntityFailureMessage,%s,%d, %t\n", m.concerning.Name(), m.verificationTime, m.cached))
	case *BranchFailureMessage:
		w.WriteString(fmt.Sprintf("BranchFailureMessage,%s,%t\n", m.concerning.Name(), m.cached))
	case SimpleMessage, *CopyrightReport, *MissingDependencyReport, *BackendSubProcessReport,
		*InternalWarningMessage, *ConfigurationConfirmation, *BenchmarkingMessage:
		// Irrelevant for reporting
	case *QuantifierInstantiationsMessage:
		w.WriteString(m.String() + "\n")
	case *QuantifierChosenTriggersMessage:
		w.WriteString(m.String() + "\n")
	case *VerificationTerminationMessage:
		w.WriteString(m.String() + "\n")
	case *BlockReachedMessage:
		w.WriteString(m.String() + "\n")
	case *BlockFailureMessage:
		w.WriteString(m.String() + "\n")
	case *PathProcessedMessage:
		w.WriteString(m.String() + "\n")
	case *VerifierStateMessage:
		// The rendered state spans multiple lines; escape line breaks to keep one record per line
		w.WriteString(strings.ReplaceAll(m.String(), "\n", "\\n") + "\n")
	default:
		fmt.Println("Cannot properly print message of unsupported type: " + msg.String())
	}
	w.Flush()
}

// StdIOReporter is the case class StdIOReporter(name, timeInfo) reporting to standard output.
type StdIOReporter struct {
	PluginAwareReporterBase
	name     string
	timeInfo bool
	// config is the protected var config of the ConfigurableReporter trait (mixin state).
	config  rt.Option[SilFrontendConfig]
	counter int
}

// NewStdIOReporter is the case class constructor.
func NewStdIOReporter(name string, timeInfo bool) *StdIOReporter {
	r := &StdIOReporter{name: name, timeInfo: timeInfo}
	r.InitPluginAwareReporterBase(r)
	return r
}

func (r *StdIOReporter) Name() string             { return r.name }
func (r *StdIOReporter) TimeInfo() bool           { return r.timeInfo }
func (r *StdIOReporter) Is_ConfigurableReporter() {}

// SetConfig is the setConfig method of the ConfigurableReporter trait.
func (r *StdIOReporter) SetConfig(c rt.Option[SilFrontendConfig]) {
	r.config = c
}

// timeStr: includes the unit name (e.g., seconds, sec, or s).
func (r *StdIOReporter) timeStr(millis Time) string {
	return FormatPkg.FormatMillisReadably(millis)
}

func stdIOPlurals(numThings int) string {
	if numThings == 1 {
		return ""
	}
	return "s"
}

// bulletFmt is s"%${num_items.toString.length}d".
func stdIOBulletFmt(numItems int) string {
	return "%" + strconv.Itoa(len(strconv.Itoa(numItems))) + "d"
}

func (r *StdIOReporter) shouldReportPartial() bool {
	c, ok := r.config.Unpack()
	if !ok {
		return false
	}
	return c.ReportPartialResults().GetOrElse(func() bool { return false })
}

// DoReport prints the message to standard output.
func (r *StdIOReporter) DoReport(msg Message) {
	switch m := msg.(type) {
	case *AstConstructionFailureMessage:
		numErrors := len(m.result.errors)
		if !r.timeInfo {
			fmt.Println(fmt.Sprintf("AST construction resulted in %d error%s:", numErrors, stdIOPlurals(numErrors)))
		} else {
			fmt.Println(fmt.Sprintf("AST construction resulted in %d error%s in %s:", numErrors, stdIOPlurals(numErrors), r.timeStr(m.astConstructionTime)))
		}
		for n, e := range m.result.errors {
			fmt.Println(fmt.Sprintf("  [%s] %s", fmt.Sprintf(stdIOBulletFmt(numErrors), n), e.ReadableMessage()))
		}

	case *AstConstructionSuccessMessage:
		if !r.timeInfo {
			fmt.Println("the file represents a consistent Viper program.")
		} else {
			fmt.Println(fmt.Sprintf("the file represents a consistent Viper program; constructed AST in %s.", r.timeStr(m.astConstructionTime)))
		}

	case *OverallFailureMessage:
		numErrors := len(m.result.errors)
		if !r.timeInfo {
			fmt.Println(fmt.Sprintf("%s found %d error%s:", m.verifier, numErrors, stdIOPlurals(numErrors)))
		} else {
			fmt.Println(fmt.Sprintf("%s found %d error%s in %s:", m.verifier, numErrors, stdIOPlurals(numErrors), r.timeStr(m.verificationTime)))
		}
		for n, e := range m.result.errors {
			fmt.Println(fmt.Sprintf("  [%s] %s", fmt.Sprintf(stdIOBulletFmt(numErrors), n), e.ReadableMessage()))
		}

	case *OverallSuccessMessage:
		if !r.timeInfo {
			fmt.Println(fmt.Sprintf("%s finished verification successfully.", m.verifier))
		} else {
			fmt.Println(fmt.Sprintf("%s finished verification successfully in %s.", m.verifier, r.timeStr(m.verificationTime)))
		}

	case *ExceptionReport:
		// Theoretically, we may encounter an exceptional message that has
		// not yet been reported via AbortedExceptionally. This can happen
		// if we encounter exeptions in e.g. the parser.
		fmt.Println(fmt.Sprintf("Verification aborted exceptionally: %s", m.e.Error()))
		rt.PrintStackTrace(os.Stdout, m.e)
		if cause := errors.Unwrap(m.e); cause != nil {
			fmt.Println(fmt.Sprintf("  Cause: %s", cause.Error()))
		}

	case *ExternalDependenciesReport:
		parts := make([]string, 0, len(m.deps))
		for _, dep := range m.deps {
			parts = append(parts, fmt.Sprintf("  %s %s, located at %s.", dep.Name(), dep.Version(), dep.Location()))
		}
		fmt.Println("The following dependencies are used:\n" + strings.Join(parts, "\n"))

	case *WarningsDuringParsing:
		for _, w := range m.warnings {
			fmt.Println(w.String())
		}

	case *WarningsDuringTypechecking:
		for _, w := range m.warnings {
			fmt.Println(w.String())
		}

	case *WarningsDuringVerification:
		for _, w := range m.warnings {
			fmt.Println(w.String())
		}

	case *AnnotationWarning:
		fmt.Println(fmt.Sprintf("Annotation warning: %s", m.text))

	case *InvalidArgumentsReport:
		for _, e := range m.errors {
			fmt.Println(fmt.Sprintf("  %s", e.ReadableMessage()))
		}
		fmt.Println("Run with just --help for usage and options")

	case *ExecutionTraceReport:
		fmt.Println("Execution trace for the last run:")
		fmt.Println("  Members:")
		for _, t := range m.memberTraces {
			fmt.Println(fmt.Sprintf("    %s", rt.Str(t)))
		}
		fmt.Println("  Axioms:")
		for _, t := range m.axioms {
			fmt.Println(fmt.Sprintf("    %s", rt.Str(t)))
		}
		fmt.Println("  FunctionPostAxioms:")
		for _, a := range m.functionPostAxioms {
			fmt.Println(fmt.Sprintf("    %s", rt.Str(a)))
		}

	case *CopyrightReport:
		fmt.Println(m.text)

	case *BackendSubProcessReport:
		// Not relevant to the end user

	case *MissingDependencyReport:
		fmt.Println(fmt.Sprintf("encountered missing dependency: %s", m.text))

	// These get reported without being transformed by any plugins, it would be an issue if we printed them to STDOUT.
	case *EntitySuccessMessage:
		if r.shouldReportPartial() {
			fmt.Println(m.String())
		}
	case *EntityFailureMessage:
		if r.shouldReportPartial() {
			fmt.Println(m.String())
		}
	case *BranchFailureMessage:
		if r.shouldReportPartial() {
			fmt.Println(m.String())
		}
	case *ConfigurationConfirmation:
		// TODO  use for progress reporting
		// println( s"Configuration confirmation: $text" )
	case *InternalWarningMessage:
		// TODO  use for progress reporting
		// println( s"Internal warning: $text" )
	case SimpleMessage:
		// println( sm.text )
	case *QuantifierInstantiationsMessage:
		// too verbose, do not print
	case *QuantifierChosenTriggersMessage:
		// too verbose, do not print
	case *BlockReachedMessage:
		// too verbose, do not print
	case *BlockFailureMessage:
		// too verbose, do not print
	case *PathProcessedMessage:
		// too verbose, do not print
	case *VerifierStateMessage:
		if !r.timeInfo {
			fmt.Println(fmt.Sprintf("%s has been working on %s without visible progress. Current state:", m.verifier, m.concerning.Name()))
		} else {
			fmt.Println(fmt.Sprintf("%s has been working on %s without visible progress for %s. Current state:", m.verifier, m.concerning.Name(), r.timeStr(m.millisSinceProgress)))
		}
		for _, line := range rt.LinesIterator(m.state.Render()) {
			fmt.Println(fmt.Sprintf("  %s", line))
		}
	case *VerificationTerminationMessage:
	case *BenchmarkingMessage:
	default:
		fmt.Println("Cannot properly print message of unsupported type: " + msg.String())
	}
	r.counter = r.counter + 1
}

// PollingReporter is the case class PollingReporter(name, pass_through_reporter): it stores the messages it
// receives and reports them upon polling.
type PollingReporter struct {
	PluginAwareReporterBase
	name                string
	passThroughReporter Reporter
	// messages is the var messages: a FIFO queue.
	messages []Message
	// mu guards the methods that were synchronized in Scala.
	mu sync.Mutex
}

// NewPollingReporter is the case class constructor.
func NewPollingReporter(name string, passThroughReporter Reporter) *PollingReporter {
	r := &PollingReporter{name: name, passThroughReporter: passThroughReporter, messages: []Message{}}
	r.InitPluginAwareReporterBase(r)
	return r
}

func (r *PollingReporter) Name() string { return r.name }

// Pass_through_reporter is the case class field pass_through_reporter.
func (r *PollingReporter) Pass_through_reporter() Reporter { return r.passThroughReporter }

// DoReport is synchronized in Scala: it enqueues the message and forwards it to the pass-through reporter.
func (r *PollingReporter) DoReport(msg Message) {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.messages = append(r.messages, msg)
	r.passThroughReporter.Report(msg)
}

// GetNewMessage is synchronized in Scala: it dequeues the oldest message.
func (r *PollingReporter) GetNewMessage() Message {
	r.mu.Lock()
	defer r.mu.Unlock()
	if len(r.messages) == 0 {
		panic(rt.NewNoSuchElementException("empty collection"))
	}
	m := r.messages[0]
	r.messages = r.messages[1:]
	return m
}

// HasNewMessage is synchronized in Scala: it reports whether the queue is non-empty.
func (r *PollingReporter) HasNewMessage() bool {
	r.mu.Lock()
	defer r.mu.Unlock()
	return len(r.messages) > 0
}

// Plugins is the protected var plugins of the PluginAwareReporter trait.
func (b *PluginAwareReporterBase) Plugins() rt.Option[*SilverPluginManager] { return b.plugins }

// Config is the protected var config of the ConfigurableReporter trait (mixin state of StdIOReporter).
func (r *StdIOReporter) Config() rt.Option[SilFrontendConfig] { return r.config }

// Counter is the var counter of StdIOReporter.
func (r *StdIOReporter) Counter() int { return r.counter }

// SetCounter is the setter of the var counter.
func (r *StdIOReporter) SetCounter(v int) { r.counter = v }

// CsvFile is the val csv_file of CSVReporter.
func (r *CSVReporter) CsvFile() *bufio.Writer { return r.csvFile }

// Messages is the var messages of PollingReporter.
func (r *PollingReporter) Messages() []Message { return r.messages }

// SetMessages is the setter of the var messages.
func (r *PollingReporter) SetMessages(v []Message) { r.messages = append([]Message{}, v...) }

// Csv_file is the val csv_file of CSVReporter (members.tsv name).
func (r *CSVReporter) Csv_file() *bufio.Writer { return r.csvFile }

func (*CSVReporter) ProductPrefix() string      { return "CSVReporter" }
func (r *CSVReporter) ProductElements() []any   { return []any{r.name, r.path} }
func (*StdIOReporter) ProductPrefix() string    { return "StdIOReporter" }
func (r *StdIOReporter) ProductElements() []any { return []any{r.name, r.timeInfo} }
func (*PollingReporter) ProductPrefix() string  { return "PollingReporter" }
func (r *PollingReporter) ProductElements() []any {
	return []any{r.name, r.passThroughReporter}
}
