// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/reporting/Reporter.scala
// at Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06, blob 11aa006bd1bfbe254e0b91dd80ba15a160acb536.
// WithoutBuiltinSources and the two write overloads are in reporter_output_path.go.
//
// Translation notes:
//   - Case classes are value structs. The parameter `name` is the field ReporterName, because Go
//     does not allow a field and a method Name on one type. Scala's default arguments are supplied
//     by NewStdIOReporter and NewFileWriterReporter; a zero value does NOT have the defaults
//     (name, level, streamErrs). Named arguments and copy(...) are assignments to the result.
//   - An exception escaping from Scala's report is a panic with the corresponding error.
//   - The class logger viper.gobra.reporting.FileWriterReporter inherits the level and appender of
//     viper.gobra; as in the root package, that is the default slog logger. It is looked up at
//     each use, so the lazy val has no counterpart. scala-logging evaluates a message only if its
//     level is enabled; so do logError and logInfo.
//   - FileWriterReporter cannot import context_messages or frontend, nor be placed above them:
//     frontend.Config constructs it, and context_messages imports frontend/info, which imports
//     frontend. It matches the messages declared there through the *Report interfaces below, which
//     the declaring packages assert that they implement. No message implements two of them.
//   - This package may import ast/frontend (the parser AST), which does not import reporting. It
//     must not import frontend, frontend/info or ast/internal, which do.
//
// Output paths use util.OutputUnixUTF8Path, i.e. not the Darwin (Unicode normalization) or
// Windows default file system.
package reporting

import (
	"context"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"log/slog"
	"os"
	"path/filepath"

	"gobra-direct/util"
)

type GobraReporter interface {
	Name() string
	Report(msg GobraMessage)
}

type noopReporter struct{}

// NoopReporter is the singleton object NoopReporter.
var NoopReporter GobraReporter = noopReporter{}

func (noopReporter) Name() string        { return "NoopReporter" }
func (noopReporter) Report(GobraMessage) {}

// reporterLevel is ch.qos.logback.classic.Level, restricted to the levels Reporter.scala refers to.
type reporterLevel int32

const (
	reporterLevelDebug reporterLevel = 10000 // Level.DEBUG
	reporterLevelInfo  reporterLevel = 20000 // Level.INFO, i.e. LoggerDefaults.DefaultLevel
)

func (l reporterLevel) ToInt() int32 { return int32(l) }

// isGreaterOrEqual is Level.isGreaterOrEqual.
func (l reporterLevel) isGreaterOrEqual(other LogbackHighlighterLevel) bool {
	return l.ToInt() >= other.ToInt()
}

type StdIOReporter struct {
	ReporterName string
	Level        LogbackHighlighterLevel
}

// NewStdIOReporter is StdIOReporter().
func NewStdIOReporter() StdIOReporter {
	return StdIOReporter{ReporterName: "stdout_reporter", Level: reporterLevelInfo}
}

var _ GobraReporter = StdIOReporter{}

func (r StdIOReporter) Name() string { return r.ReporterName }

func (r StdIOReporter) Report(msg GobraMessage) {
	if m, ok := msg.(CopyrightReport); ok {
		fmt.Println(m.Text)
	} else if reporterLevelDebug.isGreaterOrEqual(r.Level) {
		fmt.Println(msg.String())
	}
}

// ParsedInputReport is frontend.ParsedInputMessage as matched by FileWriterReporter. GetAstFormatted
// returns `() => ast().formatted`; the program must not be computed before that function is called.
type ParsedInputReport interface {
	GobraMessage
	GetInput() string
	GetAstFormatted() func() string
}

// TypeCheckSuccessReport is TypeCheckSuccessMessage as matched by FileWriterReporter.
type TypeCheckSuccessReport interface {
	TypeCheckMessage
	GetErasedGhostCode() func() string
	GetGoifiedGhostCode() func() string
}

// TypeCheckFailureReport is TypeCheckFailureMessage as matched by FileWriterReporter.
type TypeCheckFailureReport interface {
	TypeCheckMessage
	GetResult() []VerifierError
}

// TypeCheckDebugReport is TypeCheckDebugMessage as matched by FileWriterReporter.
type TypeCheckDebugReport interface {
	TypeCheckMessage
	GetDebugTypeInfo() func() string
}

// InternalProgramReport is DesugaredMessage or AppliedInternalTransformsMessage as matched by
// FileWriterReporter, which treats them alike. GetInternalFormatted returns
// `() => internal().formatted`; the program must not be computed before that function is called.
type InternalProgramReport interface {
	GobraMessage
	GetInputs() []string
	GetInternalFormatted() func() string
}

type FileWriterReporter struct {
	ReporterName  string
	Unparse       bool
	EraseGhost    bool
	Goify         bool
	Debug         bool
	PrintInternal bool
	PrintVpr      bool
	PrintSIFVpr   bool
	StreamErrs    bool
}

// NewFileWriterReporter is FileWriterReporter().
func NewFileWriterReporter() FileWriterReporter {
	return FileWriterReporter{ReporterName: "filewriter_reporter", StreamErrs: true}
}

var _ GobraReporter = FileWriterReporter{}

func (r FileWriterReporter) Name() string { return r.ReporterName }

func (r FileWriterReporter) Report(msg GobraMessage) {
	switch m := msg.(type) {
	case PreprocessedInputMessage:
		if input, ok := reporterWithoutBuiltinSource(m.Input); ok && r.Unparse {
			r.writeInput(input, "gobrafied", m.PreprocessedContent())
		}
	case ParsedInputReport:
		if input, ok := reporterWithoutBuiltinSource(m.GetInput()); ok && r.Unparse {
			r.writeInput(input, "unparsed", m.GetAstFormatted()())
		}
	case TypeCheckSuccessReport:
		if inputs, ok := reporterWithoutBuiltinSources(m.GetInputs()); ok {
			if r.EraseGhost {
				r.write(inputs, "ghostLess", m.GetErasedGhostCode()())
			}
			if r.Goify {
				r.write(inputs, "go", m.GetGoifiedGhostCode()())
			}
		}
	case TypeCheckDebugReport:
		if inputs, ok := reporterWithoutBuiltinSources(m.GetInputs()); ok && r.Debug {
			r.write(inputs, "debugType", m.GetDebugTypeInfo()())
		}
	case InternalProgramReport:
		if inputs, ok := reporterWithoutBuiltinSources(m.GetInputs()); ok && r.PrintInternal {
			r.write(inputs, "internal", m.GetInternalFormatted()())
		}
	case GeneratedViperMessage:
		if inputs, ok := reporterWithoutBuiltinSources(m.Inputs); ok && r.PrintVpr {
			r.write(inputs, "vpr", m.VprAstFormatted())
		}
	case ChoppedViperMessage:
		// The source does not filter builtin sources here.
		if r.PrintVpr {
			r.write(m.Inputs, fmt.Sprintf("chopped%d.vpr", m.Idx), m.VprAstFormatted())
		}
	case ChoppedProgressMessage:
		r.logInfo(m.String)
	case SIFEncodedViperMessage:
		if inputs, ok := reporterWithoutBuiltinSources(m.Inputs); ok && r.PrintSIFVpr {
			r.write(inputs, "sif.vpr", m.VprAstFormatted())
		}
	case CopyrightReport:
		fmt.Println(m.Text)
	// Stream errors here
	case GobraEntityFailureMessage:
		if failure, ok := m.Result.(Failure); ok && r.StreamErrs {
			streamErrors(r, failure.errors)
		}
	case ParserErrorMessage:
		if r.StreamErrs {
			streamErrors(r, m.Result)
		}
	case TypeCheckFailureReport:
		if r.StreamErrs {
			streamErrors(r, m.GetResult())
		}
	case TransformerFailureMessage:
		if r.StreamErrs {
			streamErrors(r, m.Result)
		}
	default: // ignore
	}
}

func streamErrors[E VerifierError](r FileWriterReporter, errs []E) {
	for _, err := range errs {
		r.logError(func() string { return "Error at: " + err.FormattedMessage() })
	}
}

func (FileWriterReporter) logError(msg func() string) {
	if logger := slog.Default(); logger.Enabled(context.Background(), slog.LevelError) {
		logger.Error(msg())
	}
}

func (FileWriterReporter) logInfo(msg func() string) {
	if logger := slog.Default(); logger.Enabled(context.Background(), slog.LevelInfo) {
		logger.Info(msg())
	}
}

func (FileWriterReporter) write(inputs []string, fileExt, content string) {
	if err := reporterWriteInputs[util.OutputUnixUTF8Path, string](reporterFileOutput{}, inputs, fileExt, content); err != nil {
		panic(err)
	}
}

func (FileWriterReporter) writeInput(input, fileExt, content string) {
	if err := reporterWriteInput[util.OutputUnixUTF8Path, string](reporterFileOutput{}, input, fileExt, content); err != nil {
		panic(err)
	}
}

// reporterFileOutput performs the output calls on the default file system. A java.io.File is
// represented by its path.
type reporterFileOutput struct{}

var _ ReporterOutputRuntime[util.OutputUnixUTF8Path, string] = reporterFileOutput{}

func (reporterFileOutput) PathsGet(input string) (util.OutputUnixUTF8Path, error) {
	return util.NewOutputUnixUTF8Path(input)
}

func (reporterFileOutput) ToFile(path util.OutputUnixUTF8Path) (string, error) {
	return path.String(), nil
}

func (reporterFileOutput) PathString(path util.OutputUnixUTF8Path) string { return path.String() }

// IsUnsupportedOperationException is always false: only Path.toFile of a non-default file system
// throws this exception. In particular, an ENOTSUP of the operating system is an IOException.
func (reporterFileOutput) IsUnsupportedOperationException(error) bool { return false }

func (reporterFileOutput) Println(text string) { fmt.Println(text) }

// WriteStringToFileUTF8 is FileUtils.writeStringToFile(file, content, UTF_8) of commons-io 2.8.0,
// including its creation of missing parent directories and its error messages, which are followed
// by the cause where the operating system reports one.
func (reporterFileOutput) WriteStringToFileUTF8(file, content string) (err error) {
	info, statErr := os.Stat(file)
	exists := statErr == nil
	if exists && info.IsDir() {
		return errors.New("File '" + file + "' exists but is a directory")
	}
	if !exists {
		parent := filepath.Dir(file)
		if mkdirErr := os.MkdirAll(parent, 0o777); mkdirErr != nil {
			return fmt.Errorf("Directory '%s' could not be created: %w", parent, mkdirErr)
		}
	}
	out, err := os.OpenFile(file, os.O_WRONLY|os.O_CREATE|os.O_TRUNC, 0o666)
	if err != nil {
		if exists && errors.Is(err, fs.ErrPermission) {
			return fmt.Errorf("File '%s' cannot be written to: %w", file, err)
		}
		return err
	}
	defer func() { err = errors.Join(err, out.Close()) }()
	_, err = io.WriteString(out, content)
	return err
}
