// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/utility/AstGeneratorBase.scala

package server

import (
	"fmt"
	"strings"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// AstGeneratorBase is the base class for AST generators. The parameter T determines the type of AST returned,
// currently either PProgram or Program
type AstGeneratorBase[T any] interface {
	ProgramDefinitionsProvider // declares Frontend_, the backend that reads and parses the file
	Is_AstGeneratorBase()

	// GetResult extracts the result of type T from the frontend
	GetResult() T

	// GenerateViperAstImpl parses and translates a Viper file into the appropriate AST type.
	//
	// Throws an exception when passed a non-existent file!
	GenerateViperAstImpl(vpr_file_path string, loader rt.Option[silver.FileLoader]) rt.Option[T]

	FlagWhiteList() []string
	OptionWhiteList() []string
}

// AstGeneratorBaseBase holds the state and behaviour of the abstract class AstGeneratorBase.
type AstGeneratorBaseBase[T any] struct {
	ProgramDefinitionsProviderBase
	logger_         *logging.Logger
	reporter_       silver.Reporter
	argList         []string
	disablePlugins  bool
	flagWhiteList   []string
	optionWhiteList []string
}

func (b *AstGeneratorBaseBase[T]) InitAstGeneratorBase(self AstGeneratorBase[T], logger_ *logging.Logger, reporter_ silver.Reporter, argList []string, disablePlugins bool) {
	b.InitProgramDefinitionsProvider(self)
	b.logger_ = logger_
	b.reporter_ = reporter_
	b.argList = argList
	b.disablePlugins = disablePlugins
	b.flagWhiteList = []string{"--disableDefaultPlugins", "--disableAdtPlugin", "--disableTerminationPlugin"}
	b.optionWhiteList = []string{"--plugin"}
}

func (*AstGeneratorBaseBase[T]) Is_AstGeneratorBase() {}

// GenerateViperAstImpl parses and translates a Viper file into the appropriate AST type.
//
// Throws an exception when passed a non-existent file!
func (b *AstGeneratorBaseBase[T]) GenerateViperAstImpl(vpr_file_path string, loader rt.Option[silver.FileLoader]) rt.Option[T] {
	self := b.Self().(AstGeneratorBase[T])

	if !Helpers.ValidateViperFile(vpr_file_path) {
		b.logger_.Error(fmt.Sprintf("No such file: `%s`", vpr_file_path))
		panic(NewNoSuchFileException(vpr_file_path))
	}

	b.logger_.Info(fmt.Sprintf("Parsing `%s` ...", vpr_file_path))

	// We need to pass all arguments relevant to AST creation to the frontend (e.g. everything plugin-related), but we
	// cannot pass any backend-specific arguments, since the argument parser used here does not know those and argument
	// parsing would fail.
	// So for now, we use a whitelist of arguments that are relevant for AST creation and pass only those.
	filteredArgs := []string{vpr_file_path}
	for _, option := range self.OptionWhiteList() {
		optionArgIndex := rt.IndexOf(b.argList, option)
		if optionArgIndex != -1 {
			// argument is the next item in the argList
			filteredArgs = rt.Concat(rt.Take(rt.Drop(b.argList, optionArgIndex), 2), filteredArgs)
		} else {
			if arg, ok := rt.Find(b.argList, func(a string) bool { return strings.HasPrefix(a, option+"=") }).Unpack(); ok {
				filteredArgs = rt.Prepend(arg, filteredArgs)
			}
		}
	}
	for _, flag := range self.FlagWhiteList() {
		flagArgIndex := rt.IndexOf(b.argList, flag)
		if flagArgIndex != -1 {
			filteredArgs = rt.Prepend(b.argList[flagArgIndex], filteredArgs)
		}
	}
	frontend := self.Frontend_()
	frontend.Execute(filteredArgs, loader)
	if frontend.SaProgram().IsDefined() || frontend.PProgram().IsDefined() {
		pprog := frontend.SaProgram().GetOrElse(func() any { return frontend.PProgram().Get() })
		frontend.Reporter().Report(silver.NewPProgramReport(frontend.SaProgram().IsDefined(), pprog.(*silver.PProgram)))
	}
	if frontend.Program().IsDefined() {
		self.ReportProgramStats()
	}
	if len(frontend.Errors()) == 0 {
		return rt.Some(self.GetResult())
	} else {
		b.logger_.Info(fmt.Sprintf("Errors occurred while translating `%s`: %s", vpr_file_path, rt.Str(frontend.Errors())))
		return rt.None[T]()
	}
}

// FlagWhiteList: parameters that are relevant for AST creation and are boolean flags
func (b *AstGeneratorBaseBase[T]) FlagWhiteList() []string { return b.flagWhiteList }

// OptionWhiteList: parameters that are relevant for AST creation and are passed additional values
func (b *AstGeneratorBaseBase[T]) OptionWhiteList() []string { return b.optionWhiteList }

// NoSuchFileException is java.nio.file.NoSuchFileException.
type NoSuchFileException struct{ rt.Throwable }

func NewNoSuchFileException(file string) *NoSuchFileException {
	return &NoSuchFileException{rt.NewThrowable("java.nio.file.NoSuchFileException", file)}
}
