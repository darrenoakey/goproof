// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/utility/ViperAstGenerator.scala

package server

import (
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type ViperAstGenerator struct {
	AstGeneratorBaseBase[*silver.Program]
	frontend_ silver.SilFrontend
}

func NewViperAstGenerator(logger_ *logging.Logger, reporter_ silver.Reporter, argList []string, disablePlugins bool) *ViperAstGenerator {
	x := &ViperAstGenerator{}
	x.InitAstGeneratorBase(x, logger_, reporter_, argList, disablePlugins)
	logger_.Info("Creating new ViperAstGenerator instance.")
	x.frontend_ = silver.NewViperAstProvider(reporter_, silver.ViperStdOutLogger.Apply("ViperAstProvider", "INFO").Get(), disablePlugins)
	return x
}

// Frontend_ is the backend that reads and parses the file
func (x *ViperAstGenerator) Frontend_() silver.SilFrontend { return x.frontend_ }

// GetResult extracts the fully translated Program from the frontend
func (x *ViperAstGenerator) GetResult() *silver.Program { return x.Frontend_().TranslationResult() }

// GenerateViperAst parses and translates a Viper file into a Viper AST (Program).
//
// Throws an exception when passed a non-existent file!
func (x *ViperAstGenerator) GenerateViperAst(vpr_file_path string, loader rt.Option[silver.FileLoader]) rt.Option[*silver.Program] {
	return x.GenerateViperAstImpl(vpr_file_path, loader)
}

// GenerateViperParseAst parses a Viper file into a parse AST (PProgram) without full translation.
//
// Throws an exception when passed a non-existent file!
func (x *ViperAstGenerator) GenerateViperParseAst(vpr_file_path string, loader rt.Option[silver.FileLoader]) rt.Option[*silver.PProgram] {
	x.GenerateViperAstImpl(vpr_file_path, loader)
	if len(x.Frontend_().Errors()) == 0 {
		return rt.Some(x.Frontend_().ParsingResult().(*silver.PProgram))
	} else {
		return rt.None[*silver.PProgram]()
	}
}
