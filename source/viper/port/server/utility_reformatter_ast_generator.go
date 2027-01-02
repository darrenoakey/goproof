// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/utility/ReformatterAstGenerator.scala

package server

import (
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type ReformatterAstGenerator struct {
	AstGeneratorBaseBase[*silver.PProgram]
	frontend_ silver.SilFrontend
}

func NewReformatterAstGenerator(logger_ *logging.Logger, reporter_ silver.Reporter, argList []string, disablePlugins bool) *ReformatterAstGenerator {
	x := &ReformatterAstGenerator{}
	x.InitAstGeneratorBase(x, logger_, reporter_, argList, disablePlugins)
	logger_.Info("Creating new ReformatterAstGenerator instance.")
	x.frontend_ = silver.NewReformatterAstProvider(reporter_)
	return x
}

func (x *ReformatterAstGenerator) Frontend_() silver.SilFrontend { return x.frontend_ }

// GetResult extracts the parse AST (PProgram) from the frontend
func (x *ReformatterAstGenerator) GetResult() *silver.PProgram {
	return x.Frontend_().ParsingResult().(*silver.PProgram)
}

// GenerateViperParseAst parses a Viper file into a parse AST (PProgram) without macro expansion.
//
// Throws an exception when passed a non-existent file!
func (x *ReformatterAstGenerator) GenerateViperParseAst(vpr_file_path string, loader rt.Option[silver.FileLoader]) rt.Option[*silver.PProgram] {
	return x.GenerateViperAstImpl(vpr_file_path, loader)
}
