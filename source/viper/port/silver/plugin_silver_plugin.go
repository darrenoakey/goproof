// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/SilverPlugin.scala

package silver

import (
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
)

// IOAwarePlugin is the trait to implement in order to give a plugin access to SilFrontend's IO:
// 1. Reporter, 2. Logger, 3. Command line arguments, and 4. Parser.
// Has to be set as an explicit parameter for the plugin constructor.
type IOAwarePlugin interface {
	Is_IOAwarePlugin()
	Reporter() Reporter
	Logger() *logging.Logger
	CmdArgs() SilFrontendConfig
	Fp() *FastParser
}

// SilverPlugin is the trait to be extended by plugins. A plugin can change the current structure of the program under verification
// at several hooks. The plugin gets the current state and has to return a new (maybe modified) state.
type SilverPlugin interface {
	Is_SilverPlugin()
	// Errors_ is the protected var _errors: Seq[AbstractError] = Seq().
	Errors_() []AbstractError
	SetErrors_(es []AbstractError)
	// Errors is the def errors: Seq[AbstractError] = _errors.
	Errors() []AbstractError
	// BeforeParse is called before any processing happened.
	//
	// input: Source code as read from file
	// isImported: Whether the current input is an imported file or the main file
	// returns: Modified source code
	BeforeParse(input string, isImported bool) string
	// BeforeResolve is called after parse AST has been constructed but before identifiers are resolved and the program is type checked.
	//
	// input: Parse AST
	// returns: Modified Parse AST
	BeforeResolve(input *PProgram) *PProgram
	// BeforeTranslate is called after identifiers have been resolved but before the parse AST is translated into the normal AST.
	//
	// input: Parse AST
	// returns: Modified Parse AST
	BeforeTranslate(input *PProgram) *PProgram
	// BeforeMethodFilter is called after parse AST has been translated into the normal AST but before methods to verify are filtered.
	// In SilFrontend this step is confusingly called doTranslate.
	//
	// input: AST
	// returns: Modified AST
	BeforeMethodFilter(input *Program) *Program
	// BeforeVerify is called after methods are filtered but before the verification by the backend happens.
	//
	// input: AST
	// returns: Modified AST
	BeforeVerify(input *Program) *Program
	// MapEntityVerificationResult is called after the verification of an entity, which is used to stream verification results to the IDE
	// (which happens as soon as a member has been verified). Error transformation should happen here.
	// This will only be called if verification of `entity` took place.
	//
	// entity: Entity to which `input` belongs
	// input: Result of verification
	// returns: Modified result
	MapEntityVerificationResult(entity Entity, input VerificationResult) VerificationResult
	// MapVerificationResult is called after the verification. Error transformation should happen here.
	// This will only be called if verification took place.
	//
	// program: Viper AST
	// input: Result of verification
	// returns: Modified result
	MapVerificationResult(program *Program, input VerificationResult) VerificationResult
	// BeforeFinish is called after the verification just before the result is printed. Will not be called in tests.
	// This will also be called even if verification did not take place (i.e. an error during parsing/translation occurred).
	//
	// input: Result of verification
	// returns: Modified result
	BeforeFinish(input VerificationResult) VerificationResult
	// ReportError can be called by the plugin to report an error while transforming the input.
	//
	// The reported error should correspond to the stage in which it is generated (e.g. no ParseError in beforeVerify)
	//
	// error: The error to report
	ReportError(error_ AbstractError)
}

// SilverPluginBase holds the state and default hooks of the trait SilverPlugin.
type SilverPluginBase struct {
	rt.SelfHolder
	_errors []AbstractError
 sourceTrait *sourcePluginTraitOwner
}

func (b *SilverPluginBase) Is_SilverPlugin() {}

// Errors_ is the protected var _errors.
func (b *SilverPluginBase) Errors_() []AbstractError { if b.sourceTrait!=nil{if _,known:=sourcePluginTraitFields(b);!known{panic("unqualified source SilverPlugin errors")}};return b._errors }

// SetErrors_ sets the protected var _errors.
func (b *SilverPluginBase) SetErrors_(es []AbstractError) { if b.sourceTrait!=nil{panic("unqualified source SilverPlugin error mutation")};b._errors = es }

// Errors is def errors = _errors.
func (b *SilverPluginBase) Errors() []AbstractError { if b.sourceTrait!=nil{if _,known:=sourcePluginTraitFields(b);!known{panic("unqualified source SilverPlugin errors")}};return b._errors }

// BeforeParse is the default hook: returns input unchanged.
func (*SilverPluginBase) BeforeParse(input string, isImported bool) string { return input }

// BeforeResolve is the default hook: returns input unchanged.
func (*SilverPluginBase) BeforeResolve(input *PProgram) *PProgram { return input }

// BeforeTranslate is the default hook: returns input unchanged.
func (*SilverPluginBase) BeforeTranslate(input *PProgram) *PProgram { return input }

// BeforeMethodFilter is the default hook: returns input unchanged.
func (*SilverPluginBase) BeforeMethodFilter(input *Program) *Program { return input }

// BeforeVerify is the default hook: returns input unchanged.
func (*SilverPluginBase) BeforeVerify(input *Program) *Program { return input }

// MapEntityVerificationResult is the default hook: returns input unchanged.
func (*SilverPluginBase) MapEntityVerificationResult(entity Entity, input VerificationResult) VerificationResult {
	return input
}

// MapVerificationResult is the default hook: returns input unchanged.
func (*SilverPluginBase) MapVerificationResult(program *Program, input VerificationResult) VerificationResult {
	return input
}

// BeforeFinish is the default hook: returns input unchanged.
func (*SilverPluginBase) BeforeFinish(input VerificationResult) VerificationResult { return input }

// ReportError can be called by the plugin to report an error while transforming the input.
func (b *SilverPluginBase) ReportError(error_ AbstractError) {
 if b.sourceTrait!=nil{panic("unqualified source SilverPlugin ReportError callback")}
	found := false
	for _, e := range b._errors {
		if rt.Equal(e, error_) && rt.Equal(e.Pos(), error_.Pos()) {
			found = true
			break
		}
	}
	if !found {
		b._errors = rt.Append(b._errors, error_)
	}
}
