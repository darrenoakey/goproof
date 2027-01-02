// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/PluginTemplate.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// The aim of this file is just to give a skeleton implementation to copy for a particular plugin implementation.
//
// This class copies all interface methods from the SilverPlugin trait. For a concrete plugin, it is typically
// unnecessary to define *all* of these methods; those for which no special implementation is needed can be simply
// deleted; the default implementations in SilverPlugin should suffice.

// PluginTemplate is a skeleton plugin; every hook throws NotImplementedError (Scala `???`).
type PluginTemplate struct {
	SilverPluginBase
}

func NewPluginTemplate() *PluginTemplate {
	x := &PluginTemplate{}
	x.InitSelf(x)
	return x
}

// BeforeParse is called before any processing happened.
func (*PluginTemplate) BeforeParse(input string, isImported bool) string {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// BeforeResolve is called after parse AST has been constructed but before identifiers are resolved and the program is type checked.
func (*PluginTemplate) BeforeResolve(input *PProgram) *PProgram {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// BeforeTranslate is called after identifiers have been resolved but before the parse AST is translated into the normal AST.
func (*PluginTemplate) BeforeTranslate(input *PProgram) *PProgram {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// BeforeMethodFilter is called after parse AST has been translated into the normal AST but before methods to verify are filtered.
// In SilFrontend this step is confusingly called doTranslate.
func (*PluginTemplate) BeforeMethodFilter(input *Program) *Program {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// BeforeVerify is called after methods are filtered but before the verification by the backend happens.
func (*PluginTemplate) BeforeVerify(input *Program) *Program {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// MapEntityVerificationResult is called after the verification of an entity, which is used to stream verification results to the IDE
// (which happens as soon as a member has been verified). Error transformation should happen here.
// This will only be called if verification of `entity` took place.
func (*PluginTemplate) MapEntityVerificationResult(entity Entity, input VerificationResult) VerificationResult {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// MapVerificationResult is called after the verification. Error transformation should happen here.
// This will only be called if verification took place.
func (*PluginTemplate) MapVerificationResult(program *Program, input VerificationResult) VerificationResult {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// BeforeFinish is called after the verification just before the result is printed. Will not be called in tests.
// This will also be called even if verification did not take place (i.e. an error during parsing/translation occurred).
func (*PluginTemplate) BeforeFinish(input VerificationResult) VerificationResult {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// ReportError can be called by the plugin to report an error while transforming the input.
//
// The reported error should correspond to the stage in which it is generated (e.g. no ParseError in beforeVerify)
func (*PluginTemplate) ReportError(error_ AbstractError) {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
