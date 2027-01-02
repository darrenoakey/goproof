// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/frontend/ReformatterAstProvider.scala

package silver

import "gobra-direct/viper/rt"

// ReformatterAstProvider is class ReformatterAstProvider(override val reporter: Reporter) extends ViperAstProvider(reporter).
type ReformatterAstProvider struct {
	ViperAstProvider
}

func NewReformatterAstProvider(reporter Reporter) *ReformatterAstProvider {
	x := &ReformatterAstProvider{}
	x.initViperAstProvider(x, reporter, nil, false)
	// override val phases: Seq[Phase] = Seq(Parsing)
	x.phasesOverride = []*Phase{x.parsingPhase}
	return x
}

// Phases is the override val phases: Seq[Phase] = Seq(Parsing).
func (x *ReformatterAstProvider) Phases() []*Phase {
	if x.phasesOverride != nil {
		return x.phasesOverride
	}
	return x.DefaultPhasesBase.Phases()
}

// DoParsing is the override def doParsing(input: String): Result[PProgram] = parsingInner(input, false).
func (x *ReformatterAstProvider) DoParsing(input string) DefaultFrontend_Result {
	return x.ParsingInner(input, false)
}

// Result is the override def result: VerificationResult.
func (x *ReformatterAstProvider) Result() VerificationResult {
	if len(x.Errors_()) == 0 {
		if !(x.State().Id() >= DefaultStates.Parsing().Id()) {
			panic(rt.NewIllegalArgumentException("requirement failed"))
		}
		return Success
	}
	return NewFailure(x.Errors_())
}

func (x *ReformatterAstProvider) Reporter() Reporter { return x.ViperAstProvider.Reporter() }
