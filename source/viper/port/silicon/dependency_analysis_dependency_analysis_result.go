// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/DependencyAnalysisResult.scala

package silicon

import "gobra-direct/viper/silver"

// DependencyAnalysisResult is the case class `DependencyAnalysisResult(program: Program, finalGraphQueries: FinalGraphInterpreter)`.
type DependencyAnalysisResult struct {
	program           *silver.Program
	finalGraphQueries *FinalGraphInterpreter
}

// NewDependencyAnalysisResult is the constructor of DependencyAnalysisResult.
func NewDependencyAnalysisResult(program *silver.Program, finalGraphQueries *FinalGraphInterpreter) *DependencyAnalysisResult {
	return &DependencyAnalysisResult{program: program, finalGraphQueries: finalGraphQueries}
}

// Program is the param val `program`.
func (x *DependencyAnalysisResult) Program() *silver.Program { return x.program }

// FinalGraphQueries is the param val `finalGraphQueries`.
func (x *DependencyAnalysisResult) FinalGraphQueries() *FinalGraphInterpreter {
	return x.finalGraphQueries
}

func (x *DependencyAnalysisResult) ProductPrefix() string { return "DependencyAnalysisResult" }
func (x *DependencyAnalysisResult) ProductElements() []any {
	return []any{x.program, x.finalGraphQueries}
}
