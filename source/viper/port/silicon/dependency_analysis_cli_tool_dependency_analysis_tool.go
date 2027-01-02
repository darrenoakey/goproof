// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/cliTool/DependencyAnalysisTool.scala

package silicon

import (
	"regexp"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DependencyAnalysisToolT holds the members of the Scala object DependencyAnalysisTool.
type DependencyAnalysisToolT struct{ _ byte }

// DependencyAnalysisTool is the singleton of the object DependencyAnalysisTool.
var DependencyAnalysisTool = &DependencyAnalysisToolT{}

// dependencyAnalysisToolVprPattern is the regular expression ".vpr" of replaceAll, whose dot matches any character.
var dependencyAnalysisToolVprPattern = regexp.MustCompile(".vpr")

// RunDependencyAnalysisWorkflow is
// `def runDependencyAnalysisWorkflow(commands: String, options: DependencyAnalysisOptions, verificationResults: List[VerificationResult], axiomNodes: Iterable[AxiomAssumptionNode], program: ast.Program, inputFile: Option[String]): DependencyAnalysisResult`.
func (*DependencyAnalysisToolT) RunDependencyAnalysisWorkflow(commands string, options *DependencyAnalysisOptions,
	verificationResults []VerificationResult, axiomNodes []*AxiomAssumptionNode, program *silver.Program,
	inputFile rt.Option[string]) *DependencyAnalysisResult {

	memberResults := rt.SetOf(rt.FlatMap(verificationResults, func(r VerificationResult) []*IntraproceduralGraphResult {
		if g, ok := r.IntraproceduralGraphResult().Unpack(); ok {
			return []*IntraproceduralGraphResult{g}
		}
		return nil
	})...)
	var verificationErrors []*Failure
	for _, r := range verificationResults {
		if f, ok := r.(*Failure); ok {
			verificationErrors = append(verificationErrors, f)
		}
	}
	// TODO ake: make sure we can access the name of frontend programs (instead of naming it "joined")
	// Scala: inputFile.map(_.replaceAll("\\\\", "_").replaceAll("/", "_").replaceAll(".vpr", "")).getOrElse("joined")
	programName := inputFile.Map(func(s string) string {
		s = strings.ReplaceAll(s, "\\", "_")
		s = strings.ReplaceAll(s, "/", "_")
		return dependencyAnalysisToolVprPattern.ReplaceAllString(s, "")
	}).GetOrElse(func() string { return "joined" })

	fullGraphQueries := NewDependencyGraphJoiner(programName, memberResults, axiomNodes, options).JoinGraphs()

	userTool := DependencyAnalysisCliToolObj.Apply(fullGraphQueries, program, verificationErrors, options, StdDependencyAnalysisCliConsole)
	userTool.RunCommands(commands)

	return NewDependencyAnalysisResult(program, fullGraphQueries)
}
