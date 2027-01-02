// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/cliTool/CoreDependencyAnalysisCliCommands.scala

package silicon

import (
	"fmt"
	"os"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// CoreDependencyAnalysisCliCommands is the class
//
//	CoreDependencyAnalysisCliCommands(queries: FinalGraphInterpreter, program: ast.Program, verificationErrors: List[Failure])
//
// The commands for querying, exporting, and pruning the final dependency graph.
type CoreDependencyAnalysisCliCommands struct {
	queries            *FinalGraphInterpreter
	program            *silver.Program
	verificationErrors []*Failure

	// progressSupporter is the private lazy val `progressSupporter = new DependencyAnalysisProgressSupporter(queries)`.
	progressSupporter rt.Lazy[*DependencyAnalysisProgressSupporter]
	// pruningSupporter is the private lazy val `pruningSupporter = new DependencyAnalysisPruningSupporter(queries)`.
	pruningSupporter rt.Lazy[*DependencyAnalysisPruningSupporter]

	commands []DependencyAnalysisCliCommand
}

// NewCoreDependencyAnalysisCliCommands is the constructor of CoreDependencyAnalysisCliCommands.
func NewCoreDependencyAnalysisCliCommands(queries *FinalGraphInterpreter, program *silver.Program,
	verificationErrors []*Failure) *CoreDependencyAnalysisCliCommands {
	c := &CoreDependencyAnalysisCliCommands{queries: queries, program: program, verificationErrors: verificationErrors}
	c.commands = c.newCommands()
	return c
}

// progressSupporter returns the private lazy val progressSupporter.
func (c *CoreDependencyAnalysisCliCommands) getProgressSupporter() *DependencyAnalysisProgressSupporter {
	return c.progressSupporter.Get(func() *DependencyAnalysisProgressSupporter {
		return NewDependencyAnalysisProgressSupporter(c.queries)
	})
}

// pruningSupporter returns the private lazy val pruningSupporter.
func (c *CoreDependencyAnalysisCliCommands) getPruningSupporter() *DependencyAnalysisPruningSupporter {
	return c.pruningSupporter.Get(func() *DependencyAnalysisPruningSupporter {
		return NewDependencyAnalysisPruningSupporter(c.queries)
	})
}

// Commands is the `val commands: List[DependencyAnalysisCliCommand] = List(...)`.
func (c *CoreDependencyAnalysisCliCommands) Commands() []DependencyAnalysisCliCommand { return c.commands }

// newCommands is the right-hand side of the val commands.
func (c *CoreDependencyAnalysisCliCommands) newCommands() []DependencyAnalysisCliCommand {
	return []DependencyAnalysisCliCommand{
		DependencyAnalysisCliCommandObj.Apply("dep",
			"'dep [line numbers]' to print the direct, explicit, and all dependencies of the given line numbers",
			nil, true, func(input *DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
				return c.handleDependencyQuery(rt.SetOf(input.Args()...))
			}),
		// Scala: DependencyAnalysisCliCommand("allDeps", "'allDeps [line numbers]' (short: 'ad') to print all dependencies of the given line numbers",
		//   alternativeNames = List("ad"))(...)
		DependencyAnalysisCliCommandObj.Apply("allDeps",
			"'allDeps [line numbers]' (short: 'ad') to print all dependencies of the given line numbers",
			[]string{"ad"}, true, func(input *DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
				return c.handleAllDependenciesQuery(rt.SetOf(input.Args()...))
			}),
		DependencyAnalysisCliCommandObj.Apply("downDep",
			"'downDep [line numbers]' to print the dependents of the given line numbers",
			nil, true, func(input *DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
				return c.handleDependentsQuery(rt.SetOf(input.Args()...))
			}),
		// Scala: DependencyAnalysisCliCommand("progress", "'progress' to compute the verification progress of the program", alternativeNames = List("prog"))(...)
		DependencyAnalysisCliCommandObj.Apply("progress",
			"'progress' to compute the verification progress of the program",
			[]string{"prog"}, true, func(input *DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
				return c.handleVerificationProgressQuery(input.Args(), input.ExportTarget())
			}),
		// Scala: DependencyAnalysisCliCommand("guide", "'guide' to compute verification guidance", alternativeNames = List("guidance"))(...)
		DependencyAnalysisCliCommandObj.Apply("guide",
			"'guide' to compute verification guidance",
			[]string{"guidance"}, true, func(input *DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
				return c.handleVerificationGuidanceQuery(input.Args())
			}),
		DependencyAnalysisCliCommandObj.Apply("prune",
			"'prune [line numbers] > [file]' to prune the program with respect to the given line numbers and export the new program to file",
			nil, true, func(input *DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
				return c.handlePruningRequest(input.Args(), input.ExportTarget().Get())
			}),
		DependencyAnalysisCliCommandObj.Apply("export",
			"'export > [folder]' to export the dependency graph to the given folder",
			nil, true, func(input *DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
				c.queries.ExportGraph(c.program, input.ExportTarget().Get())
				return DependencyAnalysisCliResultObj.Empty()
			}),
		DependencyAnalysisCliCommandObj.Apply("failures",
			"'failures' to print the verification failures",
			nil, true, func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
				return c.handleFailuresRequest()
			}),
		DependencyAnalysisCliCommandObj.Apply("computeGraphOnly", "", nil, false,
			func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
				return NewDependencyAnalysisCliResult([]string{"Command computeGraphOnly executed."})
			}),
	}
}

// getQueriedNodesFromInput is `private def getQueriedNodesFromInput(inputs: Set[String]): Set[DependencyAnalysisNode]`.
func (c *CoreDependencyAnalysisCliCommands) getQueriedNodesFromInput(inputs rt.Set[string]) rt.Set[DependencyAnalysisNode] {
	return DependencyAnalysisCliSupport.GetQueriedNodesFromInput(c.queries, inputs)
}

// handleFailuresRequest is `private def handleFailuresRequest(): DependencyAnalysisCliResult`.
func (c *CoreDependencyAnalysisCliCommands) handleFailuresRequest() *DependencyAnalysisCliResult {
	errorStrs := rt.Map1(c.verificationErrors, func(e *Failure) string { return rt.Str(e) })
	// Mapping a Set yields a Set, hence equal source infos are listed only once.
	failureSourceInfos := rt.SetOf(rt.Map1(c.queries.GetAssertionNodesWithFailures().ToSeq(), func(n GeneralAssertionNode) silver.DependencyAnalysisSourceInfo {
		return n.SourceInfo()
	})...)
	failureNodeStrs := rt.Map1(failureSourceInfos.ToSeq(), func(i silver.DependencyAnalysisSourceInfo) string { return rt.Str(i) })
	return NewDependencyAnalysisCliResult([]string{
		"Reported verification failures:",
		"\t" + strings.Join(errorStrs, "\n\t"),
		"Dependency nodes of failures:",
		"\t" + strings.Join(failureNodeStrs, "\n\t"),
	})
}

// handleVerificationProgressQuery is `private def handleVerificationProgressQuery(inputs: Seq[String], exportFileNameOpt: Option[String]): DependencyAnalysisCliResult`.
func (c *CoreDependencyAnalysisCliCommands) handleVerificationProgressQuery(inputs []string, exportFileNameOpt rt.Option[string]) *DependencyAnalysisCliResult {
	enableDebugging := len(inputs) > 0 && inputs[0] == "debug"

	details := &rt.Buffer[string]{}
	progressRes := DependencyAnalysisCliSupport_MeasureTime(func() *VerificationProgress {
		return c.getProgressSupporter().ComputeVerificationProgress(enableDebugging, func(msg string) { details.Append(msg) })
	})
	progress, optTime := progressRes.F1, progressRes.F2

	if exportFileNameOpt.IsDefined() {
		fileName := exportFileNameOpt.Get()
		f, err := os.Create(fileName)
		if err != nil {
			panic(rt.NewFileNotFoundException(fileName, err))
		}
		writeLine(f, "Spec Quality, Binary Proof Quality, Binary Progress, Avg Proof Quality, Avg Progress, Runtime [ms]")
		writeLine(f, fmt.Sprintf("%s,%s,%s,%s,%s,%s",
			pruningSupporterDoubleString(progress.SpecQuality()),
			pruningSupporterDoubleString(progress.BinaryProofQuality()),
			pruningSupporterDoubleString(progress.BinaryProgress()),
			pruningSupporterDoubleString(progress.AvgProofQuality()),
			pruningSupporterDoubleString(progress.AvgProgress()),
			pruningSupporterDoubleString(optTime)))
		_ = f.Close()
	}

	summary := fmt.Sprintf("Binary progress: %s; Avg progress: %s\nFinished in %sms",
		pruningSupporterDoubleString(progress.BinaryProgress()), pruningSupporterDoubleString(progress.AvgProgress()), pruningSupporterDoubleString(optTime))
	return NewDependencyAnalysisCliResult(rt.Append(details.ToSeq(), summary))
}

// failedAssertionsWarning is `private def failedAssertionsWarning(queriedAssertions: Set[DependencyAnalysisNode]): Seq[String]`.
func (c *CoreDependencyAnalysisCliCommands) failedAssertionsWarning(queriedAssertions rt.Set[DependencyAnalysisNode]) []string {
	failed := false
	for _, n := range queriedAssertions.ToSeq() {
		if a, ok := n.(GeneralAssertionNode); ok && a.HasFailed() {
			failed = true
			break
		}
	}
	if failed {
		return []string{"\nQueried assertions (partially) FAILED!\n"}
	}
	return nil
}

// handleDependencyQuery is `private def handleDependencyQuery(inputs: Set[String]): DependencyAnalysisCliResult`.
func (c *CoreDependencyAnalysisCliCommands) handleDependencyQuery(inputs rt.Set[string]) *DependencyAnalysisCliResult {
	queriedNodes := c.getQueriedNodesFromInput(inputs)
	queriedAssertions := queriedNodes.Filter(c.queries.IsNonInternalAssertionNode)

	directRes := DependencyAnalysisCliSupport_MeasureTime(func() rt.Set[DependencyAnalysisNode] {
		return c.queries.ComputeDirectDependencies(queriedAssertions)
	})
	allRes := DependencyAnalysisCliSupport_MeasureTime(func() rt.Set[DependencyAnalysisNode] {
		return c.queries.ComputeNonInternalDependencies(queriedAssertions, true)
	})
	withoutInfeasRes := DependencyAnalysisCliSupport_MeasureTime(func() rt.Set[DependencyAnalysisNode] {
		return c.queries.ComputeNonInternalDependencies(queriedAssertions, false)
	})
	explicitRes := DependencyAnalysisCliSupport_MeasureTime(func() rt.Set[DependencyAnalysisNode] {
		return c.queries.ComputeExplicitDependencies(queriedAssertions, true)
	})
	directDependencies, timeDirect := directRes.F1, directRes.F2
	allDependencies, timeAll := allRes.F1, allRes.F2
	allDependenciesWithoutInfeasibility, timeWithoutInfeasibility := withoutInfeasRes.F1, withoutInfeasRes.F2
	explicitDependencies, timeExplicit := explicitRes.F1, explicitRes.F2

	lines := []string{
		"Queried:\n\t" + DependencyAnalysisCliSupport.GetSourceInfoString(queriedNodes),
		fmt.Sprintf("\nDirect Dependencies (%sms):\n\t%s", pruningSupporterDoubleString(timeDirect),
			DependencyAnalysisCliSupport.GetSourceInfoString(directDependencies.Diff(queriedNodes))),
		fmt.Sprintf("\nAll Dependencies (%sms):\n\t%s", pruningSupporterDoubleString(timeAll),
			DependencyAnalysisCliSupport.GetSourceInfoString(allDependencies.Diff(queriedNodes))),
		fmt.Sprintf("\nDependencies without infeasibility (%sms):\n\t%s", pruningSupporterDoubleString(timeWithoutInfeasibility),
			DependencyAnalysisCliSupport.GetSourceInfoString(allDependenciesWithoutInfeasibility.Diff(queriedNodes))),
		fmt.Sprintf("\nExplicit Dependencies (%sms):\n\t%s", pruningSupporterDoubleString(timeExplicit),
			DependencyAnalysisCliSupport.GetSourceInfoString(explicitDependencies.Diff(queriedNodes))),
	}
	lines = rt.Append(lines, c.failedAssertionsWarning(queriedAssertions)...)
	return NewDependencyAnalysisCliResult(lines)
}

// handleAllDependenciesQuery is `private def handleAllDependenciesQuery(inputs: Set[String]): DependencyAnalysisCliResult`.
func (c *CoreDependencyAnalysisCliCommands) handleAllDependenciesQuery(inputs rt.Set[string]) *DependencyAnalysisCliResult {
	queriedNodes := c.getQueriedNodesFromInput(inputs)
	queriedAssertions := queriedNodes.Filter(c.queries.IsNonInternalAssertionNode)

	allRes := DependencyAnalysisCliSupport_MeasureTime(func() rt.Set[DependencyAnalysisNode] {
		return c.queries.ComputeNonInternalDependencies(queriedAssertions, true)
	})
	allDependencies, timeAll := allRes.F1, allRes.F2

	lines := []string{
		"Queried:\n\t" + DependencyAnalysisCliSupport.GetSourceInfoString(queriedNodes),
		fmt.Sprintf("\nAll Dependencies (%sms):\n\t%s", pruningSupporterDoubleString(timeAll),
			DependencyAnalysisCliSupport.GetSourceInfoString(allDependencies.Diff(queriedNodes))),
	}
	lines = rt.Append(lines, c.failedAssertionsWarning(queriedAssertions)...)
	return NewDependencyAnalysisCliResult(lines)
}

// handleDependentsQuery is `private def handleDependentsQuery(inputs: Set[String]): DependencyAnalysisCliResult`.
func (c *CoreDependencyAnalysisCliCommands) handleDependentsQuery(inputs rt.Set[string]) *DependencyAnalysisCliResult {
	queriedNodes := c.getQueriedNodesFromInput(inputs).Filter(c.queries.IsNonInternalAssumptionNode)

	directRes := DependencyAnalysisCliSupport_MeasureTime(func() rt.Set[DependencyAnalysisNode] {
		return c.queries.ComputeDirectDependents(queriedNodes)
	})
	allRes := DependencyAnalysisCliSupport_MeasureTime(func() rt.Set[DependencyAnalysisNode] {
		return c.queries.ComputeNonInternalDependents(queriedNodes, true)
	})
	withoutInfeasRes := DependencyAnalysisCliSupport_MeasureTime(func() rt.Set[DependencyAnalysisNode] {
		return c.queries.ComputeNonInternalDependents(queriedNodes, false)
	})
	explicitRes := DependencyAnalysisCliSupport_MeasureTime(func() rt.Set[DependencyAnalysisNode] {
		return c.queries.ComputeExplicitDependents(queriedNodes, true)
	})
	directDependents, timeDirect := directRes.F1, directRes.F2
	allDependents, timeAll := allRes.F1, allRes.F2
	dependentsWithoutInfeasibility, timeWithoutInfeasibility := withoutInfeasRes.F1, withoutInfeasRes.F2
	explicitDependents, timeExplicit := explicitRes.F1, explicitRes.F2

	return NewDependencyAnalysisCliResult([]string{
		"Queried:\n\t" + DependencyAnalysisCliSupport.GetSourceInfoString(queriedNodes),
		fmt.Sprintf("\nDirect Dependents (%sms):\n\t%s", pruningSupporterDoubleString(timeDirect),
			DependencyAnalysisCliSupport.GetSourceInfoString(directDependents)),
		fmt.Sprintf("\nAll Dependents (%sms):\n\t%s", pruningSupporterDoubleString(timeAll),
			DependencyAnalysisCliSupport.GetSourceInfoString(allDependents)),
		fmt.Sprintf("\nDependents without infeasibility (%sms):\n\t%s", pruningSupporterDoubleString(timeWithoutInfeasibility),
			DependencyAnalysisCliSupport.GetSourceInfoString(dependentsWithoutInfeasibility)),
		fmt.Sprintf("\nExplicit Dependents (%sms):\n\t%s", pruningSupporterDoubleString(timeExplicit),
			DependencyAnalysisCliSupport.GetSourceInfoString(explicitDependents)),
	})
}

// handlePruningRequest is `private def handlePruningRequest(inputs: Seq[String], exportFileName: String): DependencyAnalysisCliResult`.
func (c *CoreDependencyAnalysisCliCommands) handlePruningRequest(inputs []string, exportFileName string) *DependencyAnalysisCliResult {
	queriedNodes := c.getQueriedNodesFromInput(rt.SetOf(inputs...))
	messages := &rt.Buffer[string]{}
	c.getPruningSupporter().PruneProgramAndExport(queriedNodes, c.program, exportFileName, func(msg string) { messages.Append(msg) })
	return NewDependencyAnalysisCliResult(messages.ToSeq())
}

// handleVerificationGuidanceQuery is `private def handleVerificationGuidanceQuery(inputs: Seq[String]): DependencyAnalysisCliResult`.
func (c *CoreDependencyAnalysisCliCommands) handleVerificationGuidanceQuery(inputs []string) *DependencyAnalysisCliResult {
	enableDebugging := len(inputs) > 0 && inputs[0] == "debug"

	assumptionRanking0 := c.getProgressSupporter().ComputeAssumptionRanking()
	var assumptionRanking []rt.Tuple2[string, float64]
	for _, e := range assumptionRanking0 {
		if e.F2 > 0.0 {
			assumptionRanking = append(assumptionRanking, e)
		}
	}
	uncoveredStatements := c.getProgressSupporter().ComputeUncoveredStatementsPerMember()
	// val memberCoverageRanking = uncoveredStatements.view.mapValues(_.size).toList.filter(_._2 > 0).sortBy(_._2).reverse
	var memberCoverageRanking []rt.Tuple2[string, int]
	for _, e := range rt.SortBy(rt.Filter(rt.Map1(uncoveredStatements.Entries(), func(e rt.Tuple2[string, []silver.DependencyAnalysisSourceInfo]) rt.Tuple2[string, int] {
		return rt.T2(e.F1, len(e.F2))
	}), func(e rt.Tuple2[string, int]) bool { return e.F2 > 0 }), func(e rt.Tuple2[string, int]) int { return e.F2 }) {
		memberCoverageRanking = append(memberCoverageRanking, e)
	}
	memberCoverageRanking = rt.Reverse(memberCoverageRanking)

	lines := []string{
		"Assumptions/unverified assertions and the number of dependents:\n\t" + coreCommandsMkRanking(assumptionRanking, pruningSupporterDoubleString) + "\n",
		"Uncovered source code per method: ",
		"\nMethods and the number of uncovered statements:\n\t" + coreCommandsMkRanking(memberCoverageRanking, func(n int) string { return rt.Str(n) }) + "\n",
	}
	if enableDebugging {
		var uncoveredByMember []rt.Tuple2[string, rt.Tuple2[[]silver.DependencyAnalysisSourceInfo, int]]
		for _, e := range rt.SortBy(rt.Filter(rt.Map1(uncoveredStatements.Entries(), func(e rt.Tuple2[string, []silver.DependencyAnalysisSourceInfo]) rt.Tuple2[string, rt.Tuple2[[]silver.DependencyAnalysisSourceInfo, int]] {
			return rt.T2(e.F1, rt.T2(e.F2, len(e.F2)))
		}), func(e rt.Tuple2[string, rt.Tuple2[[]silver.DependencyAnalysisSourceInfo, int]]) bool {
			return e.F2.F2 > 0
		}), func(e rt.Tuple2[string, rt.Tuple2[[]silver.DependencyAnalysisSourceInfo, int]]) int {
			return e.F2.F2
		}) {
			uncoveredByMember = append(uncoveredByMember, e)
		}
		uncoveredByMember = rt.Reverse(uncoveredByMember)
		lines = append(lines, fmt.Sprintf("\nUncovered statements by member:\n\t%s", rt.Str(uncoveredByMember)))
	}
	return NewDependencyAnalysisCliResult(lines)
}

// coreCommandsMkRanking is `ranking.mkString("\n\t")` for a list of pairs; str is the toString of the second components.
func coreCommandsMkRanking[T any](xs []rt.Tuple2[string, T], str func(T) string) string {
	return strings.Join(rt.Map1(xs, func(e rt.Tuple2[string, T]) string { return "(" + e.F1 + "," + str(e.F2) + ")" }), "\n\t")
}
