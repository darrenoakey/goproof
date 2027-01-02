// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/graphInterpretation/FinalGraphInterpreter.scala

package silicon

import (
	"os"
	"regexp"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DATraversalModeT is the object DATraversalMode, an Enumeration whose values are Upwards and Downwards.
type DATraversalModeT struct {
	rt.Enumeration
	upwards, downwards *rt.EnumValue
}

// DATraversalMode is the singleton of the object DATraversalMode.
var DATraversalMode = newDATraversalMode()

func newDATraversalMode() *DATraversalModeT {
	x := &DATraversalModeT{}
	x.upwards = x.NewValue("Upwards")
	x.downwards = x.NewValue("Downwards")
	return x
}

// Upwards is the value `Upwards` of DATraversalMode.
func (x *DATraversalModeT) Upwards() *rt.EnumValue { return x.upwards }

// Downwards is the value `Downwards` of DATraversalMode.
func (x *DATraversalModeT) Downwards() *rt.EnumValue { return x.downwards }

// FinalGraphInterpreter holds the user-level queries on the final graph, which covers all members of a program.
//
// The Scala class `FinalGraphInterpreter(name: String, dependencyGraph: ReadOnlyDependencyGraph[Final], errors: List[Failure])`.
type FinalGraphInterpreter struct {
	name            string
	dependencyGraph ReadOnlyDependencyGraph[*Final]
	errors          []*Failure
}

// NewFinalGraphInterpreter is the constructor of FinalGraphInterpreter.
func NewFinalGraphInterpreter(name string, dependencyGraph ReadOnlyDependencyGraph[*Final], errors []*Failure) *FinalGraphInterpreter {
	return &FinalGraphInterpreter{name: name, dependencyGraph: dependencyGraph, errors: errors}
}

// GetGraph is `def getGraph: ReadOnlyDependencyGraph[Final]`.
func (g *FinalGraphInterpreter) GetGraph() ReadOnlyDependencyGraph[*Final] { return g.dependencyGraph }

// GetName is `def getName: String`.
func (g *FinalGraphInterpreter) GetName() string { return g.name }

// GetNodes is `def getNodes: Set[DependencyAnalysisNode] = dependencyGraph.getNodes`.
func (g *FinalGraphInterpreter) GetNodes() rt.Set[DependencyAnalysisNode] {
	return g.dependencyGraph.GetNodes()
}

// GetAssumptionNodes is `def getAssumptionNodes: Set[GeneralAssumptionNode] = dependencyGraph.getAssumptionNodes`.
func (g *FinalGraphInterpreter) GetAssumptionNodes() rt.Set[GeneralAssumptionNode] {
	return g.dependencyGraph.GetAssumptionNodes()
}

// GetAssertionNodes is `def getAssertionNodes: Set[GeneralAssertionNode] = dependencyGraph.getAssertionNodes`.
func (g *FinalGraphInterpreter) GetAssertionNodes() rt.Set[GeneralAssertionNode] {
	return g.dependencyGraph.GetAssertionNodes()
}

// GetErrors is `def getErrors: List[Failure] = errors`.
func (g *FinalGraphInterpreter) GetErrors() []*Failure { return g.errors }

// ToUserLevelNodes is `def toUserLevelNodes(nodes: Iterable[DependencyAnalysisNode]): Set[UserLevelDependencyAnalysisNode] = UserLevelDependencyAnalysisNode.from(nodes)`.
func (g *FinalGraphInterpreter) ToUserLevelNodes(nodes []DependencyAnalysisNode) rt.Set[*UserLevelDependencyAnalysisNode] {
	return UserLevelDependencyAnalysisNodeObj.From(nodes)
}

// GetNodesByLine is `def getNodesByLine(line: Int): Set[DependencyAnalysisNode]`.
func (g *FinalGraphInterpreter) GetNodesByLine(line int) rt.Set[DependencyAnalysisNode] {
	return g.GetNodes().Filter(g.isVisibleNode).Filter(func(node DependencyAnalysisNode) bool {
		return node.SourceInfo().GetLineNumber().Contains(line)
	})
}

// GetNodesByPosition is `def getNodesByPosition(file: String, line: Int): Set[DependencyAnalysisNode]`.
func (g *FinalGraphInterpreter) GetNodesByPosition(file string, line int) rt.Set[DependencyAnalysisNode] {
	return g.GetNodes().Filter(g.isVisibleNode).Filter(func(node DependencyAnalysisNode) bool {
		return node.SourceInfo().GetLineNumber().Contains(line) && strings.HasPrefix(node.SourceInfo().GetPositionString(), file+".")
	})
}

// GetNodesByLabel is `def getNodesByLabel(label: String): Set[DependencyAnalysisNode]`.
func (g *FinalGraphInterpreter) GetNodesByLabel(label string) rt.Set[DependencyAnalysisNode] {
	fullAnnotation := regexp.MustCompile(`@label\([\s\v]*"?` + regexp.QuoteMeta(label) + `"?[\s\v]*\)`) // Java's \s includes \v
	return g.GetNodes().Filter(func(node DependencyAnalysisNode) bool {
		return fullAnnotation.MatchString(node.String())
	})
}

// ComputeDirectDependencies is `def computeDirectDependencies(nodesToAnalyze: Set[DependencyAnalysisNode]): Set[DependencyAnalysisNode]`.
func (g *FinalGraphInterpreter) ComputeDirectDependencies(nodesToAnalyze rt.Set[DependencyAnalysisNode]) rt.Set[DependencyAnalysisNode] {
	result := g.dependencyGraph.ComputeDirectDependencies(nodesToAnalyze, true, true, true)
	return result.Filter(g.IsNonInternalAssumptionNode)
}

// computeDependencies is `private def computeDependencies(nodesToAnalyze: Set[DependencyAnalysisNode], includeInfeasibilityNodes: Boolean = true)`.
func (g *FinalGraphInterpreter) computeDependencies(nodesToAnalyze rt.Set[DependencyAnalysisNode], includeInfeasibilityNodes bool) rt.Set[DependencyAnalysisNode] {
	allDependenciesUpwards := g.dependencyGraph.ComputeDependencies(nodesToAnalyze, includeInfeasibilityNodes, true, false)
	allDependenciesDownwards := g.dependencyGraph.ComputeDependencies(nodesToAnalyze.Union(allDependenciesUpwards), includeInfeasibilityNodes,
		false, true)
	return allDependenciesUpwards.Union(allDependenciesDownwards)
}

// ComputeNonInternalDependencies is `def computeNonInternalDependencies(nodesToAnalyze: Set[DependencyAnalysisNode], includeInfeasibilityNodes: Boolean = true)`.
// Scala default arguments are passed explicitly by callers.
func (g *FinalGraphInterpreter) ComputeNonInternalDependencies(nodesToAnalyze rt.Set[DependencyAnalysisNode], includeInfeasibilityNodes bool) rt.Set[DependencyAnalysisNode] {
	return g.computeDependencies(nodesToAnalyze, includeInfeasibilityNodes).Filter(g.IsNonInternalAssumptionNode)
}

// ComputeExplicitDependencies is `def computeExplicitDependencies(nodesToAnalyze: Set[DependencyAnalysisNode], includeInfeasibilityNodes: Boolean = true)`.
// Scala default arguments are passed explicitly by callers.
func (g *FinalGraphInterpreter) ComputeExplicitDependencies(nodesToAnalyze rt.Set[DependencyAnalysisNode], includeInfeasibilityNodes bool) rt.Set[DependencyAnalysisNode] {
	allDeps := g.computeDependencies(nodesToAnalyze, includeInfeasibilityNodes)
	return allDeps.Filter(g.isExplicitAssumptionNode)
}

// ComputeDirectDependents is `def computeDirectDependents(nodesToAnalyze: Set[DependencyAnalysisNode]): Set[DependencyAnalysisNode]`.
func (g *FinalGraphInterpreter) ComputeDirectDependents(nodesToAnalyze rt.Set[DependencyAnalysisNode]) rt.Set[DependencyAnalysisNode] {
	result := g.dependencyGraph.ComputeDirectDependents(nodesToAnalyze, true, true, true)
	return result.Filter(g.IsNonInternalAssertionNode)
}

// computeDependents is `private def computeDependents(nodesToAnalyze: Set[DependencyAnalysisNode], includeInfeasibilityNodes: Boolean = true)`.
func (g *FinalGraphInterpreter) computeDependents(nodesToAnalyze rt.Set[DependencyAnalysisNode], includeInfeasibilityNodes bool) rt.Set[DependencyAnalysisNode] {
	allDependentsDownwards := g.dependencyGraph.ComputeDependents(nodesToAnalyze, includeInfeasibilityNodes, false, true)
	allDependentsUpwards := g.dependencyGraph.ComputeDependents(nodesToAnalyze.Union(allDependentsDownwards), includeInfeasibilityNodes,
		true, false)
	return allDependentsUpwards.Union(allDependentsDownwards)
}

// ComputeNonInternalDependents is `def computeNonInternalDependents(nodesToAnalyze: Set[DependencyAnalysisNode], includeInfeasibilityNodes: Boolean = true)`.
// Scala default arguments are passed explicitly by callers.
func (g *FinalGraphInterpreter) ComputeNonInternalDependents(nodesToAnalyze rt.Set[DependencyAnalysisNode], includeInfeasibilityNodes bool) rt.Set[DependencyAnalysisNode] {
	allDeps := g.computeDependents(nodesToAnalyze, includeInfeasibilityNodes)
	return allDeps.Filter(g.IsNonInternalAssertionNode)
}

// ComputeExplicitDependents is `def computeExplicitDependents(nodesToAnalyze: Set[DependencyAnalysisNode], includeInfeasibilityNodes: Boolean = true)`.
// Scala default arguments are passed explicitly by callers.
func (g *FinalGraphInterpreter) ComputeExplicitDependents(nodesToAnalyze rt.Set[DependencyAnalysisNode], includeInfeasibilityNodes bool) rt.Set[DependencyAnalysisNode] {
	allDeps := g.computeDependents(nodesToAnalyze, includeInfeasibilityNodes)
	return allDeps.Filter(g.isExplicitAssertionNode)
}

// isVisibleNode is `private def isVisibleNode(node: DependencyAnalysisNode): Boolean = !node.originType.isInstanceOf[OriginType.InternalType]`.
func (g *FinalGraphInterpreter) isVisibleNode(node DependencyAnalysisNode) bool {
	_, isInternal := node.OriginType().(silver.InternalType)
	return !isInternal
}

// GetNonInternalAssumptionNodes is `def getNonInternalAssumptionNodes: Set[DependencyAnalysisNode] = getNodes filter isNonInternalAssumptionNode`.
func (g *FinalGraphInterpreter) GetNonInternalAssumptionNodes() rt.Set[DependencyAnalysisNode] {
	return g.GetNodes().Filter(g.IsNonInternalAssumptionNode)
}

// IsNonInternalAssumptionNode is `def isNonInternalAssumptionNode(node: DependencyAnalysisNode): Boolean`.
func (g *FinalGraphInterpreter) IsNonInternalAssumptionNode(node DependencyAnalysisNode) bool {
	switch node.(type) {
	case GeneralAssumptionNode:
		return g.isVisibleNode(node)
	default:
		return false
	}
}

// isExplicitAssumptionNode is `private def isExplicitAssumptionNode(node: DependencyAnalysisNode): Boolean`.
func (g *FinalGraphInterpreter) isExplicitAssumptionNode(node DependencyAnalysisNode) bool {
	switch node.(type) {
	case GeneralAssumptionNode:
		_, ok := node.OriginType().(silver.ExplicitAssumptionType)
		return ok
	default:
		return false
	}
}

// GetNonInternalAssertionNodes is `def getNonInternalAssertionNodes: Set[GeneralAssertionNode] = getAssertionNodes filter isNonInternalAssertionNode`.
func (g *FinalGraphInterpreter) GetNonInternalAssertionNodes() rt.Set[GeneralAssertionNode] {
	return g.GetAssertionNodes().Filter(func(node GeneralAssertionNode) bool {
		return g.IsNonInternalAssertionNode(node)
	})
}

// IsNonInternalAssertionNode is `def isNonInternalAssertionNode(node: DependencyAnalysisNode): Boolean`.
func (g *FinalGraphInterpreter) IsNonInternalAssertionNode(node DependencyAnalysisNode) bool {
	switch node.(type) {
	case GeneralAssertionNode:
		return g.isVisibleNode(node)
	default:
		return false
	}
}

// GetExplicitAssertionNodes is `def getExplicitAssertionNodes: Set[GeneralAssertionNode] = getAssertionNodes filter isExplicitAssertionNode`.
func (g *FinalGraphInterpreter) GetExplicitAssertionNodes() rt.Set[GeneralAssertionNode] {
	return g.GetAssertionNodes().Filter(func(node GeneralAssertionNode) bool {
		return g.isExplicitAssertionNode(node)
	})
}

// isExplicitAssertionNode is `private def isExplicitAssertionNode(node: DependencyAnalysisNode): Boolean = node.originType.isInstanceOf[OriginType.ExplicitAssertionType]`.
func (g *FinalGraphInterpreter) isExplicitAssertionNode(node DependencyAnalysisNode) bool {
	_, ok := node.OriginType().(silver.ExplicitAssertionType)
	return ok
}

// GetAssertionNodesWithFailures is `def getAssertionNodesWithFailures: Set[GeneralAssertionNode] = getNonInternalAssertionNodes filter (_.hasFailed)`.
func (g *FinalGraphInterpreter) GetAssertionNodesWithFailures() rt.Set[GeneralAssertionNode] {
	return g.GetNonInternalAssertionNodes().Filter(func(node GeneralAssertionNode) bool {
		return node.HasFailed()
	})
}

// ExportGraph is `def exportGraph(program: ast.Program, exportPath: String): Unit`.
func (g *FinalGraphInterpreter) ExportGraph(program *silver.Program, exportPath string) {
	if exportPath != "" {
		_ = os.MkdirAll(exportPath, 0o777) // File.mkdirs() reports failure through its (ignored) result only
		g.dependencyGraph.ExportGraph(exportPath)
		g.exportProgram(program, exportPath)
	}
}

// exportProgram is `private def exportProgram(program: Program, path: String): Unit`.
func (g *FinalGraphInterpreter) exportProgram(program *silver.Program, path string) {
	// TODO ake: we should copy the original source file in order to keep the line numbering!
	writer, err := os.OpenFile(path+"/program.vpr", os.O_WRONLY|os.O_CREATE|os.O_TRUNC, 0o666)
	if err != nil {
		panic(rt.NewFileNotFoundException(path+"/program.vpr", err))
	}
	writeLine(writer, program.String())
	_ = writer.Close()
}
