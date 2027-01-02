// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/graphInterpretation/DependencyAnalysisProgressSupporter.scala

package silicon

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DAMemo is the case class `DAMemo[A, B](f: A => B) extends (A => B)`.
//
// It memoizes the function f in a mutable map (cache getOrElseUpdate (x, f(x))).
type DAMemo[A, B any] struct {
	f     func(A) B
	cache *rt.MutMap[A, B]
}

// NewDAMemo is the constructor of DAMemo.
func NewDAMemo[A, B any](f func(A) B) *DAMemo[A, B] {
	return &DAMemo[A, B]{f: f, cache: rt.NewMutMap[A, B]()}
}

// F is the param val `f`.
func (x *DAMemo[A, B]) F() func(A) B { return x.f }

// Apply is `def apply(x: A): B = cache getOrElseUpdate (x, f(x))`.
func (x *DAMemo[A, B]) Apply(a A) B {
	return x.cache.GetOrElseUpdate(a, func() B { return x.f(a) })
}

// Put is `def put(a: A, b: B): Option[B] = { cache.put(a, b) }`.
func (x *DAMemo[A, B]) Put(a A, b B) rt.Option[B] {
	return x.cache.Put(a, b)
}

// Contains is `def contains(a: A): Boolean = { cache.contains(a) }`.
func (x *DAMemo[A, B]) Contains(a A) bool { return x.cache.Contains(a) }

func (*DAMemo[A, B]) ProductPrefix() string    { return "DAMemo" }
func (x *DAMemo[A, B]) ProductElements() []any { return []any{x.f} }

// String is Function1.toString, which the case class inherits because A => B already defines it.
func (*DAMemo[A, B]) String() string { return "<function1>" }

// VerificationProgress is the case class `VerificationProgress(specQuality: Double, binaryProofQuality: Double, avgProofQuality: Double)`.
type VerificationProgress struct {
	specQuality        float64
	binaryProofQuality float64
	avgProofQuality    float64

	binaryProgress rt.Lazy[float64]
	avgProgress    rt.Lazy[float64]
}

// NewVerificationProgress is the constructor of VerificationProgress.
func NewVerificationProgress(specQuality float64, binaryProofQuality float64, avgProofQuality float64) *VerificationProgress {
	return &VerificationProgress{
		specQuality:        specQuality,
		binaryProofQuality: binaryProofQuality,
		avgProofQuality:    avgProofQuality,
	}
}

// SpecQuality is the param val `specQuality`.
func (x *VerificationProgress) SpecQuality() float64 { return x.specQuality }

// BinaryProofQuality is the param val `binaryProofQuality`.
func (x *VerificationProgress) BinaryProofQuality() float64 { return x.binaryProofQuality }

// AvgProofQuality is the param val `avgProofQuality`.
func (x *VerificationProgress) AvgProofQuality() float64 { return x.avgProofQuality }

// BinaryProgress is `lazy val binaryProgress: Double = specQuality * binaryProofQuality`.
func (x *VerificationProgress) BinaryProgress() float64 {
	return x.binaryProgress.Get(func() float64 { return x.specQuality * x.binaryProofQuality })
}

// AvgProgress is `lazy val avgProgress: Double = specQuality * avgProofQuality`.
func (x *VerificationProgress) AvgProgress() float64 {
	return x.avgProgress.Get(func() float64 { return x.specQuality * x.avgProofQuality })
}

func (*VerificationProgress) ProductPrefix() string { return "VerificationProgress" }
func (x *VerificationProgress) ProductElements() []any {
	return []any{x.specQuality, x.binaryProofQuality, x.avgProofQuality}
}

// DependencyAnalysisProgressSupporter is the class `DependencyAnalysisProgressSupporter(queries: FinalGraphInterpreter)`.
type DependencyAnalysisProgressSupporter struct {
	queries *FinalGraphInterpreter

	// dependencyGraph is the private val `dependencyGraph = queries.getGraph`.
	dependencyGraph ReadOnlyDependencyGraph[*Final]

	// sourceToAssertionNodesMap is the private lazy val of the same name.
	sourceToAssertionNodesMap rt.Lazy[rt.Map[silver.DependencyAnalysisSourceInfo, rt.Set[GeneralAssertionNode]]]
	// edgesConnectingMethodsUpwards is the private lazy val of the same name.
	edgesConnectingMethodsUpwards rt.Lazy[rt.Map[int, rt.Set[int]]]
	// edgesConnectingMethodsDownwards is the private lazy val of the same name.
	edgesConnectingMethodsDownwards rt.Lazy[rt.Map[int, rt.Set[int]]]

	// deps is the val `deps: DAMemo[(DependencyAnalysisSourceInfo, DATraversalMode), Set[CompactUserLevelDependencyAnalysisNode]]`.
	deps *DAMemo[rt.Tuple2[silver.DependencyAnalysisSourceInfo, *rt.EnumValue], rt.Set[*CompactUserLevelDependencyAnalysisNode]]
}

// NewDependencyAnalysisProgressSupporter is the constructor of DependencyAnalysisProgressSupporter.
func NewDependencyAnalysisProgressSupporter(queries *FinalGraphInterpreter) *DependencyAnalysisProgressSupporter {
	x := &DependencyAnalysisProgressSupporter{queries: queries}
	x.dependencyGraph = queries.GetGraph()
	x.deps = NewDAMemo(func(key rt.Tuple2[silver.DependencyAnalysisSourceInfo, *rt.EnumValue]) rt.Set[*CompactUserLevelDependencyAnalysisNode] {
		return x.computeDependencies(key.F1, key.F2)
	})
	return x
}

// Queries is the constructor param val `queries`.
func (x *DependencyAnalysisProgressSupporter) Queries() *FinalGraphInterpreter { return x.queries }

// DependencyGraph is the private val `dependencyGraph`.
func (x *DependencyAnalysisProgressSupporter) DependencyGraph() ReadOnlyDependencyGraph[*Final] {
	return x.dependencyGraph
}

// Deps is the val `deps`.
func (x *DependencyAnalysisProgressSupporter) Deps() *DAMemo[rt.Tuple2[silver.DependencyAnalysisSourceInfo, *rt.EnumValue], rt.Set[*CompactUserLevelDependencyAnalysisNode]] {
	return x.deps
}

// getSourceToAssertionNodesMap returns the private lazy val sourceToAssertionNodesMap:
// `queries.getNonInternalAssertionNodes.groupBy(_.sourceInfo)`.
func (x *DependencyAnalysisProgressSupporter) getSourceToAssertionNodesMap() rt.Map[silver.DependencyAnalysisSourceInfo, rt.Set[GeneralAssertionNode]] {
	return x.sourceToAssertionNodesMap.Get(func() rt.Map[silver.DependencyAnalysisSourceInfo, rt.Set[GeneralAssertionNode]] {
		return rt.GroupBy(x.queries.GetNonInternalAssertionNodes().ToSeq(), func(n GeneralAssertionNode) silver.DependencyAnalysisSourceInfo {
			return n.SourceInfo()
		}).MapValues(func(ns []GeneralAssertionNode) rt.Set[GeneralAssertionNode] {
			return rt.SetOf(ns...)
		})
	})
}

// getEdgesConnectingMethodsUpwards returns the private lazy val edgesConnectingMethodsUpwards:
// `dependencyGraph.getEdgesConnectingMethodsUpwards`.
func (x *DependencyAnalysisProgressSupporter) getEdgesConnectingMethodsUpwards() rt.Map[int, rt.Set[int]] {
	return x.edgesConnectingMethodsUpwards.Get(func() rt.Map[int, rt.Set[int]] {
		return x.dependencyGraph.GetEdgesConnectingMethodsUpwards()
	})
}

// getEdgesConnectingMethodsDownwards returns the private lazy val edgesConnectingMethodsDownwards:
// `dependencyGraph.getEdgesConnectingMethodsDownwards`.
func (x *DependencyAnalysisProgressSupporter) getEdgesConnectingMethodsDownwards() rt.Map[int, rt.Set[int]] {
	return x.edgesConnectingMethodsDownwards.Get(func() rt.Map[int, rt.Set[int]] {
		return x.dependencyGraph.GetEdgesConnectingMethodsDownwards()
	})
}

// computeDependencies is the body of the DAMemo above:
//
//	Computes all dependencies of a given dependency node. Intermediate results are cached at procedure-boundaries.
//	That is, the dependencies of each pre- and postcondition are cached and can thus be reused for subsequent computations.
//	We do not cache intraprocedural dependencies to allow for precise computation of dependencies using the low-level graph.
func (x *DependencyAnalysisProgressSupporter) computeDependencies(assertionNode silver.DependencyAnalysisSourceInfo,
	mode *rt.EnumValue) rt.Set[*CompactUserLevelDependencyAnalysisNode] {

	// TODO ake: maybe this should be moved to the FinalGraphInterpreter such that other queries can be optimized as well.
	var compute func(currentNode silver.DependencyAnalysisSourceInfo,
		visited rt.Set[rt.Tuple2[silver.DependencyAnalysisSourceInfo, *rt.EnumValue]],
		traversalMode *rt.EnumValue) rt.Set[*CompactUserLevelDependencyAnalysisNode]

	compute = func(currentNode silver.DependencyAnalysisSourceInfo,
		visited rt.Set[rt.Tuple2[silver.DependencyAnalysisSourceInfo, *rt.EnumValue]],
		traversalMode *rt.EnumValue) rt.Set[*CompactUserLevelDependencyAnalysisNode] {

		key := rt.T2(currentNode, traversalMode)
		if visited.Contains(key) {
			return rt.EmptySet[*CompactUserLevelDependencyAnalysisNode]() // break cycles to avoid infinite loops
		} else if x.deps.Contains(key) {
			return x.deps.Apply(key)
		}
		updatedVisited := visited.Plus(key)
		allNonInternalAssertions := x.getSourceToAssertionNodesMap().GetOrElse(currentNode,
			func() rt.Set[GeneralAssertionNode] { return rt.EmptySet[GeneralAssertionNode]() })

		// compute intraprocedural dependencies without caching any intermediate results
		intraMethodDependencies := x.dependencyGraph.ComputeDependencies(rt.UpSet[DependencyAnalysisNode](allNonInternalAssertions), true, false, false)
		nonInternalIntraMethodDependencies := intraMethodDependencies.Filter(x.queries.IsNonInternalAssumptionNode)

		// recursively compute all interprocedural dependencies and cache results at procedure-boundaries
		var relevantInterProceduralEdges rt.Map[int, rt.Set[int]]
		switch {
		case rt.Equal(DATraversalMode.Upwards(), traversalMode):
			relevantInterProceduralEdges = x.getEdgesConnectingMethodsUpwards()
		case rt.Equal(DATraversalMode.Downwards(), traversalMode):
			relevantInterProceduralEdges = x.getEdgesConnectingMethodsDownwards()
		default:
			panic(rt.NewMatchError(traversalMode))
		}
		interProceduralNodeIds := intraMethodDependencies.FlatMap(func(n DependencyAnalysisNode) []int {
			return relevantInterProceduralEdges.GetOrElse(n.Id(), func() rt.Set[int] { return rt.EmptySet[int]() }).ToSeq()
		})
		interProceduralNodes := interProceduralNodeIds.FlatMap(func(id int) []DependencyAnalysisNode {
			return x.queries.GetGraph().GetNodeById(id).ToSeq()
		})
		interProceduralDependencies := interProceduralNodes.Map(func(n DependencyAnalysisNode) silver.DependencyAnalysisSourceInfo {
			return n.SourceInfo()
		}).FlatMap(func(node silver.DependencyAnalysisSourceInfo) []*CompactUserLevelDependencyAnalysisNode {
			return compute(node, updatedVisited, traversalMode).ToSeq()
		})

		// put together all identified dependencies and cache the result
		result := x.reduceCompactUserLevelNodes(
			x.toCompactUserLevelNodes(nonInternalIntraMethodDependencies.Union(interProceduralNodes)).Union(interProceduralDependencies).ToSeq()).
			Filter(func(n *CompactUserLevelDependencyAnalysisNode) bool {
				return !rt.Equal(n.Source(), currentNode)
			})
		x.deps.Put(key, result)
		return result
	}

	return compute(assertionNode, rt.EmptySet[rt.Tuple2[silver.DependencyAnalysisSourceInfo, *rt.EnumValue]](), mode)
}

// reduceCompactUserLevelNodes is `private def reduceCompactUserLevelNodes(inputNodes: Iterable[CompactUserLevelDependencyAnalysisNode]): Set[CompactUserLevelDependencyAnalysisNode]`.
//
// It merges results of several computations by merging low-level nodes belonging to the same source.
func (x *DependencyAnalysisProgressSupporter) reduceCompactUserLevelNodes(inputNodes []*CompactUserLevelDependencyAnalysisNode) rt.Set[*CompactUserLevelDependencyAnalysisNode] {
	resultMap := rt.NewMutMap[silver.DependencyAnalysisSourceInfo, *CompactUserLevelDependencyAnalysisNode]()
	for _, node := range inputNodes {
		if lookup, ok := resultMap.Lookup(node.Source()); ok {
			existing := lookup
			resultMap.Put(node.Source(), NewCompactUserLevelDependencyAnalysisNode(
				node.Source(),
				existing.AssumptionTypes().Union(node.AssumptionTypes()),
				existing.AssertionTypes().Union(node.AssertionTypes()),
				existing.HasFailures() || node.HasFailures(),
			))
		} else {
			resultMap.Put(node.Source(), node)
		}
	}
	return rt.SetOf(resultMap.Values()...)
}

// toCompactUserLevelNodes is `private def toCompactUserLevelNodes(lowLevelNodes: Set[DependencyAnalysisNode]): Set[CompactUserLevelDependencyAnalysisNode]`.
func (x *DependencyAnalysisProgressSupporter) toCompactUserLevelNodes(lowLevelNodes rt.Set[DependencyAnalysisNode]) rt.Set[*CompactUserLevelDependencyAnalysisNode] {
	grouped := rt.GroupBy(lowLevelNodes.ToSeq(), func(n DependencyAnalysisNode) silver.DependencyAnalysisSourceInfo {
		return n.SourceInfo()
	})
	var out []*CompactUserLevelDependencyAnalysisNode
	for _, e := range grouped.Entries() {
		source, nodes := e.F1, e.F2
		var assertionNodes []GeneralAssertionNode
		var assumptionTypes []silver.OriginType
		for _, node := range nodes {
			if a, ok := node.(GeneralAssertionNode); ok {
				assertionNodes = append(assertionNodes, a)
			}
			if a, ok := node.(GeneralAssumptionNode); ok {
				assumptionTypes = append(assumptionTypes, a.OriginType())
			}
		}
		assertionTypes := rt.Map1(assertionNodes, func(a GeneralAssertionNode) silver.OriginType { return a.OriginType() })
		hasFailures := rt.Exists(assertionNodes, func(a GeneralAssertionNode) bool { return a.HasFailed() })
		out = append(out, NewCompactUserLevelDependencyAnalysisNode(source,
			rt.SetOf(assumptionTypes...), rt.SetOf(assertionTypes...), hasFailures))
	}
	return rt.SetOf(out...)
}

// computeAssertionQuality is `private def computeAssertionQuality(allDependencies: Set[CompactUserLevelDependencyAnalysisNode], assertion: DependencyAnalysisSourceInfo): Option[Double]`.
//
// Computes the assertion quality given an assertion node and all of its dependencies.
// It returns None if the assertion trivially verifies (it has no dependencies). Otherwise, it returns the assertion quality.
// If the assertion encountered a failure, i.e. it could not be proven to hold, then the assertion quality is 0.0.
// Otherwise, the assertion quality is defined as the fraction of non-assumption dependencies over all dependencies.
func (x *DependencyAnalysisProgressSupporter) computeAssertionQuality(allDependencies rt.Set[*CompactUserLevelDependencyAnalysisNode],
	assertion silver.DependencyAnalysisSourceInfo) rt.Option[float64] {

	var assertionNodes []GeneralAssertionNode
	for _, n := range x.getSourceToAssertionNodesMap().GetOrElse(assertion,
		func() rt.Set[GeneralAssertionNode] { return rt.EmptySet[GeneralAssertionNode]() }).ToSeq() {
		assertionNodes = append(assertionNodes, n)
	}
	var zeroQualityAssertionNodes []GeneralAssertionNode
	for _, node := range assertionNodes {
		if node.HasFailed() || rt.Equal(node.OriginType(), silver.ExplicitPostcondition) {
			zeroQualityAssertionNodes = append(zeroQualityAssertionNodes, node)
		}
	}
	// assertions with failures have quality of 0.0
	if len(zeroQualityAssertionNodes) > 0 {
		return rt.Some(0.0)
	} else if allDependencies.IsEmpty() {
		return rt.None[float64]() // we filter out trivial assertions, e.g. assertions that do not have any dependencies
	}
	explicitDeps := allDependencies.Filter(func(n *CompactUserLevelDependencyAnalysisNode) bool {
		return n.AssumptionTypes().Exists(func(t silver.OriginType) bool {
			_, ok := t.(silver.ExplicitAssumptionType)
			return ok
		})
	}).Map(func(n *CompactUserLevelDependencyAnalysisNode) silver.DependencyAnalysisSourceInfo { return n.Source() })
	numDepsTotal := allDependencies.Len()
	return rt.Some(float64(numDepsTotal-explicitDeps.Len()) / float64(numDepsTotal))
}

// getAssertionsRelevantForProgress is `private def getAssertionsRelevantForProgress: Map[DependencyAnalysisSourceInfo, Set[GeneralAssertionNode]]`.
func (x *DependencyAnalysisProgressSupporter) getAssertionsRelevantForProgress() rt.Map[silver.DependencyAnalysisSourceInfo, rt.Set[GeneralAssertionNode]] {
	return x.getSourceToAssertionNodesMap().Filter(func(k silver.DependencyAnalysisSourceInfo, assertionNodes rt.Set[GeneralAssertionNode]) bool {
		return !rt.Exists(assertionNodes.ToSeq(), func(node GeneralAssertionNode) bool {
			_, isImported := node.OriginType().(silver.ImportedType)
			_, isPrecondition := node.OriginType().(silver.PreconditionType)
			return isImported || isPrecondition
		})
	})
}

// ComputeVerificationProgress is
// `def computeVerificationProgress(enableDebugOutput: Boolean = false, report: String => Unit = println): VerificationProgress`.
// Scala default arguments are passed explicitly by callers.
//
// @return the verification progress of the entire program.
// Verification progress is defined as the product of specification quality and proof quality.
// Specification quality is the fraction of source code statements that is a dependency of any proof obligation.
// Proof quality is computed in two ways: the binary proof quality is the fraction of proof obligations with an
// assertion quality of 1, and the average proof quality is the average assertion quality over all proof obligations.
// Assertion quality of an assertion a is the fraction of non-assumption dependencies over all dependencies of the assertion a.
func (x *DependencyAnalysisProgressSupporter) ComputeVerificationProgress(enableDebugOutput bool, report func(string)) *VerificationProgress {

	// compute all dependencies of each proof obligation
	allAssertions := x.getAssertionsRelevantForProgress().KeySet().ToSeq()
	type assertionDeps struct {
		assertion silver.DependencyAnalysisSourceInfo
		deps      rt.Set[*CompactUserLevelDependencyAnalysisNode]
	}
	var allDependenciesPerAssertionNode []assertionDeps
	for _, ass := range allAssertions {
		ups := x.deps.Apply(rt.T2(ass, DATraversalMode.Upwards()))
		downs := x.deps.Apply(rt.T2(ass, DATraversalMode.Downwards()))
		allDependenciesPerAssertionNode = append(allDependenciesPerAssertionNode, assertionDeps{ass, x.reduceCompactUserLevelNodes(ups.Union(downs).ToSeq())})
	}

	var coveredNodes []*CompactUserLevelDependencyAnalysisNode
	for _, d := range allDependenciesPerAssertionNode {
		coveredNodes = append(coveredNodes, d.deps.ToSeq()...)
	}
	specQuality := x.computeSpecQuality(rt.SetOf(coveredNodes...), enableDebugOutput, report)

	type assertionQuality struct {
		quality float64
		source  silver.DependencyAnalysisSourceInfo
	}
	var assertionQualities []assertionQuality
	for _, d := range allDependenciesPerAssertionNode {
		if q := x.computeAssertionQuality(d.deps, d.assertion); q.IsDefined() {
			assertionQualities = append(assertionQualities, assertionQuality{q.Get(), d.assertion})
		}
	}
	numNonTrivialAssertions := len(assertionQualities)

	// all-or-nothing: an assertion only counts if it has no assumption dependencies
	var fullyVerifiedAssertions []assertionQuality
	for _, q := range assertionQualities {
		if q.quality == 1.0 {
			fullyVerifiedAssertions = append(fullyVerifiedAssertions, q)
		}
	}
	binaryProofQuality := 1.0
	if numNonTrivialAssertions > 0 {
		binaryProofQuality = float64(len(fullyVerifiedAssertions)) / float64(numNonTrivialAssertions)
	}

	// partial credit: every assertion contributes its assertion quality
	assertionQualitiesSum := 0.0
	for _, q := range assertionQualities {
		assertionQualitiesSum += q.quality
	}
	avgProofQuality := 1.0
	if numNonTrivialAssertions > 0 {
		avgProofQuality = assertionQualitiesSum / float64(numNonTrivialAssertions)
	}

	if enableDebugOutput {
		sortQualities := func(qs []assertionQuality) []assertionQuality {
			return rt.SortWith(qs, func(a, b assertionQuality) bool {
				la, lb := a.source.GetLineNumber(), b.source.GetLineNumber()
				if !rt.Equal(la, lb) {
					return optionIntLess(la, lb)
				}
				return a.source.String() < b.source.String()
			})
		}
		// showQuality renders the Scala tuple (quality, source).
		showQuality := func(q assertionQuality) string {
			return "(" + pruningSupporterDoubleString(q.quality) + "," + q.source.String() + ")"
		}
		report(
			fmt.Sprintf("fullyVerifiedAssertions:\n\t%s\nassertionQualitiesSum:\n\t%s",
				strings.Join(rt.Map1(sortQualities(fullyVerifiedAssertions), showQuality), "\n\t"),
				strings.Join(rt.Map1(sortQualities(assertionQualities), showQuality), "\n\t")))
	}

	report(fmt.Sprintf("specQuality = %s\nbinary proof quality: %s / %s = %s\naverage proof quality: %s / %s = %s\n",
		pruningSupporterDoubleString(specQuality), rt.Str(len(fullyVerifiedAssertions)), rt.Str(numNonTrivialAssertions), pruningSupporterDoubleString(binaryProofQuality),
		pruningSupporterDoubleString(assertionQualitiesSum), rt.Str(numNonTrivialAssertions), pruningSupporterDoubleString(avgProofQuality)))

	return NewVerificationProgress(specQuality, binaryProofQuality, avgProofQuality)
}

// optionIntLess orders Option[Int] like Scala's implicit Option ordering (None before Some).
func optionIntLess(a, b rt.Option[int]) bool {
	if a.IsDefined() != b.IsDefined() {
		return !a.IsDefined()
	}
	if !a.IsDefined() {
		return false
	}
	return a.Get() < b.Get()
}

// computeSpecQuality is
// `private def computeSpecQuality(coveredNodes: Set[CompactUserLevelDependencyAnalysisNode], enableDebugOutput: Boolean, report: String => Unit): Double`.
//
// Computes the specification quality given the covered nodes. Specification quality is defined as the fraction of
// all (user-level) nodes in the graph that are covered.
func (x *DependencyAnalysisProgressSupporter) computeSpecQuality(coveredNodes rt.Set[*CompactUserLevelDependencyAnalysisNode],
	enableDebugOutput bool, report func(string)) float64 {

	explicitAssertions := x.toCompactUserLevelNodes(rt.UpSet[DependencyAnalysisNode](x.queries.GetExplicitAssertionNodes()))
	var explicitSources []silver.DependencyAnalysisSourceInfo
	for _, n := range explicitAssertions.ToSeq() {
		explicitSources = append(explicitSources, n.Source())
	}
	var allSourceCodeNodes []silver.DependencyAnalysisSourceInfo
	seen := rt.NewMutSet[silver.DependencyAnalysisSourceInfo]()
	explicitSourceSet := rt.SetOf(explicitSources...)
	for _, n := range x.toCompactUserLevelNodes(rt.UpSet[DependencyAnalysisNode](x.queries.GetNonInternalAssumptionNodes())).ToSeq() {
		if rt.Exists(n.AssumptionTypes().ToSeq(), func(t silver.OriginType) bool {
			_, ok := t.(silver.SourceCodeType)
			return ok
		}) {
			if !explicitSourceSet.Contains(n.Source()) && !seen.Contains(n.Source()) {
				seen.Add(n.Source())
				allSourceCodeNodes = append(allSourceCodeNodes, n.Source())
			}
		}
	}

	if len(allSourceCodeNodes) == 0 {
		return 1.0
	}
	allSet := rt.SetOf(allSourceCodeNodes...)
	coveredSources := rt.NewMutSet[silver.DependencyAnalysisSourceInfo]()
	for _, n := range coveredNodes.ToSeq() {
		if allSet.Contains(n.Source()) {
			coveredSources.Add(n.Source())
		}
	}
	coveredSourceCodeNodes := coveredSources.ToSet()
	if enableDebugOutput {
		sortSources := func(srcs []silver.DependencyAnalysisSourceInfo) []silver.DependencyAnalysisSourceInfo {
			return rt.SortWith(srcs, func(a, b silver.DependencyAnalysisSourceInfo) bool {
				la, lb := a.GetLineNumber(), b.GetLineNumber()
				if !rt.Equal(la, lb) {
					return optionIntLess(la, lb)
				}
				return a.String() < b.String()
			})
		}
		uncovered := allSet.Diff(coveredSourceCodeNodes).ToSeq()
		report(fmt.Sprintf("Covered Source Code:\n\t%s\nUncovered Source Code:\n\t%s",
			strings.Join(rt.Map1(sortSources(coveredSourceCodeNodes.ToSeq()), func(s silver.DependencyAnalysisSourceInfo) string { return rt.Str(s) }), "\n\t"),
			strings.Join(rt.Map1(sortSources(uncovered), func(s silver.DependencyAnalysisSourceInfo) string { return rt.Str(s) }), "\n\t")))
	}

	report(fmt.Sprintf("Spec Quality = %s / %s", rt.Str(coveredSourceCodeNodes.Len()), rt.Str(allSet.Len())))
	return float64(coveredSourceCodeNodes.Len()) / float64(allSet.Len())
}

// ComputeAssumptionRanking is `def computeAssumptionRanking(): List[(String, Double)]`.
//
// @return a list of assumption nodes ordered by their impact on proof quality.
func (x *DependencyAnalysisProgressSupporter) ComputeAssumptionRanking() []rt.Tuple2[string, float64] {
	var flattened []DependencyAnalysisNode
	for _, ns := range x.getAssertionsRelevantForProgress().Values() {
		for _, n := range ns.ToSeq() {
			flattened = append(flattened, n)
		}
	}
	allAssertions := x.queries.ToUserLevelNodes(flattened)

	type assertionAssumptions struct {
		assertion   *UserLevelDependencyAnalysisNode
		assumptions rt.Set[*UserLevelDependencyAnalysisNode]
	}
	var relevantDependenciesPerAssertion []assertionAssumptions
	for _, ass := range allAssertions.ToSeq() {
		assumptions := NewSetNodeOps(x.queries.ToUserLevelNodes(
			x.queries.ComputeNonInternalDependencies(ass.LowerLevelNodes(), true).ToSeq())).DiffBySource(rt.SetOf(ass))
		if assumptions.NonEmpty() || ass.HasFailures() || ass.AssertionTypes().Contains(silver.ExplicitPostcondition) {
			relevantDependenciesPerAssertion = append(relevantDependenciesPerAssertion, assertionAssumptions{ass, assumptions})
		}
	}
	numAssertions := float64(len(relevantDependenciesPerAssertion))

	type assumptionImpact struct {
		assumption silver.DependencyAnalysisSourceInfo
		impact     float64
	}
	var assumptionImpacts []assumptionImpact
	for _, rel := range relevantDependenciesPerAssertion {
		explicitDeps := UserLevelDependencyAnalysisNodeObj.ExtractByAssumptionType(rel.assumptions,
			func(t silver.OriginType) bool {
				_, ok := t.(silver.ExplicitAssumptionType)
				return ok
			})
		for _, node := range explicitDeps.ToSeq() {
			assumptionImpacts = append(assumptionImpacts, assumptionImpact{node.Source(), 1.0 / float64(rel.assumptions.Len()) / numAssertions})
		}
	}

	var unverifiedAssertionImpacts []assumptionImpact
	for _, assertion := range x.getAssertionsWithZeroQuality().ToSeq() {
		unverifiedAssertionImpacts = append(unverifiedAssertionImpacts, assumptionImpact{assertion, 1.0 / numAssertions})
	}

	grouped := rt.NewMutMap[silver.DependencyAnalysisSourceInfo, []float64]()
	add := func(im assumptionImpact) {
		existing := grouped.GetOrElse(im.assumption, func() []float64 { return nil })
		grouped.Put(im.assumption, rt.Append(existing, im.impact))
	}
	for _, im := range assumptionImpacts {
		add(im)
	}
	for _, im := range unverifiedAssertionImpacts {
		add(im)
	}

	// Mapping over a Scala Map to pairs yields a Map again: assumptions with the same string representation collapse, the last one wins.
	totalImpacts := rt.EmptyMap[string, float64]()
	for _, e := range grouped.ToMap().Entries() {
		sum := 0.0
		for _, v := range e.F2 {
			sum += v
		}
		totalImpacts = totalImpacts.Updated(e.F1.String(), sum)
	}
	return rt.Reverse(rt.SortBy(totalImpacts.Entries(), func(e rt.Tuple2[string, float64]) float64 { return e.F2 }))
}

// getAssertionsWithZeroQuality is `private def getAssertionsWithZeroQuality: Set[DependencyAnalysisSourceInfo]`.
func (x *DependencyAnalysisProgressSupporter) getAssertionsWithZeroQuality() rt.Set[silver.DependencyAnalysisSourceInfo] {
	allAssertions := x.queries.ToUserLevelNodes(rt.Up[DependencyAnalysisNode](x.queries.GetNonInternalAssertionNodes().ToSeq()))
	out := allAssertions.Filter(func(assertion *UserLevelDependencyAnalysisNode) bool {
		return assertion.HasFailures() || assertion.AssertionTypes().Contains(silver.ExplicitPostcondition)
	})
	return NewSetNodeOps(out).ToSourceSet()
}

// ComputeUncoveredStatementsPerMember is `def computeUncoveredStatementsPerMember(): Map[String, List[DependencyAnalysisSourceInfo]]`.
//
// Returns all uncovered source code statements.
func (x *DependencyAnalysisProgressSupporter) ComputeUncoveredStatementsPerMember() rt.Map[string, []silver.DependencyAnalysisSourceInfo] {
	allAssertions := x.getAssertionsRelevantForProgress()

	// assumptionNodeEntry is the key (n.sourceInfo, n.memberStr).
	type assumptionNodeEntry = rt.Tuple2[silver.DependencyAnalysisSourceInfo, string]
	var allDepNodes []DependencyAnalysisNode
	for _, e := range allAssertions.Entries() {
		srcInfo, assertionNodes := e.F1, e.F2
		deps := x.queries.ComputeNonInternalDependencies(rt.UpSet[DependencyAnalysisNode](assertionNodes), true)
		allDepNodes = append(allDepNodes, deps.Filter(func(n DependencyAnalysisNode) bool {
			return !rt.Equal(n.SourceInfo(), srcInfo)
		}).ToSeq()...)
	}
	allDependencies := rt.GroupBy(allDepNodes, func(n DependencyAnalysisNode) silver.DependencyAnalysisSourceInfo {
		return n.SourceInfo()
	})

	explicitAssertions := rt.GroupBy(x.queries.GetExplicitAssertionNodes().ToSeq(), func(n GeneralAssertionNode) silver.DependencyAnalysisSourceInfo {
		return n.SourceInfo()
	})

	allNodes := rt.GroupBy(x.queries.GetNonInternalAssumptionNodes().ToSeq(), func(n DependencyAnalysisNode) assumptionNodeEntry {
		return rt.T2(n.SourceInfo(), n.MemberStr())
	})
	var allSourceCodeStmts []assumptionNodeEntry
	for _, e := range allNodes.Entries() {
		if rt.Exists(e.F2, func(n DependencyAnalysisNode) bool {
			_, ok := n.OriginType().(silver.SourceCodeType)
			return ok
		}) && !explicitAssertions.Contains(e.F1.F1) {
			allSourceCodeStmts = append(allSourceCodeStmts, e.F1)
		}
	}

	var uncoveredSourceCodeStmts []assumptionNodeEntry
	for _, n := range allSourceCodeStmts {
		if !allDependencies.Contains(n.F1) {
			uncoveredSourceCodeStmts = append(uncoveredSourceCodeStmts, n)
		}
	}
	groupedByMember := rt.GroupBy(uncoveredSourceCodeStmts, func(n assumptionNodeEntry) string { return n.F2 })
	result := rt.NewMutMap[string, []silver.DependencyAnalysisSourceInfo]()
	for _, e := range groupedByMember.Entries() {
		var sources []silver.DependencyAnalysisSourceInfo
		for _, n := range e.F2 {
			sources = append(sources, n.F1)
		}
		result.Put(e.F1, rt.SortWith(sources, func(a, b silver.DependencyAnalysisSourceInfo) bool {
			return optionIntLess(a.GetLineNumber(), b.GetLineNumber())
		}))
	}
	return result.ToMap()
}
