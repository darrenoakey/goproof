// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/graphInterpretation/DependencyGraphTestSupporter.scala

package silicon

import (
	"fmt"
	"regexp"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DependencyGraphTestSupporter is the class `DependencyGraphTestSupporter(queries: FinalGraphInterpreter, report: String => Unit = println)`.
//
// report receives the test outcomes while the tests run. Scala's default `println` is passed explicitly by callers.
type DependencyGraphTestSupporter struct {
	queries *FinalGraphInterpreter
	report  func(string)

	assumptionTypeRegex       *regexp.Regexp
	assertionTypeRegex        *regexp.Regexp
	nodeLabelRegex            *regexp.Regexp
	expectedDependenciesRegex *regexp.Regexp
	dependencyInfoRegex       *regexp.Regexp
}

// NewDependencyGraphTestSupporter is the constructor of DependencyGraphTestSupporter.
func NewDependencyGraphTestSupporter(queries *FinalGraphInterpreter, report func(string)) *DependencyGraphTestSupporter {
	// Java's \s includes \v, Go's does not.
	return &DependencyGraphTestSupporter{
		queries:                   queries,
		report:                    report,
		assumptionTypeRegex:       regexp.MustCompile(`assumptionType:([^\s\v,)"]+)`),
		assertionTypeRegex:        regexp.MustCompile(`assertionType:([^\s\v,)"]+)`),
		nodeLabelRegex:            regexp.MustCompile(`label:([^\s\v,)"]+)`),
		expectedDependenciesRegex: regexp.MustCompile(`expectedDependencies:\[([^\]]+)\]`),
		dependencyInfoRegex:       regexp.MustCompile(`@dependencyInfo\(([^()]*)\)`),
	}
}

// TestNodeTypes is `def testNodeTypes(): Unit`.
func (t *DependencyGraphTestSupporter) TestNodeTypes() {
	nodes := rt.UpSet[DependencyAnalysisNode](t.queries.GetNonInternalAssertionNodes()).Union(
		rt.UpSet[DependencyAnalysisNode](t.queries.GetNonInternalAssumptionNodes()))
	t.TestNodeTypes2(nodes)
}

// TestNodeTypes2 is `def testNodeTypes(nodes: Set[DependencyAnalysisNode]): Unit`.
func (t *DependencyGraphTestSupporter) TestNodeTypes2(nodes rt.Set[DependencyAnalysisNode]) {
	userLevelNodes := UserLevelDependencyAnalysisNodeObj.From(nodes.ToSeq())
	var tests []rt.Option[bool]
	for _, ulNode := range userLevelNodes.ToSeq() {
		tests = append(tests, t.testUserLevelNode(ulNode))
	}
	numExecutedTests := 0
	numPassedTests := 0
	for _, r := range tests {
		if r.IsDefined() {
			numExecutedTests++
		}
		if r.GetOrElse(func() bool { return false }) {
			numPassedTests++
		}
	}
	t.report(fmt.Sprintf("Node type tests: Passed %d/%d tests.", numPassedTests, numExecutedTests))
	rt.Assert(numPassedTests == numExecutedTests, func() string {
		return fmt.Sprintf("Node type test failed. Only %d/%d tests passed.", numPassedTests, numExecutedTests)
	})
}

// testUserLevelNode is `private def testUserLevelNode(ulNode: UserLevelDependencyAnalysisNode): Option[Boolean]`.
func (t *DependencyGraphTestSupporter) testUserLevelNode(ulNode *UserLevelDependencyAnalysisNode) rt.Option[bool] {
	m := t.dependencyInfoRegex.FindStringSubmatch(ulNode.Source().String())
	if m == nil {
		return rt.None[bool]()
	}
	dependencyInfo := m[1]
	isAssumptionTypeCorrect, isTested := t.TestTypeInternal(dependencyInfo, t.assumptionTypeRegex, ulNode.AssumptionTypes())
	isAssertionTypeCorrect, isTested2 := t.TestTypeInternal(dependencyInfo, t.assertionTypeRegex, ulNode.AssertionTypes())

	t.printIfFalse(isAssumptionTypeCorrect,
		fmt.Sprintf("Wrong assumption type for node %s having assumption types %s.", ulNode.Source().String(), rt.Str(ulNode.AssumptionTypes())))
	t.printIfFalse(isAssertionTypeCorrect,
		fmt.Sprintf("Wrong assertion type for node %s having assertion types %s.", ulNode.Source().String(), rt.Str(ulNode.AssertionTypes())))
	if isTested || isTested2 {
		return rt.Some(isAssumptionTypeCorrect && isAssertionTypeCorrect)
	}
	return rt.None[bool]()
}

// TestTypeInternal is `def testTypeInternal(dependencyInfo: String, pattern: Regex, reportedTypes: Set[OriginType.OriginType]): (Boolean, Boolean)`.
// returns (testSucceeded?, tested?)
func (t *DependencyGraphTestSupporter) TestTypeInternal(dependencyInfo string, pattern *regexp.Regexp, reportedTypes rt.Set[silver.OriginType]) (bool, bool) {
	m := pattern.FindStringSubmatch(dependencyInfo)
	if m == nil {
		return true, false // not tested
	}
	expectedTypeStr := m[1]
	expectedTypeOpt := silver.OriginTypeObj.FromString(expectedTypeStr)
	if !expectedTypeOpt.IsDefined() {
		t.report(fmt.Sprintf("ERROR: could not parse assumption type %s.", expectedTypeStr))
		return false, true
	}
	expectedType := expectedTypeOpt.Get()
	filtered := reportedTypes.Filter(func(o silver.OriginType) bool {
		_, isInternal := o.(silver.InternalType)
		return !isInternal
	})
	return filtered.Equals(rt.SetOf(expectedType)), true
}

// printIfFalse is `private def printIfFalse(test: Boolean, message: String): Unit`.
func (t *DependencyGraphTestSupporter) printIfFalse(test bool, message string) {
	if !test {
		t.report(message)
	}
}

// TestDependencies is `def testDependencies(): Unit`.
func (t *DependencyGraphTestSupporter) TestDependencies() {
	var testResults []rt.Option[bool]
	for _, ulNode := range UserLevelDependencyAnalysisNodeObj.From(rt.UpSet[DependencyAnalysisNode](t.queries.GetNonInternalAssertionNodes()).ToSeq()).ToSeq() {
		testResults = append(testResults, t.TestDependencies2(ulNode))
	}
	numExecutedTests := 0
	numPassedTests := 0
	for _, r := range testResults {
		if r.IsDefined() {
			numExecutedTests++
		}
		if r.GetOrElse(func() bool { return false }) {
			numPassedTests++
		}
	}
	t.report(fmt.Sprintf("Dependency tests: Passed %d/%d tests.", numPassedTests, numExecutedTests))
	rt.Assert(numPassedTests == numExecutedTests, func() string {
		return fmt.Sprintf("Dependency test failed. Only %d/%d tests passed.", numPassedTests, numExecutedTests)
	})
}

// TestDependencies2 is `def testDependencies(assertionNode: UserLevelDependencyAnalysisNode): Option[Boolean]`.
func (t *DependencyGraphTestSupporter) TestDependencies2(assertionNode *UserLevelDependencyAnalysisNode) rt.Option[bool] {
	m := t.expectedDependenciesRegex.FindStringSubmatch(assertionNode.Source().String())
	if m == nil {
		return rt.None[bool]()
	}
	var expectedLabelsList []string
	for _, part := range rt.JavaSplit(m[1], ",") {
		expectedLabelsList = append(expectedLabelsList, rt.JavaTrim(part))
	}
	expectedLabels := rt.SetOf(expectedLabelsList...)

	queriedAssertions := assertionNode.LowLevelAssertionNodes()
	allDependencies := t.queries.ComputeNonInternalDependencies(rt.UpSet[DependencyAnalysisNode](queriedAssertions), true)
	sourceDependencies := NewSetNodeOps(UserLevelDependencyAnalysisNodeObj.From(allDependencies.ToSeq())).ToSourceSet().Diff(
		NewSetNodeOps(UserLevelDependencyAnalysisNodeObj.From(rt.Up[DependencyAnalysisNode](queriedAssertions.ToSeq()))).ToSourceSet())

	var labelSets []rt.Set[string]
	for _, node := range sourceDependencies.ToSeq() {
		var labels []string
		for _, lm := range t.nodeLabelRegex.FindAllStringSubmatch(node.String(), -1) {
			labels = append(labels, lm[1])
		}
		labelSets = append(labelSets, rt.SetOf(labels...))
	}
	labelsInReportedDeps := rt.SetOf(labelSets...)
	var actualLabels []string
	for _, labels := range labelsInReportedDeps.ToSeq() {
		if labels.Len() == 1 {
			actualLabels = append(actualLabels, labels.ToSeq()...)
		}
	}
	actualLabelInReportedDeps := rt.SetOf(actualLabels...)

	labelDiff := expectedLabels.Diff(actualLabelInReportedDeps)
	isSound := labelDiff.IsEmpty()
	t.printIfFalse(isSound, fmt.Sprintf("Missing dependencies (%s) for %s. Reported dependencies: %s",
		rt.MkString(labelDiff.ToSeq(), "", ", ", ""), assertionNode.Source().String(),
		rt.MkString(actualLabelInReportedDeps.ToSeq(), "", ", ", "")))
	return rt.Some(isSound)
}
