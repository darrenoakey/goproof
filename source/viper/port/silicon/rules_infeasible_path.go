// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/rules/InfeasiblePath.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

/**
 * Defines what the symbolic execution rules do on an infeasible path, i.e. a path whose path conditions are contradictory.
 *
 * By default, verification stops on such a path. If infeasible paths are explored, which the dependency analysis needs in
 * order to record the dependencies of the path's remaining proof obligations, verification continues until the end of
 * the path instead. The rules only state how they would continue; whether they do is decided here.
 */
type InfeasiblePathT struct {
	SymbolicExecutionRulesBase
 sourceInfeasible *sourceInfeasiblePathOwner
 sourceNativeInfeasible bool
}

var InfeasiblePath = newInfeasiblePathT()

func newInfeasiblePathT() *InfeasiblePathT {
	x := &InfeasiblePathT{}
	x.InitSelf(x)
	return x
}

func (i *InfeasiblePathT) exploreInfeasiblePaths() bool {
	return VerifierObj.Config().AnalyzeInfeasiblePaths()
}

/** True if verification stops on an infeasible path. Rules that do not have to prove a path infeasible can skip the check if false. */
func (i *InfeasiblePathT) SkipInfeasiblePaths() bool { i.requireOrdinarySourceInfeasible(); return !i.exploreInfeasiblePaths() }

func (i *InfeasiblePathT) ExploreBranch(isFeasible bool) bool { i.requireOrdinarySourceInfeasible();
	return isFeasible || i.exploreInfeasiblePaths()
}

/** True if the data of a path with the given path conditions must be joined. Infeasible paths do not contribute if they are explored. */
func (i *InfeasiblePathT) ContributesToJoin(pathConditions RecordedPathConditions) bool { i.requireOrdinarySourceInfeasible();
	return !i.exploreInfeasiblePaths() || !pathConditions.IsPathMarkedInfeasible()
}

/**
 * Checks whether the current path is known to be infeasible and the rule can therefore skip its usual work.
 * If so, records what the rule would have contributed to the dependency analysis.
 */
func (i *InfeasiblePathT) CanPathBeSkipped(v Verifier, hasAssertions func() bool, hasAssumptions bool, analysisInfos func() AnalysisInfos) bool { i.requireOrdinarySourceInfeasible();
	skip := v.Decider().IsPathMarkedInfeasible()
	if skip {
		v.Decider().HandleInfeasiblePath(hasAssertions(), hasAssumptions, analysisInfos())
	}
	return skip
}

/**
 * Handles a path that was just proven infeasible.
 *
 * @param stopped the result if verification stops on the path
 * @param alwaysContinue if true, continues even if infeasible paths are not explored
 */
func (i *InfeasiblePathT) ContinueIfExplorationEnabled(stopped func() VerificationResult, alwaysContinue bool, continuation func() VerificationResult) VerificationResult { i.requireOrdinarySourceInfeasible();
	if alwaysContinue || i.exploreInfeasiblePaths() {
		return continuation()
	}
	return stopped()
}

// ContinueIfExplorationEnabled2 is the two-argument call form (alwaysContinue = false).
func (i *InfeasiblePathT) ContinueIfExplorationEnabled2(stopped func() VerificationResult, continuation func() VerificationResult) VerificationResult { i.requireOrdinarySourceInfeasible();
	return i.ContinueIfExplorationEnabled(stopped, false, continuation)
}

/** Handles a failure that may be reported, and explores the rest of the path if further errors are wanted and infeasible paths are explored. */
func (i *InfeasiblePathT) ContinueAfterFailure(failure VerificationResult, s *State, v Verifier, continuation func() VerificationResult) VerificationResult { i.requireOrdinarySourceInfeasible();
	if s.RetryLevel() == 0 && v.ReportFurtherErrors() && i.exploreInfeasiblePaths() {
		return failure.Combine(continuation, false)
	}
	return failure
}

/** A snapshot for `resource` to continue with, for when an infeasible path has no chunk to provide the actual one. */
func (i *InfeasiblePathT) FreshSnapshot(resource silver.Resource, s *State, v Verifier) Term { i.requireOrdinarySourceInfeasible();
	var ptype rt.Option[silver.PType] = rt.None[silver.PType]()
	if i.DebugOn() {
		ptype = rt.Some[silver.PType](silver.NewPUnknown())
	}
	return v.Decider().Fresh3(v.SnapshotSupporter().OptimalSnapshotSort2(resource, s, v), ptype)
}
