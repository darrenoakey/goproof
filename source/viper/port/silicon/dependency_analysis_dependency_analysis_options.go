// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/DependencyAnalysisOptions.scala

package silicon

// DependencyAnalysisOptions is the case class
//
//	DependencyAnalysisOptions(enableDebugging: Boolean = false)
//
// The settings of the dependency analysis, which are passed explicitly to the code that needs them.
//
// @param enableDebugging keep all low-level details in the graph instead of merging nodes
type DependencyAnalysisOptions struct {
	enableDebugging bool
}

// NewDependencyAnalysisOptions is the constructor of DependencyAnalysisOptions.
// Scala default arguments are passed explicitly by callers.
func NewDependencyAnalysisOptions(enableDebugging bool) *DependencyAnalysisOptions {
	return &DependencyAnalysisOptions{enableDebugging: enableDebugging}
}

// EnableDebugging is the param val `enableDebugging`.
func (x *DependencyAnalysisOptions) EnableDebugging() bool { return x.enableDebugging }

func (*DependencyAnalysisOptions) ProductPrefix() string { return "DependencyAnalysisOptions" }
func (x *DependencyAnalysisOptions) ProductElements() []any {
	return []any{x.enableDebugging}
}
