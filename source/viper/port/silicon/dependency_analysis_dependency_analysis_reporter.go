// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/DependencyAnalysisReporter.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DependencyAnalysisReporter is the case class `DependencyAnalysisReporter(name: String = "dependencyAnalysis_reporter")`
// extending the Silver reporter trait. Its reports are discarded.
type DependencyAnalysisReporter struct {
	name string
	// finalGraphQueries is the Scala `var finalGraphQueries: Option[FinalGraphInterpreter] = None`.
	finalGraphQueries rt.Option[*FinalGraphInterpreter]
}

// NewDependencyAnalysisReporter is the constructor of DependencyAnalysisReporter. Scala default arguments are passed explicitly.
func NewDependencyAnalysisReporter(name string) *DependencyAnalysisReporter {
	x := &DependencyAnalysisReporter{name: name}
	x.finalGraphQueries = rt.None[*FinalGraphInterpreter]()
	return x
}

func (*DependencyAnalysisReporter) Is_Reporter() {}

// Name is the parameter val `name`.
func (x *DependencyAnalysisReporter) Name() string { return x.name }

// FinalGraphQueries is the var `finalGraphQueries`.
func (x *DependencyAnalysisReporter) FinalGraphQueries() rt.Option[*FinalGraphInterpreter] {
	return x.finalGraphQueries
}

// SetFinalGraphQueries sets the var `finalGraphQueries`.
func (x *DependencyAnalysisReporter) SetFinalGraphQueries(v rt.Option[*FinalGraphInterpreter]) {
	x.finalGraphQueries = v
}

// Report is `override def report(msg: Message): Unit = {}`.
func (x *DependencyAnalysisReporter) Report(msg silver.Message) {}

func (x *DependencyAnalysisReporter) ProductPrefix() string { return "DependencyAnalysisReporter" }
func (x *DependencyAnalysisReporter) ProductElements() []any {
	return []any{x.name}
}
