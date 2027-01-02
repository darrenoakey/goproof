// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Source: src/main/scala/viper/gobra/reporting/BacktranslatingReporter.scala
package reporting

import (
    "gobra-direct/util"
    vpr "gobra-direct/viper/silver"
)

// MessageBackTranslator translates an individual Silver report to Gobra.
type MessageBackTranslator interface {
	Translate(msg vpr.Message) GobraMessage
}

// BacktranslatingReporter applies Silver's plugin reporting pipeline before
// forwarding the translated message to the Gobra reporter.
type BacktranslatingReporter struct {
	vpr.PluginAwareReporterBase
	reporter   GobraReporter
	name       string
	translator MessageBackTranslator
    scopedGobraProducerReserve func()func()
}

var _ vpr.PluginAwareReporter = (*BacktranslatingReporter)(nil)
var _ MessageBackTranslator = (*DefaultMessageBackTranslator)(nil)

// NewBacktranslatingReporter takes the Config values and the backend result
// converters separately, as those packages depend on reporting.
func NewBacktranslatingReporter[R any](
	reporter GobraReporter,
	backTrackInfo BackTrackInfo,
	taskName string,
	noStreamErrors bool,
	convertVerificationResult func(vpr.VerificationResult, BackTrackInfo) R,
	backTranslate func(R) VerifierResult,
) *BacktranslatingReporter {
    return NewBacktranslatingReporterWithScopedStatsLifetime(reporter,backTrackInfo,taskName,noStreamErrors,convertVerificationResult,backTranslate,nil,nil)
}

// Retain the exact source request lifetime in the original backend
// reporter construction path; no new reporter or result converter.
func NewBacktranslatingReporterWithScopedStatsLifetime[R any](
    reporter GobraReporter,backTrackInfo BackTrackInfo,taskName string,noStreamErrors bool,
    convertVerificationResult func(vpr.VerificationResult, BackTrackInfo) R,
    backTranslate func(R) VerifierResult,lifetime *ScopedStatsTaskLifetime,reserve func()func(),
) *BacktranslatingReporter {
    if (lifetime==nil)!=(reserve==nil)||
        (lifetime!=nil&&!lifetime.MatchesReporter(reporter,taskName)){
        util.Violation("scoped backend reporter task or producer ownership mismatch")
    }
	r := &BacktranslatingReporter{
		reporter:   reporter,
		name:       reporter.Name(),
		translator: newDefaultMessageBackTranslatorWithScopedStatsLifetime(backTrackInfo, taskName, noStreamErrors, convertVerificationResult, backTranslate,lifetime),
        scopedGobraProducerReserve:reserve,
	}
	r.InitPluginAwareReporterBase(r)
	return r
}

func (r *BacktranslatingReporter) Name() string { return r.name }

// Used by the actual direct backend's source-owned executor submission.
// No claim that entering DoReport proves its native Viper producer joined.
func (r *BacktranslatingReporter) ScopedGobraProducerJoin() func()func() {
    return r.scopedGobraProducerReserve
}

func (r *BacktranslatingReporter) DoReport(msg vpr.Message) {
	r.reporter.Report(r.translator.Translate(msg))
}
