// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/reporting/DefaultMessageBackTranslator.scala,
// blob 93947ff536c8f4bc725e9edc90006e0973ec874a.
//
// Source is Source.unapply (Source.scala): the unique Gobra SourceVerifierInfo in the
// pretty metadata of a Silver node.
package reporting

import (
	"context"
	"log/slog"

	"gobra-direct/viper/silver"
)

// DefaultMessageBackTranslator converts Silver messages to Gobra reports.
type DefaultMessageBackTranslator struct {
	taskName        string
    scopedLifetime *ScopedStatsTaskLifetime
	noStreamErrors  bool
	translateResult func(silver.VerificationResult) VerifierResult
}

// NewDefaultMessageBackTranslator takes Config.TaskName and Config.NoStreamErrors
// as values because both frontend and backend already depend on reporting.
// Bind convertVerificationResult to backend.ConvertVerificationResult and
// backTranslate to BackTranslate partially applied to the same Config. R is the
// backend result type, supplied by the caller to avoid a reporting import cycle.
func NewDefaultMessageBackTranslator[R any](
	backTrackInfo BackTrackInfo,
	taskName string,
	noStreamErrors bool,
	convertVerificationResult func(silver.VerificationResult, BackTrackInfo) R,
	backTranslate func(R) VerifierResult,
) *DefaultMessageBackTranslator {
    return newDefaultMessageBackTranslatorWithScopedStatsLifetime(backTrackInfo,taskName,noStreamErrors,convertVerificationResult,backTranslate,nil)
}

func newDefaultMessageBackTranslatorWithScopedStatsLifetime[R any](
    backTrackInfo BackTrackInfo, taskName string, noStreamErrors bool,
    convertVerificationResult func(silver.VerificationResult, BackTrackInfo) R,
    backTranslate func(R) VerifierResult, lifetime *ScopedStatsTaskLifetime,
) *DefaultMessageBackTranslator {
	return &DefaultMessageBackTranslator{
		taskName:       taskName,
        scopedLifetime:lifetime,
		noStreamErrors: noStreamErrors,
		translateResult: func(result silver.VerificationResult) VerifierResult {
			return backTranslate(convertVerificationResult(result, backTrackInfo))
		},
	}
}

func (t *DefaultMessageBackTranslator) Translate(msg silver.Message) GobraMessage {
	// Retain this guard until https://github.com/viperproject/gobra/issues/556 is fixed.
	if !t.noStreamErrors {
		if m, ok := msg.(*silver.EntityFailureMessage); ok {
			if _, sourced := Source(m.Concerning()); !sourced {
				// Stream the errors of the unsourced failure before reporting the raw message.
				failure := t.translateResult(m.Result()).(Failure)
				for _, err := range failure.Errors() {
					if logger := slog.Default(); logger.Enabled(context.Background(), slog.LevelError) {
						logger.Error("Error at: " + err.FormattedMessage())
					}
				}
			}
		}
	}
	if translated, ok := t.defaultTranslate(msg); ok {
		return translated
	}
	return NewRawMessage(msg)
}

func (t *DefaultMessageBackTranslator) defaultTranslate(msg silver.Message) (GobraMessage, bool) {
	switch m := msg.(type) {
	case *silver.OverallSuccessMessage:
		return NewGobraOverallSuccessMessage(m.Verifier()), true
	case *silver.OverallFailureMessage:
		return NewGobraOverallFailureMessage(m.Verifier(), t.translateResult(m.Result())), true
	case *silver.EntitySuccessMessage:
		if info, ok := Source(m.Concerning()); ok {
			return NewGobraEntitySuccessMessage(t.taskName, m.Verifier(), m.Concerning(), info, m.VerificationTime(), m.Cached()).withScopedStatsLifetime(t.scopedLifetime), true
		}
	case *silver.EntityFailureMessage:
		if info, ok := Source(m.Concerning()); ok {
			result := t.translateResult(m.Result())
			return NewGobraEntityFailureMessage(t.taskName, m.Verifier(), m.Concerning(), info, result, m.VerificationTime(), m.Cached()).withScopedStatsLifetime(t.scopedLifetime), true
		}
	}
	return nil, false
}
