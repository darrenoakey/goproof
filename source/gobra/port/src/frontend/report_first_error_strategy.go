// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/ReportFirstErrorStrategy.scala.
package frontend

import (
	"github.com/antlr4-go/antlr/v4"
	gobra "gobra-direct/frontend/antlr"
)

// ReportFirstErrorStrategy never recovers; the first error either cancels
// parsing or requests the original stack-sensitive ambiguity retry.
type ReportFirstErrorStrategy struct {
	*antlr.DefaultErrorStrategy
}

func NewReportFirstErrorStrategy() *ReportFirstErrorStrategy {
	return &ReportFirstErrorStrategy{DefaultErrorStrategy: antlr.NewDefaultErrorStrategy()}
}
func (*ReportFirstErrorStrategy) Sync(antlr.Parser) {}

// ANTLR Go does not dispatch to ReportFailedPredicate on the embedding
// strategy. Replace only the notification, leaving recovery and reset state
// entirely with DefaultErrorStrategy.
type predicateErrorParser struct {
	antlr.Parser
	report func()
}

func (p predicateErrorParser) NotifyErrorListeners(string, antlr.Token, antlr.RecognitionException) {
	p.report()
}

func (s *ReportFirstErrorStrategy) ReportError(recognizer antlr.Parser, e antlr.RecognitionException) {
	if failed, ok := e.(*antlr.FailedPredicateException); ok {
		parser := predicateErrorParser{Parser: recognizer, report: func() {
			s.ReportFailedPredicate(recognizer, failed)
		}}
		s.DefaultErrorStrategy.ReportError(parser, e)
		return
	}
	s.DefaultErrorStrategy.ReportError(recognizer, e)
}

func (*ReportFirstErrorStrategy) ReportFailedPredicate(recognizer antlr.Parser, e *antlr.FailedPredicateException) {
	recognizer.NotifyErrorListeners(e.GetMessage(), e.GetOffendingToken(), e)
}

func (s *ReportFirstErrorStrategy) Recover(recognizer antlr.Parser, e antlr.RecognitionException) {
	context := recognizer.GetParserRuleContext()
	s.ReportError(recognizer, e)
	switch context.(type) {
	case *gobra.BlockContext, *gobra.ExprSwitchStmtContext, *gobra.ClosureImplProofStmtContext:
		panic(AmbiguityException{})
	}
	for context != nil {
		context.SetException(e)
		context, _ = context.GetParent().(antlr.ParserRuleContext)
	}
	panic(ParseCancellationException{Cause: e})
}

func (s *ReportFirstErrorStrategy) RecoverInline(recognizer antlr.Parser) antlr.Token {
	e := antlr.NewInputMisMatchException(recognizer)
	s.ReportError(recognizer, e)
	context := recognizer.GetParserRuleContext()
	switch context.(type) {
	case *gobra.BlockContext, *gobra.ExprSwitchStmtContext, *gobra.ClosureImplProofStmtContext:
		panic(AmbiguityException{})
	}
	for context != nil {
		context.SetException(e)
		context, _ = context.GetParent().(antlr.ParserRuleContext)
	}
	s.ReportError(recognizer, e)
	panic(ParseCancellationException{Cause: e})
}

type AmbiguityException struct{}

func (AmbiguityException) Error() string { return "ambiguous parse" }

type ParseCancellationException struct {
	Cause antlr.RecognitionException
}

func (e ParseCancellationException) Error() string { return e.Cause.GetMessage() }
