// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/util/Violation.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package util

// GobraException is the common type of the translated runtime exceptions.
type GobraException interface {
	error
	isGobraException()
}

type gobraException struct{ message string }

func (e gobraException) Error() string   { return e.message }
func (gobraException) isGobraException() {}

type KnownZ3BugException struct{ gobraException }

func NewKnownZ3BugException(msg string) *KnownZ3BugException {
	return &KnownZ3BugException{gobraException{message: msg}}
}

type LogicException struct{ gobraException }

func NewLogicException(msg string) *LogicException {
	return &LogicException{gobraException{message: msg}}
}

// VerifierErrorMessage is the portion of reporting.VerifierError used by this
// file. Keeping the contract structural avoids a Go reporting↔util cycle.
type VerifierErrorMessage interface {
	Message() string
}

type UglyErrorMessage struct {
	gobraException
	VerifierError VerifierErrorMessage
}

func NewUglyErrorMessage(err VerifierErrorMessage) *UglyErrorMessage {
	return &UglyErrorMessage{
		gobraException: gobraException{message: err.Message()},
		VerifierError:  err,
	}
}

// ViolationCondition translates violation(cond, msg) and preserves Scala's
// by-name message evaluation.
func ViolationCondition(cond bool, msg func() string) {
	if !cond {
		Violation(msg())
	}
}

// Violation translates violation(msg): Nothing as a typed panic.
func Violation(msg string) { panic(NewLogicException("Logic error: " + msg)) }

// ViolationConditionWith translates violation(cond, msg, code). The callbacks
// are not evaluated unless the condition is false, and code precedes msg.
func ViolationConditionWith(cond bool, msg func() string, code func()) {
	if !cond {
		code()
		Violation(msg())
	}
}
