/*
 * This file is part of Kiama.
 *
 * Copyright (C) 2009-2019 Anthony M Sloane, Macquarie University.
 *
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/.
 */

// Source: Kiama 2.3.0 util/Messaging.scala, severity and positioned formatting.
package sourcebase

import (
	"fmt"
	"strings"
	"unicode/utf16"

	"gobra-direct/viper/deps/timsort"
)

type Severity uint8

const (
	Error Severity = iota
	Warning
	Information
	Hint
)

func SeverityToWord(s Severity) string {
	switch s {
	case Error:
		return "error"
	case Warning:
		return "warning"
	case Information:
		return "info"
	case Hint:
		return "hint"
	default:
		panic("unmatched severity")
	}
}

type Message struct {
	Subject  any
	Label    string
	Severity Severity
}

func (m Message) Value() any { return m.Subject }

type Messaging struct{ Positions *Positions }

func (m Messaging) Start(msg Message) (Position, bool)  { return m.Positions.GetStart(msg.Subject) }
func (m Messaging) Finish(msg Message) (Position, bool) { return m.Positions.GetFinish(msg.Subject) }
func (m Messaging) Compare(a, b Message) int {
	// Kiama constructs both strict tuples (startLine, startColumn, label)
	// before Ordering compares their components.
	aLine, aLineOK := m.Start(a)
	aColumn, aColumnOK := m.Start(a)
	aLabel := a.Label
	bLine, bLineOK := m.Start(b)
	bColumn, bColumnOK := m.Start(b)
	bLabel := b.Label

	compareOptionalInt := func(l int, lOK bool, r int, rOK bool) int {
		if !lOK && !rOK {
			return 0
		}
		if !lOK {
			return -1
		}
		if !rOK {
			return 1
		}
		if l < r {
			return -1
		}
		if l > r {
			return 1
		}
		return 0
	}
	if cmp := compareOptionalInt(aLine.Line, aLineOK, bLine.Line, bLineOK); cmp != 0 {
		return cmp
	}
	if cmp := compareOptionalInt(aColumn.Column, aColumnOK, bColumn.Column, bColumnOK); cmp != 0 {
		return cmp
	}
	aChars := utf16.Encode([]rune(aLabel))
	bChars := utf16.Encode([]rune(bLabel))
	for i := 0; i < min(len(aChars), len(bChars)); i++ {
		if aChars[i] != bChars[i] {
			return int(aChars[i]) - int(bChars[i])
		}
	}
	return len(aChars) - len(bChars)
}
func (m Messaging) FormatMessage(msg Message) string {
	if p, ok := m.Start(msg); ok {
		severity := SeverityToWord(msg.Severity)
		context, _ := p.OptContext()
		return fmt.Sprintf("%s%s: %s\n%s\n", p.Format(), severity, msg.Label, context)
	}
	return msg.Label + "\n"
}
func (m Messaging) FormatMessages(msgs []Message) string {
	sorted := append([]Message(nil), msgs...)
	timsort.Sort(sorted, m.Compare)
	var out strings.Builder
	for _, msg := range sorted {
		out.WriteString(m.FormatMessage(msg))
	}
	return out.String()
}

// MessageOf is Kiama's Messaging.message: a single message with the given severity
// when cond holds, otherwise no messages. (Not named Message, which is the struct.)
func MessageOf(value any, label string, newSeverity Severity, cond bool) []Message {
	if !cond {
		return NoMessages()
	}
	return []Message{{Subject: value, Label: label, Severity: newSeverity}}
}

// ErrorMessage is Kiama's Messaging.error: message with Error severity.
func ErrorMessage(value any, label string, cond bool) []Message {
	return MessageOf(value, label, Error, cond)
}

// NoMessages is Kiama's Messaging.noMessages: an empty message vector.
func NoMessages() []Message { return []Message{} }
