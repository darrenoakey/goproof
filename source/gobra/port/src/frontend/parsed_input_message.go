// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/reporting/Message.scala
// at Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06, blob 81c00947ca927e7df6a5a9f6bf2e55eb99b09c4b.
//
// ParsedInputMessage is declared here rather than in package reporting, so that reporting does not
// refer to the parser AST for it. See reporting/message.go for the translation notes shared by all
// messages.
package frontend

import (
	"fmt"

	parserast "gobra-direct/ast/frontend"
	"gobra-direct/reporting"
)

type ParsedInputMessage struct {
	Input string
	Ast   func() *parserast.PProgram
}

func NewParsedInputMessage(input string, ast func() *parserast.PProgram) ParsedInputMessage {
	return ParsedInputMessage{Input: input, Ast: ast}
}

func (ParsedInputMessage) Name() string       { return "parsed_input_message" }
func (m ParsedInputMessage) GetInput() string { return m.Input }
func (m ParsedInputMessage) GetAstFormatted() func() string {
	return func() string { return m.Ast().Formatted() }
}
func (m ParsedInputMessage) String() string {
	return fmt.Sprintf("parsed_input_message(file=%s)", m.Input)
}

// reporting.FileWriterReporter matches this message through ParsedInputReport. Without this
// assertion, a changed method would make it ignore the message silently.
var _ reporting.ParsedInputReport = ParsedInputMessage{}
