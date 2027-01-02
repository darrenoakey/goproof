// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/ast/frontend/Ast.scala, PositionManager.
package frontend

import (
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/viper/deps/timsort"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

type PositionManager struct {
	sourcebase.Messaging
	ToPath func(sourcebase.ContentSource) *rt.Path
}
type PositionMessage = sourcebase.Message

func TranslateMessages[E any](m *PositionManager, messages []PositionMessage, errorFactory func(string, *vpr.SourcePosition) E) []E {
	sorted := append([]PositionMessage(nil), messages...)
	timsort.Sort(sorted, m.Compare)
	translated := make([]E, len(sorted))
	for i, msg := range sorted {
		formatted := m.FormatMessage(msg)
		start, ok := m.Positions.GetStart(msg.Value())
		if !ok {
			panic(rt.NewNoSuchElementException("None.get"))
		}
		end, ok := m.Positions.GetFinish(msg.Value())
		if !ok {
			panic(rt.NewNoSuchElementException("None.get"))
		}
		translated[i] = errorFactory(formatted, m.Translate(start, end))
	}
	return translated
}

func (m *PositionManager) Translate(start, end sourcebase.Position) *vpr.SourcePosition {
	return vpr.SourcePositionObj.Apply2(m.ToPath(start.Source),
		vpr.NewLineColumnPosition(start.Line, start.Column),
		vpr.NewLineColumnPosition(end.Line, end.Column))
}
