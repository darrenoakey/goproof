// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/file/QuantifierInlayHints.scala

package server

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type QuantifierInlayHints interface {
	ProjectAware
	Is_QuantifierInlayHints()
	HandleQuantifierChosenTriggers(quantifier silver.QuantifiedExp, triggers []*silver.Trigger, oldTriggers []*silver.Trigger)
}

func QuantifierInlayHints_HandleQuantifierChosenTriggers(self QuantifierInlayHints, quantifier silver.QuantifiedExp, triggers []*silver.Trigger, oldTriggers []*silver.Trigger) {
	sourcePos, ok := quantifier.Exp().Pos().(silver.AbstractSourcePosition)
	if !ok {
		self.Coordinator().Logger().Error(fmt.Sprintf("Got chosen triggers, but quantifier has no position: %s", rt.Str(quantifier)))
		return
	}
	pos := RangePositionObj.Apply(sourcePos)
	uri := commonPathToUri(pos.File())
	self.GetInProjectOpt(uri).Foreach(func(m *LeafManager) { quantifierInlayHintsInlayChosenTriggersAt(m, pos, triggers, oldTriggers) })
}

// quantifierInlayHintsInlayChosenTriggersAt is the private method inlayChosenTriggersAt.
func quantifierInlayHintsInlayChosenTriggersAt(m *LeafManager, expStart *RangePosition, triggers []*silver.Trigger, oldTriggers []*silver.Trigger) {
	start := Common.ToPosition(expStart.Start())
	before := fileContentFindBefore(m.Content(), start, nil, func(c rune) bool { return c != ' ' && c != '\n' })
	if b, ok := before.Unpack(); ok {
		found := b.F2
		found.Character = found.Character + 2
		trueStart := m.Content().Normalize(found).Get()
		expStart.ShiftStart(trueStart.Line-start.Line, trueStart.Character-start.Character)
	}
	expStart.SetEnd_(expStart.Start())
	isFirst := true
	for _, trigger := range triggers {
		if !rt.Contains(oldTriggers, trigger) {
			label := NewInlayHintLabelPart(rt.Str(trigger), rt.None[string](), rt.None[*RangePosition]())
			ih := NewInlayHint(expStart, []*InlayHintLabelPart{label}, rt.None[*rt.EnumValue](), isFirst, true)
			m.InlayHintContainer().Receive(false, ih)
			isFirst = false
		}
	}
}
