// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/frontends/lsp/ast/utility/GotoDefinition.scala

package server

import "gobra-direct/viper/rt"

type HasGotoDefinitions interface { Is_HasGotoDefinitions(); GetGotoDefinitions() []*GotoDefinition }

type GotoDefinition struct {
// The range enclosing this symbol (e.g. a function signature and body)
target *RangePosition
// The position to go to when clicked (must be contained in `range`)
targetSelection *RangePosition
bound SelectionBoundTrait
}
func NewGotoDefinition(target *RangePosition, targetSelection *RangePosition, bound SelectionBoundTrait) *GotoDefinition {
x := &GotoDefinition{target:target,targetSelection:targetSelection,bound:bound}
return x
}
func (x *GotoDefinition) Target() *RangePosition {return x.target}
func (x *GotoDefinition) TargetSelection() *RangePosition {return x.targetSelection}
func (x *GotoDefinition) Bound() SelectionBoundTrait {return x.bound}
func (*GotoDefinition) Is_SelectableInBound() {}
func (*GotoDefinition) Is_HasRangePositions() {}
func (*GotoDefinition) ProductPrefix() string {return "GotoDefinition"}
func (x *GotoDefinition) ProductElements() []any {return []any{x.target,x.targetSelection,x.bound}}
func (x *GotoDefinition) RangePositions() []*RangePosition { return rt.Concat([]*RangePosition{x.target,x.targetSelection},x.bound.RangePositions()) }
