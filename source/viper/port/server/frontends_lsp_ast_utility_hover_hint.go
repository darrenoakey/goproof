// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/frontends/lsp/ast/utility/HoverHint.scala

package server

import "gobra-direct/viper/rt"

// A trait for PAst nodes which should display hover information in the IDE
type HasHoverHints interface { Is_HasHoverHints(); GetHoverHints() []*HoverHint }

type HoverHint struct {
// The code hint to show when hovering (e.g. function signature).
// Displayed in a code block.
hint string
// The text hint to show when hovering (e.g. documentation)
documentation rt.Option[string]
// TODO: improve wording
// The range to highlight when hovering. If `None` then
// either the range of the hovered keyword (matching `bound`) is used
// or if the range of `bound` is met instead that is used.
highlight rt.Option[*RangePosition]
// Display the hover hint when this bound is met
bound SelectionBoundTrait
}
func NewHoverHint(hint string, documentation rt.Option[string], highlight rt.Option[*RangePosition], bound SelectionBoundTrait) *HoverHint {
x := &HoverHint{hint:hint,documentation:documentation,highlight:highlight,bound:bound}
return x
}
func (x *HoverHint) Hint() string {return x.hint}
func (x *HoverHint) Documentation() rt.Option[string] {return x.documentation}
func (x *HoverHint) Highlight() rt.Option[*RangePosition] {return x.highlight}
func (x *HoverHint) Bound() SelectionBoundTrait {return x.bound}
func (*HoverHint) Is_SelectableInBound() {}
func (*HoverHint) Is_HasRangePositions() {}
func (*HoverHint) ProductPrefix() string {return "HoverHint"}
func (x *HoverHint) ProductElements() []any {return []any{x.hint,x.documentation,x.highlight,x.bound}}
func (x *HoverHint) RangePositions() []*RangePosition { var positions []*RangePosition; if r,ok:=x.highlight.Unpack();ok{ positions=[]*RangePosition{r} }; return rt.Concat(positions,x.bound.RangePositions()) }
