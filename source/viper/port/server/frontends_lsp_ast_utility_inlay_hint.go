// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/frontends/lsp/ast/utility/InlayHint.scala

package server

import "gobra-direct/viper/rt"

type HasInlayHints interface { Is_HasInlayHints(); GetInlayHints() []*InlayHint }

type InlayHint struct {
// The `_end` is ignored
position *RangePosition
label []*InlayHintLabelPart
kind rt.Option[*rt.EnumValue]
paddingLeft bool
paddingRight bool
}
func NewInlayHint(position *RangePosition, label []*InlayHintLabelPart, kind rt.Option[*rt.EnumValue], paddingLeft bool, paddingRight bool) *InlayHint {
x := &InlayHint{position:position,label:label,kind:kind,paddingLeft:paddingLeft,paddingRight:paddingRight}
return x
}
func (x *InlayHint) Position() *RangePosition {return x.position}
func (x *InlayHint) Label() []*InlayHintLabelPart {return x.label}
func (x *InlayHint) Kind() rt.Option[*rt.EnumValue] {return x.kind}
func (x *InlayHint) PaddingLeft() bool {return x.paddingLeft}
func (x *InlayHint) PaddingRight() bool {return x.paddingRight}
func (*InlayHint) Is_HasRangePositions() {}
func (*InlayHint) Is_BelongsToFile() {}
func (*InlayHint) ProductPrefix() string {return "InlayHint"}
func (x *InlayHint) ProductElements() []any {return []any{x.position,x.label,x.kind,x.paddingLeft,x.paddingRight}}
func (x *InlayHint) RangePositions() []*RangePosition { return rt.Prepend(x.position,rt.FlatMap(x.label,func(p *InlayHintLabelPart) []*RangePosition{return p.RangePositions()})) }
func (x *InlayHint) File() *rt.Path { return x.position.File() }

type InlayHintLabelPart struct {
// The value of this label part.
value string
// The tooltip text when you hover over this label part. Formatted as markdown.
// This is often not requires when `location` is set, since the tooltip will be
// handled by a `HoverHint` request at the referenced location.
tooltip rt.Option[string]
location rt.Option[*RangePosition]
}
func NewInlayHintLabelPart(value string, tooltip rt.Option[string], location rt.Option[*RangePosition]) *InlayHintLabelPart {
x := &InlayHintLabelPart{value:value,tooltip:tooltip,location:location}
return x
}
func (x *InlayHintLabelPart) Value() string {return x.value}
func (x *InlayHintLabelPart) Tooltip() rt.Option[string] {return x.tooltip}
func (x *InlayHintLabelPart) Location() rt.Option[*RangePosition] {return x.location}
func (*InlayHintLabelPart) Is_HasRangePositions() {}
func (*InlayHintLabelPart) ProductPrefix() string {return "InlayHintLabelPart"}
func (x *InlayHintLabelPart) ProductElements() []any {return []any{x.value,x.tooltip,x.location}}
func (x *InlayHintLabelPart) RangePositions() []*RangePosition { if p,ok:=x.location.Unpack();ok{return []*RangePosition{p}};return nil }

type InlayHintKindT struct {
rt.Enumeration
type_ *rt.EnumValue
parameter *rt.EnumValue
}
var InlayHintKind = func() *InlayHintKindT {
e := &InlayHintKindT{}
e.type_ = e.NewValueId(1,"Type")
e.parameter = e.NewValueId(2,"Parameter")
return e
}()
func (e *InlayHintKindT) Type() *rt.EnumValue {return e.type_}
func (e *InlayHintKindT) Parameter() *rt.EnumValue {return e.parameter}
