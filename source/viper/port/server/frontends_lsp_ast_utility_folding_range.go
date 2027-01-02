// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/frontends/lsp/ast/utility/FoldingRange.scala

package server

import "gobra-direct/viper/rt"

type HasFoldingRanges interface { Is_HasFoldingRanges(); GetFoldingRanges() []*FoldingRange }

type FoldingRange struct {
range_ *RangePosition
// If `true` then `range.start.column` is ignored and the default of
// the length of the start line is used.
ignoreStartColumn bool
// If `true` then `range._end.column` is ignored and the default of
// the length of the end line is used.
ignoreEndColumn bool
// Describes the kind of the folding range such as `comment` or `region`.
// The kind is used to categorize folding ranges and used by commands like
// 'Fold all comments'. Predefined kinds are: `"comment"`, `"imports"`, `"region"`.
kind string
}
func NewFoldingRange(range_ *RangePosition, ignoreStartColumn bool, ignoreEndColumn bool, kind string) *FoldingRange {
x := &FoldingRange{range_:range_,ignoreStartColumn:ignoreStartColumn,ignoreEndColumn:ignoreEndColumn,kind:kind}
return x
}
func (x *FoldingRange) Range() *RangePosition {return x.range_}
func (x *FoldingRange) IgnoreStartColumn() bool {return x.ignoreStartColumn}
func (x *FoldingRange) IgnoreEndColumn() bool {return x.ignoreEndColumn}
func (x *FoldingRange) Kind() string {return x.kind}
func (*FoldingRange) Is_HasRangePositions() {}
func (*FoldingRange) Is_BelongsToFile() {}
func (*FoldingRange) ProductPrefix() string {return "FoldingRange"}
func (x *FoldingRange) ProductElements() []any {return []any{x.range_,x.ignoreStartColumn,x.ignoreEndColumn,x.kind}}
func (x *FoldingRange) RangePositions() []*RangePosition { return []*RangePosition{x.range_} }
func (x *FoldingRange) File() *rt.Path { return x.range_.File() }
