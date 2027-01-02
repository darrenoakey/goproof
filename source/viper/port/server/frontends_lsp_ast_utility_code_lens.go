// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/frontends/lsp/ast/utility/CodeLens.scala

package server

import "gobra-direct/viper/rt"

type HasCodeLens interface { Is_HasCodeLens(); GetCodeLens() []*CodeLens }

type CodeLens struct {
// The range in which this code lens is valid. Should only span a single line.
range_ *RangePosition
// The command this code lens represents.
command string
}
func NewCodeLens(range_ *RangePosition, command string) *CodeLens {
x := &CodeLens{range_:range_,command:command}
return x
}
func (x *CodeLens) Range() *RangePosition {return x.range_}
func (x *CodeLens) Command() string {return x.command}
func (*CodeLens) Is_HasRangePositions() {}
func (*CodeLens) Is_BelongsToFile() {}
func (*CodeLens) ProductPrefix() string {return "CodeLens"}
func (x *CodeLens) ProductElements() []any {return []any{x.range_,x.command}}
func (x *CodeLens) RangePositions() []*RangePosition { return []*RangePosition{x.range_} }
func (x *CodeLens) File() *rt.Path { return x.range_.File() }
