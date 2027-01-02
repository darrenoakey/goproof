// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/frontends/lsp/ast/utility/ReferenceTo.scala

package server

import "gobra-direct/viper/rt"

type HasReferenceTos interface { Is_HasReferenceTos(); GetReferenceTos() []*ReferenceTo }

type ReferenceTo struct {
// The definition referred to
to *RangePosition
// The reference
from *RangePosition
}
func NewReferenceTo(to *RangePosition, from *RangePosition) *ReferenceTo {
x := &ReferenceTo{to:to,from:from}
return x
}
func (x *ReferenceTo) To() *RangePosition {return x.to}
func (x *ReferenceTo) From() *RangePosition {return x.from}
func (*ReferenceTo) Is_HasRangePositions() {}
func (*ReferenceTo) Is_BelongsToFile() {}
func (*ReferenceTo) ProductPrefix() string {return "ReferenceTo"}
func (x *ReferenceTo) ProductElements() []any {return []any{x.to,x.from}}
func (x *ReferenceTo) File() *rt.Path { return x.to.File() }
func (x *ReferenceTo) RangePositions() []*RangePosition { return []*RangePosition{x.to,x.from} }
