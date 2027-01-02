// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/frontends/lsp/ast/utility/SignatureHelp.scala

package server

import "gobra-direct/viper/rt"

type HasSignatureHelps interface { Is_HasSignatureHelps(); GetSignatureHelps() []*SignatureHelp_SignatureHelp }

type SignatureHelp_SignatureHelp struct {
// This sequence is concatenated to form the help which is
// This sequence is concatenated to form the help which is
// displayed when typing a call to the signature.
help []*SignatureHelpPart
// The documentation that is displayed under the signature help.
documentation rt.Option[string]
// Where this signature help is displayed. A `SelectionBoundKeywordTrait`
// or above is highly recommended.
bound SelectionBoundTrait
}
func NewSignatureHelp_SignatureHelp(help []*SignatureHelpPart, documentation rt.Option[string], bound SelectionBoundTrait) *SignatureHelp_SignatureHelp {
x := &SignatureHelp_SignatureHelp{help:help,documentation:documentation,bound:bound}
return x
}
func (x *SignatureHelp_SignatureHelp) Help() []*SignatureHelpPart {return x.help}
func (x *SignatureHelp_SignatureHelp) Documentation() rt.Option[string] {return x.documentation}
func (x *SignatureHelp_SignatureHelp) Bound() SelectionBoundTrait {return x.bound}
func (*SignatureHelp_SignatureHelp) Is_HasRangePositions() {}
func (*SignatureHelp_SignatureHelp) Is_SelectableInBound() {}
func (*SignatureHelp_SignatureHelp) ProductPrefix() string {return "SignatureHelp"}
func (x *SignatureHelp_SignatureHelp) ProductElements() []any {return []any{x.help,x.documentation,x.bound}}
func (x *SignatureHelp_SignatureHelp) RangePositions() []*RangePosition { return x.bound.RangePositions() }

type SignatureHelpPart struct {
// If this should be highlighted as an argument. The index of the
// argument is calculated as the sum of all prior `SignatureHelp.help`s
// which have `isArgument` set.
isArgument bool
// The text fragment to display, the concatenation of all of theses forms
// the overall signature help displayed.
text string
// The documentation displayed when this argument is active. Used only
// when `isArgument` is true.
documentation rt.Option[string]
}
func NewSignatureHelpPart(isArgument bool, text string, documentation rt.Option[string]) *SignatureHelpPart {
x := &SignatureHelpPart{isArgument:isArgument,text:text,documentation:documentation}
return x
}
func (x *SignatureHelpPart) IsArgument() bool {return x.isArgument}
func (x *SignatureHelpPart) Text() string {return x.text}
func (x *SignatureHelpPart) Documentation() rt.Option[string] {return x.documentation}
func (*SignatureHelpPart) ProductPrefix() string {return "SignatureHelpPart"}
func (x *SignatureHelpPart) ProductElements() []any {return []any{x.isArgument,x.text,x.documentation}}
