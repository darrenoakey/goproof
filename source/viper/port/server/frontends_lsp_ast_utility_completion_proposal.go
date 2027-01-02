// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/frontends/lsp/ast/utility/CompletionProposal.scala

package server

import "gobra-direct/viper/rt"

type HasSuggestionScopeRanges interface { Is_HasSuggestionScopeRanges(); GetSuggestionScopeRanges() []*SuggestionScopeRange }

type SuggestionScopeRange struct {
range_ *RangePosition
scope SuggestionScope
bound SelectionBoundTrait
}
func NewSuggestionScopeRange(range_ *RangePosition, scope SuggestionScope) *SuggestionScopeRange {
x := &SuggestionScopeRange{range_:range_,scope:scope}
x.bound = NewSelectionBoundScope(range_)
return x
}
func (x *SuggestionScopeRange) Range() *RangePosition {return x.range_}
func (x *SuggestionScopeRange) Scope() SuggestionScope {return x.scope}
func (*SuggestionScopeRange) Is_HasRangePositions() {}
func (*SuggestionScopeRange) Is_SelectableInBound() {}
func (*SuggestionScopeRange) ProductPrefix() string {return "SuggestionScopeRange"}
func (x *SuggestionScopeRange) ProductElements() []any {return []any{x.range_,x.scope}}
func (x *SuggestionScopeRange) Bound() SelectionBoundTrait { return x.bound }
func (x *SuggestionScopeRange) RangePositions() []*RangePosition { return []*RangePosition{x.range_} }

type HasCompletionProposals interface { Is_HasCompletionProposals(); GetCompletionProposals() []*CompletionProposal }

type CompletionProposal struct {
label string
// Determines the icon which appears next to the label
kind *rt.EnumValue
// Extra detail to show alongside the label (e.g. type)
detail rt.Option[string]
// Extra description to show right aligned in the same row as the label
description rt.Option[string]
// The new text that will be inserted when selected. If none, `label` is used.
newText rt.Option[string]
// If the `newText` is inserted as a plain string or as a snippet.
// See https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/#snippet_syntax
insertTextFormat *rt.EnumValue
// Determines how the label appears (e.g. strikethrough)
tags []*rt.EnumValue
documentationTitle rt.Option[string]
// A human-readable string that represents a doc-comment.
documentation rt.Option[string]
suggestionBound *SuggestionBound
bound SelectionBoundTrait
}
func NewCompletionProposal(label string, kind *rt.EnumValue, detail rt.Option[string], description rt.Option[string], newText rt.Option[string], insertTextFormat *rt.EnumValue, tags []*rt.EnumValue, documentationTitle rt.Option[string], documentation rt.Option[string], suggestionBound *SuggestionBound) *CompletionProposal {
x := &CompletionProposal{label:label,kind:kind,detail:detail,description:description,newText:newText,insertTextFormat:insertTextFormat,tags:tags,documentationTitle:documentationTitle,documentation:documentation,suggestionBound:suggestionBound}
x.bound = suggestionBound.Bound()
return x
}
func (x *CompletionProposal) Label() string {return x.label}
func (x *CompletionProposal) Kind() *rt.EnumValue {return x.kind}
func (x *CompletionProposal) Detail() rt.Option[string] {return x.detail}
func (x *CompletionProposal) Description() rt.Option[string] {return x.description}
func (x *CompletionProposal) NewText() rt.Option[string] {return x.newText}
func (x *CompletionProposal) InsertTextFormat() *rt.EnumValue {return x.insertTextFormat}
func (x *CompletionProposal) Tags() []*rt.EnumValue {return x.tags}
func (x *CompletionProposal) DocumentationTitle() rt.Option[string] {return x.documentationTitle}
func (x *CompletionProposal) Documentation() rt.Option[string] {return x.documentation}
func (x *CompletionProposal) SuggestionBound() *SuggestionBound {return x.suggestionBound}
func (*CompletionProposal) Is_HasRangePositions() {}
func (*CompletionProposal) Is_SuggestableInBound() {}
func (*CompletionProposal) Is_SelectableInBound() {}
func (*CompletionProposal) ProductPrefix() string {return "CompletionProposal"}
func (x *CompletionProposal) ProductElements() []any {return []any{x.label,x.kind,x.detail,x.description,x.newText,x.insertTextFormat,x.tags,x.documentationTitle,x.documentation,x.suggestionBound}}
func (x *CompletionProposal) Bound() SelectionBoundTrait { return x.bound }
func (x *CompletionProposal) RangePositions() []*RangePosition { return x.suggestionBound.RangePositions() }

type InsertTextFormatT struct {
rt.Enumeration
plainText *rt.EnumValue
snippet *rt.EnumValue
}
var InsertTextFormat = func() *InsertTextFormatT {
e := &InsertTextFormatT{}
e.plainText = e.NewValueId(1,"PlainText")
e.snippet = e.NewValueId(2,"Snippet")
return e
}()
func (e *InsertTextFormatT) PlainText() *rt.EnumValue {return e.plainText}
func (e *InsertTextFormatT) Snippet() *rt.EnumValue {return e.snippet}

type CompletionKindT struct {
rt.Enumeration
text *rt.EnumValue
method *rt.EnumValue
function *rt.EnumValue
constructor *rt.EnumValue
field *rt.EnumValue
variable *rt.EnumValue
class *rt.EnumValue
interface_ *rt.EnumValue
module *rt.EnumValue
property *rt.EnumValue
unit *rt.EnumValue
value_ *rt.EnumValue
enum *rt.EnumValue
keyword *rt.EnumValue
snippet *rt.EnumValue
color *rt.EnumValue
file *rt.EnumValue
reference *rt.EnumValue
folder *rt.EnumValue
enumMember *rt.EnumValue
constant *rt.EnumValue
struct_ *rt.EnumValue
event *rt.EnumValue
operator *rt.EnumValue
typeParameter *rt.EnumValue
}
var CompletionKind = func() *CompletionKindT {
e := &CompletionKindT{}
e.text = e.NewValueId(1,"Text")
e.method = e.NewValueId(2,"Method")
e.function = e.NewValueId(3,"Function")
e.constructor = e.NewValueId(4,"Constructor")
e.field = e.NewValueId(5,"Field")
e.variable = e.NewValueId(6,"Variable")
e.class = e.NewValueId(7,"Class")
e.interface_ = e.NewValueId(8,"Interface")
e.module = e.NewValueId(9,"Module")
e.property = e.NewValueId(10,"Property")
e.unit = e.NewValueId(11,"Unit")
e.value_ = e.NewValueId(12,"Value_")
e.enum = e.NewValueId(13,"Enum")
e.keyword = e.NewValueId(14,"Keyword")
e.snippet = e.NewValueId(15,"Snippet")
e.color = e.NewValueId(16,"Color")
e.file = e.NewValueId(17,"File")
e.reference = e.NewValueId(18,"Reference")
e.folder = e.NewValueId(19,"Folder")
e.enumMember = e.NewValueId(20,"EnumMember")
e.constant = e.NewValueId(21,"Constant")
e.struct_ = e.NewValueId(22,"Struct")
e.event = e.NewValueId(23,"Event")
e.operator = e.NewValueId(24,"Operator")
e.typeParameter = e.NewValueId(25,"TypeParameter")
return e
}()
func (e *CompletionKindT) Text() *rt.EnumValue {return e.text}
func (e *CompletionKindT) Method() *rt.EnumValue {return e.method}
func (e *CompletionKindT) Function() *rt.EnumValue {return e.function}
func (e *CompletionKindT) Constructor() *rt.EnumValue {return e.constructor}
func (e *CompletionKindT) Field() *rt.EnumValue {return e.field}
func (e *CompletionKindT) Variable() *rt.EnumValue {return e.variable}
func (e *CompletionKindT) Class() *rt.EnumValue {return e.class}
func (e *CompletionKindT) Interface() *rt.EnumValue {return e.interface_}
func (e *CompletionKindT) Module() *rt.EnumValue {return e.module}
func (e *CompletionKindT) Property() *rt.EnumValue {return e.property}
func (e *CompletionKindT) Unit() *rt.EnumValue {return e.unit}
func (e *CompletionKindT) Value_() *rt.EnumValue {return e.value_}
func (e *CompletionKindT) Enum() *rt.EnumValue {return e.enum}
func (e *CompletionKindT) Keyword() *rt.EnumValue {return e.keyword}
func (e *CompletionKindT) Snippet() *rt.EnumValue {return e.snippet}
func (e *CompletionKindT) Color() *rt.EnumValue {return e.color}
func (e *CompletionKindT) File() *rt.EnumValue {return e.file}
func (e *CompletionKindT) Reference() *rt.EnumValue {return e.reference}
func (e *CompletionKindT) Folder() *rt.EnumValue {return e.folder}
func (e *CompletionKindT) EnumMember() *rt.EnumValue {return e.enumMember}
func (e *CompletionKindT) Constant() *rt.EnumValue {return e.constant}
func (e *CompletionKindT) Struct() *rt.EnumValue {return e.struct_}
func (e *CompletionKindT) Event() *rt.EnumValue {return e.event}
func (e *CompletionKindT) Operator() *rt.EnumValue {return e.operator}
func (e *CompletionKindT) TypeParameter() *rt.EnumValue {return e.typeParameter}

type SuggestionScope interface { Is_SuggestionScope(); IsSubtype(sup SuggestionScope) bool }

type MemberScopeT struct { _ byte }
var MemberScope = &MemberScopeT{}
func (*MemberScopeT) Is_SuggestionScope() {}
func (x *MemberScopeT) IsSubtype(sup SuggestionScope) bool {return rt.Equal(x,sup)}
func (*MemberScopeT) ProductPrefix() string {return "MemberScope"}
func (*MemberScopeT) ProductElements() []any {return nil}

type CallableSignatureScopeT struct { _ byte }
var CallableSignatureScope = &CallableSignatureScopeT{}
func (*CallableSignatureScopeT) Is_SuggestionScope() {}
func (x *CallableSignatureScopeT) IsSubtype(sup SuggestionScope) bool {return rt.Equal(x,sup)}
func (*CallableSignatureScopeT) ProductPrefix() string {return "CallableSignatureScope"}
func (*CallableSignatureScopeT) ProductElements() []any {return nil}

type DomainScopeT struct { _ byte }
var DomainScope = &DomainScopeT{}
func (*DomainScopeT) Is_SuggestionScope() {}
func (x *DomainScopeT) IsSubtype(sup SuggestionScope) bool {return rt.Equal(x,sup)}
func (*DomainScopeT) ProductPrefix() string {return "DomainScope"}
func (*DomainScopeT) ProductElements() []any {return nil}

type StatementScopeT struct { _ byte }
var StatementScope = &StatementScopeT{}
func (*StatementScopeT) Is_SuggestionScope() {}
func (x *StatementScopeT) IsSubtype(sup SuggestionScope) bool {return rt.Equal(x,sup)}
func (*StatementScopeT) ProductPrefix() string {return "StatementScope"}
func (*StatementScopeT) ProductElements() []any {return nil}

type ExpressionScopeT struct { _ byte }
var ExpressionScope = &ExpressionScopeT{}
func (*ExpressionScopeT) Is_SuggestionScope() {}
func (x *ExpressionScopeT) IsSubtype(sup SuggestionScope) bool {return rt.Equal(x,sup)}
func (*ExpressionScopeT) ProductPrefix() string {return "ExpressionScope"}
func (*ExpressionScopeT) ProductElements() []any {return nil}

type LabelScopeT struct { _ byte }
var LabelScope = &LabelScopeT{}
func (*LabelScopeT) Is_SuggestionScope() {}
func (x *LabelScopeT) IsSubtype(sup SuggestionScope) bool {return rt.Equal(x,sup)}
func (*LabelScopeT) ProductPrefix() string {return "LabelScope"}
func (*LabelScopeT) ProductElements() []any {return nil}

type TypeScopeT struct { _ byte }
var TypeScope = &TypeScopeT{}
func (*TypeScopeT) Is_SuggestionScope() {}
func (x *TypeScopeT) IsSubtype(sup SuggestionScope) bool {return rt.Equal(x,sup)}
func (*TypeScopeT) ProductPrefix() string {return "TypeScope"}
func (*TypeScopeT) ProductElements() []any {return nil}

type SuggestionBound struct {
range_ rt.Option[*RangePosition]
// The type of scope within which this suggestion can appear.
scope rt.Map[SuggestionScope, int8]
// If one of the characters in this list appears **before** the identifier being
// typed. The this will be shown, regardless of the scope above.
// For field names this is `Seq('.')`, for types this is `Seq(':')`.
starting rt.Option[rt.Map[rune, int8]]
bound SelectionBoundTrait
}
func NewSuggestionBound(range_ rt.Option[*RangePosition], scope rt.Map[SuggestionScope, int8], starting rt.Option[rt.Map[rune, int8]]) *SuggestionBound {
x := &SuggestionBound{range_:range_,scope:scope,starting:starting}
if r,ok:=range_.Unpack();ok {x.bound=NewSelectionBoundScope(r)} else {x.bound=SelectionBound}
return x
}
func (x *SuggestionBound) Range() rt.Option[*RangePosition] {return x.range_}
func (x *SuggestionBound) Scope() rt.Map[SuggestionScope, int8] {return x.scope}
func (x *SuggestionBound) Starting() rt.Option[rt.Map[rune, int8]] {return x.starting}
func (*SuggestionBound) Is_SelectableInBound() {}
func (*SuggestionBound) Is_HasRangePositions() {}
func (*SuggestionBound) ProductPrefix() string {return "SuggestionBound"}
func (x *SuggestionBound) ProductElements() []any {return []any{x.range_,x.scope,x.starting}}
func (x *SuggestionBound) Bound() SelectionBoundTrait { return x.bound }
func (x *SuggestionBound) RangePositions() []*RangePosition { if r,ok:=x.range_.Unpack();ok{return []*RangePosition{r}};return nil }
