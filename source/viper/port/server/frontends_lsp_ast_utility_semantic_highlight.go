// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/frontends/lsp/ast/utility/SemanticHighlight.scala

package server

import "gobra-direct/viper/rt"

// A trait for PAst nodes which should be given semantic (dynamic) highlighting in the IDE.
type HasSemanticHighlights interface { Is_HasSemanticHighlights(); GetSemanticHighlights() []*SemanticHighlight }

type SemanticHighlight struct {
pos *RangePosition
tokenType *rt.EnumValue
tokenModifier []*rt.EnumValue
}
func NewSemanticHighlight(pos *RangePosition, tokenType *rt.EnumValue, tokenModifier []*rt.EnumValue) *SemanticHighlight {
x := &SemanticHighlight{pos:pos,tokenType:tokenType,tokenModifier:tokenModifier}
return x
}
func (x *SemanticHighlight) Pos() *RangePosition {return x.pos}
func (x *SemanticHighlight) TokenType() *rt.EnumValue {return x.tokenType}
func (x *SemanticHighlight) TokenModifier() []*rt.EnumValue {return x.tokenModifier}
func (*SemanticHighlight) Is_HasRangePositions() {}
func (*SemanticHighlight) Is_BelongsToFile() {}
func (*SemanticHighlight) ProductPrefix() string {return "SemanticHighlight"}
func (x *SemanticHighlight) ProductElements() []any {return []any{x.pos,x.tokenType,x.tokenModifier}}
func (x *SemanticHighlight) RangePositions() []*RangePosition { return []*RangePosition{x.pos} }
func (x *SemanticHighlight) File() *rt.Path { return x.pos.File() }

// Recommended values can be found [here](https://code.visualstudio.com/api/language-extensions/semantic-highlight-guide#standard-token-types-and-modifiers),
// additional values (`Constant` onward) are defined in `viper-ide/package.json`.
type TokenTypeT struct {
rt.Enumeration
namespace *rt.EnumValue
type_ *rt.EnumValue
class *rt.EnumValue
enum *rt.EnumValue
interface_ *rt.EnumValue
struct_ *rt.EnumValue
typeParameter *rt.EnumValue
parameter *rt.EnumValue
variable *rt.EnumValue
property *rt.EnumValue
enumMember *rt.EnumValue
event *rt.EnumValue
function *rt.EnumValue
method *rt.EnumValue
macro *rt.EnumValue
keyword *rt.EnumValue
modifier *rt.EnumValue
comment *rt.EnumValue
string *rt.EnumValue
number *rt.EnumValue
regexp *rt.EnumValue
operator *rt.EnumValue
decorator *rt.EnumValue
constant *rt.EnumValue
}
var TokenType = func() *TokenTypeT {
e := &TokenTypeT{}
e.namespace = e.NewValueId(0,"Namespace")
e.type_ = e.NewValueId(1,"Type")
e.class = e.NewValueId(2,"Class")
e.enum = e.NewValueId(3,"Enum")
e.interface_ = e.NewValueId(4,"Interface")
e.struct_ = e.NewValueId(5,"Struct")
e.typeParameter = e.NewValueId(6,"TypeParameter")
e.parameter = e.NewValueId(7,"Parameter")
e.variable = e.NewValueId(8,"Variable")
e.property = e.NewValueId(9,"Property")
e.enumMember = e.NewValueId(10,"EnumMember")
e.event = e.NewValueId(11,"Event")
e.function = e.NewValueId(12,"Function")
e.method = e.NewValueId(13,"Method")
e.macro = e.NewValueId(14,"Macro")
e.keyword = e.NewValueId(15,"Keyword")
e.modifier = e.NewValueId(16,"Modifier")
e.comment = e.NewValueId(17,"Comment")
e.string = e.NewValueId(18,"String")
e.number = e.NewValueId(19,"Number")
e.regexp = e.NewValueId(20,"Regexp")
e.operator = e.NewValueId(21,"Operator")
e.decorator = e.NewValueId(22,"Decorator")
e.constant = e.NewValueId(23,"Constant")
return e
}()
func (e *TokenTypeT) Namespace() *rt.EnumValue {return e.namespace}
func (e *TokenTypeT) Type() *rt.EnumValue {return e.type_}
func (e *TokenTypeT) Class() *rt.EnumValue {return e.class}
func (e *TokenTypeT) Enum() *rt.EnumValue {return e.enum}
func (e *TokenTypeT) Interface() *rt.EnumValue {return e.interface_}
func (e *TokenTypeT) Struct() *rt.EnumValue {return e.struct_}
func (e *TokenTypeT) TypeParameter() *rt.EnumValue {return e.typeParameter}
func (e *TokenTypeT) Parameter() *rt.EnumValue {return e.parameter}
func (e *TokenTypeT) Variable() *rt.EnumValue {return e.variable}
func (e *TokenTypeT) Property() *rt.EnumValue {return e.property}
func (e *TokenTypeT) EnumMember() *rt.EnumValue {return e.enumMember}
func (e *TokenTypeT) Event() *rt.EnumValue {return e.event}
func (e *TokenTypeT) Function() *rt.EnumValue {return e.function}
func (e *TokenTypeT) Method() *rt.EnumValue {return e.method}
func (e *TokenTypeT) Macro() *rt.EnumValue {return e.macro}
func (e *TokenTypeT) Keyword() *rt.EnumValue {return e.keyword}
func (e *TokenTypeT) Modifier() *rt.EnumValue {return e.modifier}
func (e *TokenTypeT) Comment() *rt.EnumValue {return e.comment}
func (e *TokenTypeT) String() *rt.EnumValue {return e.string}
func (e *TokenTypeT) Number() *rt.EnumValue {return e.number}
func (e *TokenTypeT) Regexp() *rt.EnumValue {return e.regexp}
func (e *TokenTypeT) Operator() *rt.EnumValue {return e.operator}
func (e *TokenTypeT) Decorator() *rt.EnumValue {return e.decorator}
func (e *TokenTypeT) Constant() *rt.EnumValue {return e.constant}

// Recommended values can be found [here](https://code.visualstudio.com/api/language-extensions/semantic-highlight-guide#standard-token-types-and-modifiers),
// additional values (`ControlFlow` onward) are defined in `viper-ide/package.json`.
type TokenModifierT struct {
rt.Enumeration
declaration *rt.EnumValue
definition *rt.EnumValue
readonly *rt.EnumValue
static *rt.EnumValue
deprecated *rt.EnumValue
abstract *rt.EnumValue
async *rt.EnumValue
modification *rt.EnumValue
documentation *rt.EnumValue
defaultLibrary *rt.EnumValue
controlFlow *rt.EnumValue
}
var TokenModifier = func() *TokenModifierT {
e := &TokenModifierT{}
e.declaration = e.NewValueId(0,"Declaration")
e.definition = e.NewValueId(1,"Definition")
e.readonly = e.NewValueId(2,"Readonly")
e.static = e.NewValueId(3,"Static")
e.deprecated = e.NewValueId(4,"Deprecated")
e.abstract = e.NewValueId(5,"Abstract")
e.async = e.NewValueId(6,"Async")
e.modification = e.NewValueId(7,"Modification")
e.documentation = e.NewValueId(8,"Documentation")
e.defaultLibrary = e.NewValueId(9,"DefaultLibrary")
e.controlFlow = e.NewValueId(10,"ControlFlow")
return e
}()
func (e *TokenModifierT) Declaration() *rt.EnumValue {return e.declaration}
func (e *TokenModifierT) Definition() *rt.EnumValue {return e.definition}
func (e *TokenModifierT) Readonly() *rt.EnumValue {return e.readonly}
func (e *TokenModifierT) Static() *rt.EnumValue {return e.static}
func (e *TokenModifierT) Deprecated() *rt.EnumValue {return e.deprecated}
func (e *TokenModifierT) Abstract() *rt.EnumValue {return e.abstract}
func (e *TokenModifierT) Async() *rt.EnumValue {return e.async}
func (e *TokenModifierT) Modification() *rt.EnumValue {return e.modification}
func (e *TokenModifierT) Documentation() *rt.EnumValue {return e.documentation}
func (e *TokenModifierT) DefaultLibrary() *rt.EnumValue {return e.defaultLibrary}
func (e *TokenModifierT) ControlFlow() *rt.EnumValue {return e.controlFlow}
