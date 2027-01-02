// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/frontends/lsp/ast/utility/DocumentSymbol.scala

package server

import "gobra-direct/viper/rt"

type HasDocumentSymbol interface { Is_HasDocumentSymbol(); GetSymbolChildren() []*DocumentSymbol; GetSymbol() rt.Option[*DocumentSymbol] }

type DocumentSymbol struct {
// The name to show for the symbol
name string
// Extra detail to show alongside symbol (e.g. type)
detail rt.Option[string]
// The range enclosing this symbol (e.g. a function signature and body)
range_ *RangePosition
// The range which should be selected when this symbol is picked (e.g. the name of a function)
selectionRange *RangePosition
// Determines the icon which appears next to a symbol
kind *rt.EnumValue
// Determines how the symbol appears (e.g. strikethrough)
tags []*rt.EnumValue
// Does it import a file? Setting this will cause all of the symbols from
// the imported file to be displayed as children of this symbol. One must ensure
// that there is no circular dependency!
imports rt.Option[*rt.Path]
// What are the sub-symbols
children []*DocumentSymbol
}
func NewDocumentSymbol(name string, detail rt.Option[string], range_ *RangePosition, selectionRange *RangePosition, kind *rt.EnumValue, tags []*rt.EnumValue, imports rt.Option[*rt.Path], children []*DocumentSymbol) *DocumentSymbol {
x := &DocumentSymbol{name:name,detail:detail,range_:range_,selectionRange:selectionRange,kind:kind,tags:tags,imports:imports,children:children}
rt.Require(rt.Equal(range_.File(),selectionRange.File()),func() string{return "Range and selection range must be in the same file"})
    rt.Require(range_.Start().Le(selectionRange.Start()) && selectionRange.End_().Le(range_.End_()),func() string{return "Selection range must be within range"})
return x
}
func (x *DocumentSymbol) Name() string {return x.name}
func (x *DocumentSymbol) Detail() rt.Option[string] {return x.detail}
func (x *DocumentSymbol) Range() *RangePosition {return x.range_}
func (x *DocumentSymbol) SelectionRange() *RangePosition {return x.selectionRange}
func (x *DocumentSymbol) Kind() *rt.EnumValue {return x.kind}
func (x *DocumentSymbol) Tags() []*rt.EnumValue {return x.tags}
func (x *DocumentSymbol) Imports() rt.Option[*rt.Path] {return x.imports}
func (x *DocumentSymbol) Children() []*DocumentSymbol {return x.children}
func (x *DocumentSymbol) SetChildren(v []*DocumentSymbol) {x.children=v}
func (*DocumentSymbol) Is_HasRangePositions() {}
func (*DocumentSymbol) Is_BelongsToFile() {}
func (*DocumentSymbol) ProductPrefix() string {return "DocumentSymbol"}
func (x *DocumentSymbol) ProductElements() []any {return []any{x.name,x.detail,x.range_,x.selectionRange,x.kind,x.tags,x.imports,x.children}}
func (x *DocumentSymbol) RangePositions() []*RangePosition { return rt.Concat([]*RangePosition{x.range_,x.selectionRange},rt.FlatMap(x.children,func(p *DocumentSymbol) []*RangePosition{return p.RangePositions()})) }
func (x *DocumentSymbol) File() *rt.Path { return x.range_.File() }

type SymbolKindT struct {
rt.Enumeration
file *rt.EnumValue
module *rt.EnumValue
namespace *rt.EnumValue
package_ *rt.EnumValue
class *rt.EnumValue
method *rt.EnumValue
property *rt.EnumValue
field *rt.EnumValue
constructor *rt.EnumValue
enum *rt.EnumValue
interface_ *rt.EnumValue
function *rt.EnumValue
variable *rt.EnumValue
constant *rt.EnumValue
string *rt.EnumValue
number *rt.EnumValue
boolean *rt.EnumValue
array *rt.EnumValue
object *rt.EnumValue
key *rt.EnumValue
null *rt.EnumValue
enumMember *rt.EnumValue
struct_ *rt.EnumValue
event *rt.EnumValue
operator *rt.EnumValue
typeParameter *rt.EnumValue
}
var SymbolKind = func() *SymbolKindT {
e := &SymbolKindT{}
e.file = e.NewValueId(1,"File")
e.module = e.NewValueId(2,"Module")
e.namespace = e.NewValueId(3,"Namespace")
e.package_ = e.NewValueId(4,"Package")
e.class = e.NewValueId(5,"Class")
e.method = e.NewValueId(6,"Method")
e.property = e.NewValueId(7,"Property")
e.field = e.NewValueId(8,"Field")
e.constructor = e.NewValueId(9,"Constructor")
e.enum = e.NewValueId(10,"Enum")
e.interface_ = e.NewValueId(11,"Interface")
e.function = e.NewValueId(12,"Function")
e.variable = e.NewValueId(13,"Variable")
e.constant = e.NewValueId(14,"Constant")
e.string = e.NewValueId(15,"String")
e.number = e.NewValueId(16,"Number")
e.boolean = e.NewValueId(17,"Boolean")
e.array = e.NewValueId(18,"Array")
e.object = e.NewValueId(19,"Object")
e.key = e.NewValueId(20,"Key")
e.null = e.NewValueId(21,"Null")
e.enumMember = e.NewValueId(22,"EnumMember")
e.struct_ = e.NewValueId(23,"Struct")
e.event = e.NewValueId(24,"Event")
e.operator = e.NewValueId(25,"Operator")
e.typeParameter = e.NewValueId(26,"TypeParameter")
return e
}()
func (e *SymbolKindT) File() *rt.EnumValue {return e.file}
func (e *SymbolKindT) Module() *rt.EnumValue {return e.module}
func (e *SymbolKindT) Namespace() *rt.EnumValue {return e.namespace}
func (e *SymbolKindT) Package() *rt.EnumValue {return e.package_}
func (e *SymbolKindT) Class() *rt.EnumValue {return e.class}
func (e *SymbolKindT) Method() *rt.EnumValue {return e.method}
func (e *SymbolKindT) Property() *rt.EnumValue {return e.property}
func (e *SymbolKindT) Field() *rt.EnumValue {return e.field}
func (e *SymbolKindT) Constructor() *rt.EnumValue {return e.constructor}
func (e *SymbolKindT) Enum() *rt.EnumValue {return e.enum}
func (e *SymbolKindT) Interface() *rt.EnumValue {return e.interface_}
func (e *SymbolKindT) Function() *rt.EnumValue {return e.function}
func (e *SymbolKindT) Variable() *rt.EnumValue {return e.variable}
func (e *SymbolKindT) Constant() *rt.EnumValue {return e.constant}
func (e *SymbolKindT) String() *rt.EnumValue {return e.string}
func (e *SymbolKindT) Number() *rt.EnumValue {return e.number}
func (e *SymbolKindT) Boolean() *rt.EnumValue {return e.boolean}
func (e *SymbolKindT) Array() *rt.EnumValue {return e.array}
func (e *SymbolKindT) Object() *rt.EnumValue {return e.object}
func (e *SymbolKindT) Key() *rt.EnumValue {return e.key}
func (e *SymbolKindT) Null() *rt.EnumValue {return e.null}
func (e *SymbolKindT) EnumMember() *rt.EnumValue {return e.enumMember}
func (e *SymbolKindT) Struct() *rt.EnumValue {return e.struct_}
func (e *SymbolKindT) Event() *rt.EnumValue {return e.event}
func (e *SymbolKindT) Operator() *rt.EnumValue {return e.operator}
func (e *SymbolKindT) TypeParameter() *rt.EnumValue {return e.typeParameter}

type SymbolTagT struct {
rt.Enumeration
deprecated *rt.EnumValue
}
var SymbolTag = func() *SymbolTagT {
e := &SymbolTagT{}
e.deprecated = e.NewValueId(1,"Deprecated")
return e
}()
func (e *SymbolTagT) Deprecated() *rt.EnumValue {return e.deprecated}
