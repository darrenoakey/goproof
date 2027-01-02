// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/resources/PropertyExpressions.scala

package silicon

import (
	"math/big"

	"gobra-direct/viper/rt"
)

type Kind interface {
	Is_Kind()
}

// A kind that is allowed to occur in an <code>Equals</code> expression.
type EquatableKind interface {
	Kind
	Is_EquatableKind()
}

// A kind that is allowed to occur in an <code>IfThenElse</code> or <code>CheckThenElse</code> expression.
// TODO: This trait is needed, since it is currently not possible to build a term that puts
// arguments into a terms.Ite expression, since arguments are lists.
type IteUsableKind interface {
	Kind
	Is_IteUsableKind()
}

type KindsT struct{ _ byte }

var Kinds = &KindsT{}

type Boolean interface {
	EquatableKind
	IteUsableKind
	Is_Boolean()
}
type Argument interface {
	EquatableKind
	Is_Argument()
}
type Value interface {
	EquatableKind
	IteUsableKind
	Is_Value()
}
type Permission interface {
	EquatableKind
	IteUsableKind
	Is_Permission()
}
type PropertyChunk interface {
	Kind
	Is_PropertyChunk()
}

type PropertyExpression[K Kind] interface {
	Is_PropertyExpression()
}

type IfThenElse[K IteUsableKind] struct {
	condition PropertyExpression[Boolean]
	thenDo    PropertyExpression[K]
	otherwise PropertyExpression[K]
}

func NewIfThenElse[K IteUsableKind](condition PropertyExpression[Boolean], thenDo PropertyExpression[K], otherwise PropertyExpression[K]) *IfThenElse[K] {
 sourcePropertyNativeExpression(condition);sourcePropertyNativeExpression(thenDo);sourcePropertyNativeExpression(otherwise)
	return &IfThenElse[K]{condition, thenDo, otherwise}
}
func (*IfThenElse[K]) Is_PropertyExpression()                   {}
func (*IfThenElse[K]) Is_IfThenElse()                           {}
func (x *IfThenElse[K]) Condition() PropertyExpression[Boolean] { return x.condition }
func (x *IfThenElse[K]) ThenDo() PropertyExpression[K]          { return x.thenDo }
func (x *IfThenElse[K]) Otherwise() PropertyExpression[K]       { return x.otherwise }
func (x *IfThenElse[K]) ThenDoRaw() any                         { return x.thenDo }
func (x *IfThenElse[K]) OtherwiseRaw() any                      { return x.otherwise }
func (*IfThenElse[K]) ProductPrefix() string                    { return "IfThenElse" }
func (x *IfThenElse[K]) ProductElements() []any {
	return []any{x.condition, x.thenDo, x.otherwise}
}

type Check[K IteUsableKind] struct {
	condition PropertyExpression[Boolean]
	thenDo    PropertyExpression[K]
	otherwise PropertyExpression[K]
 sourceOperator *sourcePropertyOperatorOwner
}

func NewCheck[K IteUsableKind](condition PropertyExpression[Boolean], thenDo PropertyExpression[K], otherwise PropertyExpression[K]) *Check[K] {
	sourcePropertyNativeExpression(condition);sourcePropertyNativeExpression(thenDo);sourcePropertyNativeExpression(otherwise);return &Check[K]{condition:condition,thenDo:thenDo,otherwise:otherwise}
}
func (*Check[K]) Is_PropertyExpression()                   {}
func (*Check[K]) Is_Check()                                {}
func (x *Check[K]) Condition() PropertyExpression[Boolean] { sourcePropertyOperatorNative(x.sourceOperator);return x.condition }
func (x *Check[K]) ThenDo() PropertyExpression[K]          { sourcePropertyOperatorNative(x.sourceOperator);return x.thenDo }
func (x *Check[K]) Otherwise() PropertyExpression[K]       { sourcePropertyOperatorNative(x.sourceOperator);return x.otherwise }
func (x *Check[K]) ThenDoRaw() any                         { sourcePropertyOperatorNative(x.sourceOperator);return x.thenDo }
func (x *Check[K]) OtherwiseRaw() any                      { sourcePropertyOperatorNative(x.sourceOperator);return x.otherwise }
func (x *Check[K]) ProductPrefix() string { sourcePropertyOperatorNative(x.sourceOperator);return "Check" }
func (x *Check[K]) ProductElements() []any {
 sourcePropertyOperatorNative(x.sourceOperator)
	return []any{x.condition, x.thenDo, x.otherwise}
}

// ForEach c1, ..., cn iterates over all n-tuples of <b>distinct</b> chunks with the same chunk id.
// @param chunkVariables a non-empty sequence of chunk variables without duplicates
// @param body an expression
type ForEach struct {
	chunkVariables []*ChunkVariable
	body           PropertyExpression[Boolean]
 sourceForEach *sourcePropertyForEachOwner
}

func NewForEach(chunkVariables []*ChunkVariable, body PropertyExpression[Boolean]) *ForEach {
 for _,chunk:=range chunkVariables{sourcePropertyNativeExpression(chunk)};sourcePropertyNativeExpression(body)
	rt.Require(len(chunkVariables) != 0, func() string { return "Cannot quantify over no variable." })
	rt.Require(distinctChunkVariables(chunkVariables) == len(chunkVariables), func() string {
		return "Cannot quantify over non-distinct variables."
	})
	return &ForEach{chunkVariables:chunkVariables,body:body}
}
func (*ForEach) Is_PropertyExpression()              {}
func (x *ForEach) ChunkVariables() []*ChunkVariable {sourcePropertyForEachNative(x);return x.chunkVariables}
func (x *ForEach) Body() PropertyExpression[Boolean] {sourcePropertyForEachNative(x);return x.body}
func (x *ForEach) ProductPrefix() string {sourcePropertyForEachNative(x);return "ForEach"}
func (x *ForEach) ProductElements() []any {
 sourcePropertyForEachNative(x)
	return []any{x.chunkVariables, x.body}
}

// distinctChunkVariables returns the number of distinct elements of xs (upstream: xs.distinct.size).
func distinctChunkVariables(xs []*ChunkVariable) int {
	seen := rt.EmptySet[*ChunkVariable]()
	for _, x := range xs {
		seen = seen.Plus(x)
	}
	return seen.Len()
}

type PropertyEquals[K EquatableKind] struct {
	left  PropertyExpression[K]
	right PropertyExpression[K]
 sourceOperator *sourcePropertyOperatorOwner
}

func NewPropertyEquals[K EquatableKind](left PropertyExpression[K], right PropertyExpression[K]) *PropertyEquals[K] {
	sourcePropertyNativeExpression(left);sourcePropertyNativeExpression(right);return &PropertyEquals[K]{left:left,right:right}
}
func (*PropertyEquals[K]) Is_PropertyExpression()         {}
func (*PropertyEquals[K]) Is_PropertyEquals()             {}
func (x *PropertyEquals[K]) Left() PropertyExpression[K]  { sourcePropertyOperatorNative(x.sourceOperator);return x.left }
func (x *PropertyEquals[K]) Right() PropertyExpression[K] { sourcePropertyOperatorNative(x.sourceOperator);return x.right }
func (x *PropertyEquals[K]) LeftRaw() any                 { sourcePropertyOperatorNative(x.sourceOperator);return x.left }
func (x *PropertyEquals[K]) RightRaw() any                { sourcePropertyOperatorNative(x.sourceOperator);return x.right }
func (x *PropertyEquals[K]) ProductPrefix() string { sourcePropertyOperatorNative(x.sourceOperator);return "Equals" }
func (x *PropertyEquals[K]) ProductElements() []any {
 sourcePropertyOperatorNative(x.sourceOperator)
	return []any{x.left, x.right}
}

type GreaterThan struct {
	left  PropertyExpression[Permission]
	right PropertyExpression[Permission]
 sourceOperator *sourcePropertyOperatorOwner
}

func NewGreaterThan(left PropertyExpression[Permission], right PropertyExpression[Permission]) *GreaterThan {
	sourcePropertyNativeExpression(left);sourcePropertyNativeExpression(right);return &GreaterThan{left:left,right:right}
}
func (*GreaterThan) Is_PropertyExpression()                  {}
func (x *GreaterThan) Left() PropertyExpression[Permission]  { sourcePropertyOperatorNative(x.sourceOperator);return x.left }
func (x *GreaterThan) Right() PropertyExpression[Permission] { sourcePropertyOperatorNative(x.sourceOperator);return x.right }
func (x *GreaterThan) ProductPrefix() string { sourcePropertyOperatorNative(x.sourceOperator);return "GreaterThan" }
func (x *GreaterThan) ProductElements() []any {
 sourcePropertyOperatorNative(x.sourceOperator)
	return []any{x.left, x.right}
}

type GreaterThanEquals struct {
	left  PropertyExpression[Permission]
	right PropertyExpression[Permission]
}

func NewGreaterThanEquals(left PropertyExpression[Permission], right PropertyExpression[Permission]) *GreaterThanEquals {
 sourcePropertyNativeExpression(left);sourcePropertyNativeExpression(right)
	return &GreaterThanEquals{left, right}
}
func (*GreaterThanEquals) Is_PropertyExpression()                  {}
func (x *GreaterThanEquals) Left() PropertyExpression[Permission]  { return x.left }
func (x *GreaterThanEquals) Right() PropertyExpression[Permission] { return x.right }
func (*GreaterThanEquals) ProductPrefix() string                   { return "GreaterThanEquals" }
func (x *GreaterThanEquals) ProductElements() []any {
	return []any{x.left, x.right}
}

type LessThan struct {
	left  PropertyExpression[Permission]
	right PropertyExpression[Permission]
}

func NewLessThan(left PropertyExpression[Permission], right PropertyExpression[Permission]) *LessThan {
 sourcePropertyNativeExpression(left);sourcePropertyNativeExpression(right)
	return &LessThan{left, right}
}
func (*LessThan) Is_PropertyExpression()                  {}
func (x *LessThan) Left() PropertyExpression[Permission]  { return x.left }
func (x *LessThan) Right() PropertyExpression[Permission] { return x.right }
func (*LessThan) ProductPrefix() string                   { return "LessThan" }
func (x *LessThan) ProductElements() []any {
	return []any{x.left, x.right}
}

type LessThanEquals struct {
	left  PropertyExpression[Permission]
	right PropertyExpression[Permission]
}

func NewLessThanEquals(left PropertyExpression[Permission], right PropertyExpression[Permission]) *LessThanEquals {
 sourcePropertyNativeExpression(left);sourcePropertyNativeExpression(right)
	return &LessThanEquals{left, right}
}
func (*LessThanEquals) Is_PropertyExpression()                  {}
func (x *LessThanEquals) Left() PropertyExpression[Permission]  { return x.left }
func (x *LessThanEquals) Right() PropertyExpression[Permission] { return x.right }
func (*LessThanEquals) ProductPrefix() string                   { return "LessThanEquals" }
func (x *LessThanEquals) ProductElements() []any {
	return []any{x.left, x.right}
}

type PropertyNot struct {
	argument PropertyExpression[Boolean]
 sourceOperator *sourcePropertyOperatorOwner
}

func NewPropertyNot(argument PropertyExpression[Boolean]) *PropertyNot {
	sourcePropertyNativeExpression(argument);return &PropertyNot{argument:argument}
}
func (*PropertyNot) Is_PropertyExpression()                  {}
func (x *PropertyNot) Argument() PropertyExpression[Boolean] { sourcePropertyOperatorNative(x.sourceOperator);return x.argument }
func (x *PropertyNot) ProductPrefix() string { sourcePropertyOperatorNative(x.sourceOperator);return "Not" }
func (x *PropertyNot) ProductElements() []any {
 sourcePropertyOperatorNative(x.sourceOperator)
	return []any{x.argument}
}

type PropertyAnd struct {
	left  PropertyExpression[Boolean]
	right PropertyExpression[Boolean]
 sourceOperator *sourcePropertyOperatorOwner
}

func NewPropertyAnd(left PropertyExpression[Boolean], right PropertyExpression[Boolean]) *PropertyAnd {
	sourcePropertyNativeExpression(left);sourcePropertyNativeExpression(right);return &PropertyAnd{left:left,right:right}
}
func (*PropertyAnd) Is_PropertyExpression()               {}
func (x *PropertyAnd) Left() PropertyExpression[Boolean]  { sourcePropertyOperatorNative(x.sourceOperator);return x.left }
func (x *PropertyAnd) Right() PropertyExpression[Boolean] { sourcePropertyOperatorNative(x.sourceOperator);return x.right }
func (x *PropertyAnd) ProductPrefix() string { sourcePropertyOperatorNative(x.sourceOperator);return "And" }
func (x *PropertyAnd) ProductElements() []any {
 sourcePropertyOperatorNative(x.sourceOperator)
	return []any{x.left, x.right}
}

type PropertyOr struct {
	left  PropertyExpression[Boolean]
	right PropertyExpression[Boolean]
}

func NewPropertyOr(left PropertyExpression[Boolean], right PropertyExpression[Boolean]) *PropertyOr {
 sourcePropertyNativeExpression(left);sourcePropertyNativeExpression(right)
	return &PropertyOr{left, right}
}
func (*PropertyOr) Is_PropertyExpression()               {}
func (x *PropertyOr) Left() PropertyExpression[Boolean]  { return x.left }
func (x *PropertyOr) Right() PropertyExpression[Boolean] { return x.right }
func (*PropertyOr) ProductPrefix() string                { return "Or" }
func (x *PropertyOr) ProductElements() []any {
	return []any{x.left, x.right}
}

type PropertyImplies struct {
	left  PropertyExpression[Boolean]
	right PropertyExpression[Boolean]
}

func NewPropertyImplies(left PropertyExpression[Boolean], right PropertyExpression[Boolean]) *PropertyImplies {
 sourcePropertyNativeExpression(left);sourcePropertyNativeExpression(right)
	return &PropertyImplies{left, right}
}
func (*PropertyImplies) Is_PropertyExpression()               {}
func (x *PropertyImplies) Left() PropertyExpression[Boolean]  { return x.left }
func (x *PropertyImplies) Right() PropertyExpression[Boolean] { return x.right }
func (*PropertyImplies) ProductPrefix() string                { return "Implies" }
func (x *PropertyImplies) ProductElements() []any {
	return []any{x.left, x.right}
}

type PropertyPlus struct {
	left  PropertyExpression[Permission]
	right PropertyExpression[Permission]
 sourceOperator *sourcePropertyOperatorOwner
}

func NewPropertyPlus(left PropertyExpression[Permission], right PropertyExpression[Permission]) *PropertyPlus {
	sourcePropertyNativeExpression(left);sourcePropertyNativeExpression(right);return &PropertyPlus{left:left,right:right}
}
func (*PropertyPlus) Is_PropertyExpression()                  {}
func (x *PropertyPlus) Left() PropertyExpression[Permission]  { sourcePropertyOperatorNative(x.sourceOperator);return x.left }
func (x *PropertyPlus) Right() PropertyExpression[Permission] { sourcePropertyOperatorNative(x.sourceOperator);return x.right }
func (x *PropertyPlus) ProductPrefix() string { sourcePropertyOperatorNative(x.sourceOperator);return "Plus" }
func (x *PropertyPlus) ProductElements() []any {
 sourcePropertyOperatorNative(x.sourceOperator)
	return []any{x.left, x.right}
}

type PropertyMinus struct {
	left  PropertyExpression[Permission]
	right PropertyExpression[Permission]
}

func NewPropertyMinus(left PropertyExpression[Permission], right PropertyExpression[Permission]) *PropertyMinus {
 sourcePropertyNativeExpression(left);sourcePropertyNativeExpression(right)
	return &PropertyMinus{left, right}
}
func (*PropertyMinus) Is_PropertyExpression()                  {}
func (x *PropertyMinus) Left() PropertyExpression[Permission]  { return x.left }
func (x *PropertyMinus) Right() PropertyExpression[Permission] { return x.right }
func (*PropertyMinus) ProductPrefix() string                   { return "Minus" }
func (x *PropertyMinus) ProductElements() []any {
	return []any{x.left, x.right}
}

type PropertyTimes struct {
	left  PropertyExpression[Permission]
	right PropertyExpression[Permission]
}

func NewPropertyTimes(left PropertyExpression[Permission], right PropertyExpression[Permission]) *PropertyTimes {
 sourcePropertyNativeExpression(left);sourcePropertyNativeExpression(right)
	return &PropertyTimes{left, right}
}
func (*PropertyTimes) Is_PropertyExpression()                  {}
func (x *PropertyTimes) Left() PropertyExpression[Permission]  { return x.left }
func (x *PropertyTimes) Right() PropertyExpression[Permission] { return x.right }
func (*PropertyTimes) ProductPrefix() string                   { return "Times" }
func (x *PropertyTimes) ProductElements() []any {
	return []any{x.left, x.right}
}

type PropertyDiv struct {
	left  PropertyExpression[Permission]
	right PropertyExpression[Permission]
}

func NewPropertyDiv(left PropertyExpression[Permission], right PropertyExpression[Permission]) *PropertyDiv {
 sourcePropertyNativeExpression(left);sourcePropertyNativeExpression(right)
	return &PropertyDiv{left, right}
}
func (*PropertyDiv) Is_PropertyExpression()                  {}
func (x *PropertyDiv) Left() PropertyExpression[Permission]  { return x.left }
func (x *PropertyDiv) Right() PropertyExpression[Permission] { return x.right }
func (*PropertyDiv) ProductPrefix() string                   { return "Div" }
func (x *PropertyDiv) ProductElements() []any {
	return []any{x.left, x.right}
}

// sealed abstract class BooleanLiteral extends PropertyExpression[kinds.Boolean]
type PropertyBooleanLiteral interface {
	PropertyExpression[Boolean]
	Is_PropertyBooleanLiteral()
}

type True struct{ _ byte;sourcePlaceholder *sourcePropertyPlaceholderOwner }

func NewTrue() *True { return &True{} }

func (*True) Is_PropertyExpression()     {}
func (*True) Is_PropertyBooleanLiteral() {}
func (x *True) ProductPrefix() string {sourcePropertyPlaceholderNative(x.sourcePlaceholder);return "True"}
func (x *True) ProductElements() []any {sourcePropertyPlaceholderNative(x.sourcePlaceholder);return nil}

type False struct{ _ byte }

func NewFalse() *False { return &False{} }

func (*False) Is_PropertyExpression()     {}
func (*False) Is_PropertyBooleanLiteral() {}
func (*False) ProductPrefix() string      { return "False" }
func (*False) ProductElements() []any     { return nil }

type PermissionLiteral struct {
	numerator   *big.Int
	denominator *big.Int
 sourcePermissionLiteral *sourcePropertyPermissionLiteralOwner
}

func NewPermissionLiteral(numerator *big.Int, denominator *big.Int) *PermissionLiteral {
	return &PermissionLiteral{numerator:numerator,denominator:denominator}
}
func (*PermissionLiteral) Is_PropertyExpression()  {}
func (x *PermissionLiteral) Numerator() *big.Int {sourcePropertyPermissionLiteralNative(x);return x.numerator}
func (x *PermissionLiteral) Denominator() *big.Int {sourcePropertyPermissionLiteralNative(x);return x.denominator}
func (x *PermissionLiteral) ProductPrefix() string {sourcePropertyPermissionLiteralNative(x);return "PermissionLiteral"}
func (x *PermissionLiteral) ProductElements() []any {
 sourcePropertyPermissionLiteralNative(x)
	return []any{x.numerator, x.denominator}
}

type ChunkPlaceholder interface {
	PropertyExpression[PropertyChunk]
	Is_ChunkPlaceholder()
	Name() string
}

type ChunkVariable struct {
	name string
 sourcePlaceholder *sourcePropertyPlaceholderOwner
}

func NewChunkVariable(name string) *ChunkVariable {
	rt.Require(name != "this", nil)
	return &ChunkVariable{name:name}
}
func (*ChunkVariable) Is_PropertyExpression() {}
func (*ChunkVariable) Is_ChunkPlaceholder()   {}
func (x *ChunkVariable) Name() string {sourcePropertyPlaceholderNative(x.sourcePlaceholder);return x.name}
func (x *ChunkVariable) ProductPrefix() string {sourcePropertyPlaceholderNative(x.sourcePlaceholder);return "ChunkVariable"}
func (x *ChunkVariable) ProductElements() []any {
 sourcePropertyPlaceholderNative(x.sourcePlaceholder)
	return []any{x.name}
}

type This struct{ _ byte;sourcePlaceholder *sourcePropertyPlaceholderOwner }

func NewThis() *This { return &This{} }

func (*This) Is_PropertyExpression() {}
func (*This) Is_ChunkPlaceholder()   {}
func (x *This) Name() string {sourcePropertyPlaceholderNative(x.sourcePlaceholder);return "this"}
func (x *This) ProductPrefix() string {sourcePropertyPlaceholderNative(x.sourcePlaceholder);return "This"}
func (x *This) ProductElements() []any {sourcePropertyPlaceholderNative(x.sourcePlaceholder);return nil}

type ArgumentAccess struct {
	chunk ChunkPlaceholder
 sourceAccess *sourcePropertyAccessOwner
}

func NewArgumentAccess(chunk ChunkPlaceholder) *ArgumentAccess { sourcePropertyChunkNative(chunk);return &ArgumentAccess{chunk:chunk} }
func (*ArgumentAccess) Is_PropertyExpression()                 {}
func (x *ArgumentAccess) Chunk() ChunkPlaceholder { sourcePropertyAccessNative(x.sourceAccess);return x.chunk }
func (x *ArgumentAccess) ProductPrefix() string { sourcePropertyAccessNative(x.sourceAccess);return "ArgumentAccess" }
func (x *ArgumentAccess) ProductElements() []any {
 sourcePropertyAccessNative(x.sourceAccess)
	return []any{x.chunk}
}

type PermissionAccess struct {
	chunk ChunkPlaceholder
 sourceAccess *sourcePropertyAccessOwner
}

func NewPermissionAccess(chunk ChunkPlaceholder) *PermissionAccess {
	sourcePropertyChunkNative(chunk);return &PermissionAccess{chunk:chunk}
}
func (*PermissionAccess) Is_PropertyExpression()    {}
func (x *PermissionAccess) Chunk() ChunkPlaceholder { sourcePropertyAccessNative(x.sourceAccess);return x.chunk }
func (x *PermissionAccess) ProductPrefix() string { sourcePropertyAccessNative(x.sourceAccess);return "PermissionAccess" }
func (x *PermissionAccess) ProductElements() []any {
 sourcePropertyAccessNative(x.sourceAccess)
	return []any{x.chunk}
}

type ValueAccess struct {
	chunk ChunkPlaceholder
 sourceAccess *sourcePropertyAccessOwner
}

func NewValueAccess(chunk ChunkPlaceholder) *ValueAccess { sourcePropertyChunkNative(chunk);return &ValueAccess{chunk:chunk} }
func (*ValueAccess) Is_PropertyExpression()              {}
func (x *ValueAccess) Chunk() ChunkPlaceholder { sourcePropertyAccessNative(x.sourceAccess);return x.chunk }
func (x *ValueAccess) ProductPrefix() string { sourcePropertyAccessNative(x.sourceAccess);return "ValueAccess" }
func (x *ValueAccess) ProductElements() []any {
 sourcePropertyAccessNative(x.sourceAccess)
	return []any{x.chunk}
}

type Null struct{ _ byte }

func NewNull() *Null { return &Null{} }

func (*Null) Is_PropertyExpression() {}
func (*Null) ProductPrefix() string  { return "Null" }
func (*Null) ProductElements() []any { return nil }
