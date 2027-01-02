// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// TypeInfoImpl.scala constantEvaluation wrappers, ConstantEvaluation.scala
// eval*OrFail and ExprTyping.scala isEffectfulConversion.
// Private synchronous public-query source projection only.
package implementation

import (
    "math/big"

    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/util"
)

func (q scopedTypeQueryView) BoolConstantEvaluation(n ast.PExpression) (bool,bool) {
    return q.owner.BoolConstantEvaluationIn(q.scope,n)
}

func (q scopedTypeQueryView) IntConstantEvaluation(n ast.PExpression) (*big.Int,bool) {
    return q.owner.IntConstantEvaluationIn(q.scope,n)
}

func (q scopedTypeQueryView) StringConstantEvaluation(n ast.PExpression) (util.GoString,bool) {
    r:=q.owner.additionalConstants.strings.ApplyIn(q.scope,n)
    if r.IsEmpty(){return util.GoString{},false}
    return r.Get(),true
}

func (q scopedTypeQueryView) PermConstantEvaluation(n ast.PExpression) (*big.Int,*big.Int,bool) {
    r:=q.owner.additionalConstants.permissions.ApplyIn(q.scope,n)
    if r.IsEmpty(){return nil,nil,false}
    // Native numeric projection must not mutate either cached value.
    pair:=r.Get()
    return new(big.Int).Set(pair.numerator),new(big.Int).Set(pair.denominator),true
}

// Option.getOrElse has a by-name failure expression. Preserve one
// evaluation of each attribute and construct the original diagnostic
// only when its Option is empty.
func (q scopedTypeQueryView) EvalBoolOrFail(n ast.PExpression) bool {
    o:=q.owner.boolConstantEvaluationSourceIn(q.scope,n)
    if !o.IsEmpty(){return o.Get()}
    util.Violation("expected constant bool expression, but got "+n.String())
    return false
}

func (q scopedTypeQueryView) EvalIntOrFail(n ast.PExpression) *big.Int {
    o:=q.owner.constants.intConstantEvaluationSourceIn(q.scope,n)
    if !o.IsEmpty(){return new(big.Int).Set(o.Get())}
    util.Violation("expected constant int expression, but got "+n.String())
    return nil
}

func (q scopedTypeQueryView) EvalStringOrFail(n ast.PExpression) util.GoString {
    o:=q.owner.additionalConstants.strings.ApplyIn(q.scope,n)
    if !o.IsEmpty(){return o.Get()}
    util.Violation("expected constant string expression, but got "+n.String())
    return util.GoString{}
}

func (q scopedTypeQueryView) EvalPermOrFail(n ast.PExpression) (*big.Int,*big.Int) {
    o:=q.owner.additionalConstants.permissions.ApplyIn(q.scope,n)
    if !o.IsEmpty(){p:=o.Get();return new(big.Int).Set(p.numerator),new(big.Int).Set(p.denominator)}
    util.Violation("expected constant permission expression, but got "+n.String())
    return nil,nil
}

// The source evaluates both underlying types in this order before
// the tuple match, even when the first type is not StringT. The stable
// pattern is the global TypeBounds.Byte, not the configured Byte field.
func (q scopedTypeQueryView) IsEffectfulConversion(c *ap.Conversion) bool {
    from:=q.owner.underlying.UnderlyingTypeIn(q.scope,q.owner.ExprTypeIn(q.scope,c.Arg))
    to:=q.owner.underlying.UnderlyingTypeIn(q.scope,q.owner.SymbTypeIn(q.scope,c.Typ))
    slice,ok:=to.(*st.SliceT)
    return from==st.StringT && ok && scopedHasIntegerKind(slice.Elem(),util.Byte)
}
