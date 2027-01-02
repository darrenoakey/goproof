// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2023 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/defaults/DefaultTriggerExprEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.

package defaults

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/context"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// DefaultTriggerExprEncoding mirrors class DefaultTriggerExprEncoding extends Encoding.
type DefaultTriggerExprEncoding struct {
	combinators.Encoding
}

var _ combinators.Encoding = (*DefaultTriggerExprEncoding)(nil)

func NewDefaultTriggerExprEncoding() *DefaultTriggerExprEncoding {
	e := &DefaultTriggerExprEncoding{}
	e.Encoding = newEncodingBase(e)
	return e
}

func (*DefaultTriggerExprEncoding) TriggerExpr(encCtx combinators.Context) util.PartialFunction[in.TriggerExpr, util.CodeWriter[vpr.Exp]] {
    return &defaultTriggerPartialFunction{ctx:fullContext(encCtx)}
}

// DefaultTriggerExprEncoding.scala:18–27: predicate pattern then Expr.
// The case domain is distinct from the writer-producing bodies.
type defaultTriggerPartialFunction struct { ctx context.Context }
func (*defaultTriggerPartialFunction) IsDefinedAt(t in.TriggerExpr) bool {
    switch t.(type) {
    case *in.AccessiblePredicate: return true
    case in.Expr: return true
    default: return false
    }
}
func (p *defaultTriggerPartialFunction) ApplyOrElse(t in.TriggerExpr, fallback func(in.TriggerExpr) util.CodeWriter[vpr.Exp]) util.CodeWriter[vpr.Exp] {
    switch t:=t.(type) {
    case *in.AccessiblePredicate:
        op:=t.Op
        acc:=in.NewAccess(in.NewAccessiblePredicate(op),in.NewFullPerm(op.GetInfo()),op.GetInfo())
        return util.Map(p.ctx.Assertion(acc),func(v vpr.Exp)vpr.Exp {
            pap:=rt.As[*vpr.PredicateAccessPredicate](v)
            return pap.Loc()
        })
    case in.Expr: return p.ctx.Expression(t)
    default: return fallback(t)
    }
}
func (p *defaultTriggerPartialFunction) Apply(t in.TriggerExpr) util.CodeWriter[vpr.Exp] {
    return p.ApplyOrElse(t,func(x in.TriggerExpr)util.CodeWriter[vpr.Exp]{ panic(rt.NewMatchError(x)) })
}
func (p *defaultTriggerPartialFunction) Lift() func(in.TriggerExpr)(util.CodeWriter[vpr.Exp],bool) {
    return func(t in.TriggerExpr)(util.CodeWriter[vpr.Exp],bool) {
        defined:=true
        result:=p.ApplyOrElse(t,func(in.TriggerExpr)util.CodeWriter[vpr.Exp]{defined=false;return util.CodeWriter[vpr.Exp]{}})
        return result,defined
    }
}
