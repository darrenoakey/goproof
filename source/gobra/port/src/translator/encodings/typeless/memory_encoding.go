// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/typeless/MemoryEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - The hooks take combinators.Context, as TypeEncoding declares them; the translation of subterms uses
//     the full translator context behind it.
//   - As in Scala, the three hooks replace the inherited ones; they do not fall back to them.
package typeless

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// MemoryEncoding encodes references, comparisons, address permissions, initializations and assignments.
type MemoryEncoding struct {
	combinators.Encoding
}

var _ combinators.Encoding = (*MemoryEncoding)(nil)

// NewMemoryEncoding mirrors `new MemoryEncoding`.
func NewMemoryEncoding() *MemoryEncoding {
	e := &MemoryEncoding{}
	e.Encoding = &combinators.EncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

// memoryContext recovers the complete translator context from the subset that TypeEncoding methods
// take. The translator only ever passes a context.Context; anything else is a violation.
func memoryContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		gobrautil.Violation("memory encoding applied to an incomplete translator context")
	}
	return ctx
}

// memoryMeta is Scala `val (pos, info, errT) = n.vprMeta`.
func memoryMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

// memoryNot is Scala `w.map(v => withSrc(vpr.Not(v), src))`.
func memoryNot(w util.CodeWriter[vpr.Exp], src in.Node) util.CodeWriter[vpr.Exp] {
	return util.Map(w, func(v vpr.Exp) vpr.Exp {
		pos, info, errT := memoryMeta(src)
		return vpr.NewNot(v, pos, info, errT)
	})
}

// memoryCompare is Scala `for {vl <- ctx.expression(l); vr <- ctx.expression(r)} yield build(vl, vr)`.
func memoryCompare(ctx context.Context, l, r in.Expr, build func(vl, vr vpr.Exp) vpr.Exp) util.CodeWriter[vpr.Exp] {
	return util.FlatMap(ctx.Expression(l), func(vl vpr.Exp) util.CodeWriter[vpr.Exp] {
		return util.Map(ctx.Expression(r), func(vr vpr.Exp) vpr.Exp { return build(vl, vr) })
	})
}

// Expression encodes references and comparisons. Go comparisons use the equality of Go, ghost
// comparisons use the equality of Gobra.
func (e *MemoryEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := memoryContext(leafCtx)
	return func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		switch n := x.(type) {
		case *in.Ref:
			return ctx.Reference(in.AddressableOp(n.Ref)), true

		case *in.EqCmp:
			return ctx.GoEqual(n.Left, n.Right, n), true

		case *in.UneqCmp:
			return memoryNot(ctx.GoEqual(n.Left, n.Right, n), n), true

		case *in.GhostEqCmp:
			return ctx.Equal(n.Left, n.Right, n), true

		case *in.GhostUneqCmp:
			return memoryNot(ctx.Equal(n.Left, n.Right, n), n), true

		case *in.LessCmp:
			return memoryCompare(ctx, n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp {
				pos, info, errT := memoryMeta(n)
				return vpr.NewLtCmp(l, r, pos, info, errT)
			}), true

		case *in.AtMostCmp:
			return memoryCompare(ctx, n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp {
				pos, info, errT := memoryMeta(n)
				return vpr.NewLeCmp(l, r, pos, info, errT)
			}), true

		case *in.GreaterCmp:
			return memoryCompare(ctx, n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp {
				pos, info, errT := memoryMeta(n)
				return vpr.NewGtCmp(l, r, pos, info, errT)
			}), true

		case *in.AtLeastCmp:
			return memoryCompare(ctx, n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp {
				pos, info, errT := memoryMeta(n)
				return vpr.NewGeCmp(l, r, pos, info, errT)
			}), true
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}
}

// Assertion encodes the permission to an address as its footprint.
func (e *MemoryEncoding) Assertion(leafCtx combinators.Context) rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]] {
	ctx := memoryContext(leafCtx)
	return func(x in.Assertion) (util.CodeWriter[vpr.Exp], bool) {
		access, ok := x.(*in.Access)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		address, ok := access.E.(*in.AccessibleAddress)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		return ctx.Footprint(address.Op, access.P), true
	}
}

// Statement encodes initializations and single assignments.
func (e *MemoryEncoding) Statement(leafCtx combinators.Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	ctx := memoryContext(leafCtx)
	return func(x in.Stmt) (util.CodeWriter[vpr.Stmt], bool) {
		switch n := x.(type) {
		case *in.Initialization:
			return ctx.Initialization(n.Left), true

		case *in.SingleAss:
			return ctx.Assignment(n.Left, n.Right, n), true
		}
		return util.CodeWriter[vpr.Stmt]{}, false
	}
}
