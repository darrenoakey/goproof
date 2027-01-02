// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/arrays/SharedArrayComponentImpl.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - ComponentParameter, arrayMeta, indexType and decreasesWildcard are in array_encoding.go.
//   - Scala's empty argument lists `()` stand for NoPosition, NoInfo and NoTrafos, which are explicit here.
package arrays

import (
	"math/big"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/library/embeddings"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// SharedArrayComponentImpl is the Go port of the Scala class SharedArrayComponentImpl
// extends SharedArrayComponent. It embeds arrays of fixed length as specified by
// ComponentParameter.
type SharedArrayComponentImpl struct {
	// arrayNilFunc generates the function arrayNil_<T>(): Array[ [T@] ].
	arrayNilFunc context.FunctionGenerator[*ComponentParameter]

	// emb embeds Arrays of fixed length as specified by ComponentParameter.
	emb embeddings.EmbeddingComponent[*ComponentParameter]
}

var _ SharedArrayComponent = (*SharedArrayComponentImpl)(nil)

// NewSharedArrayComponentImpl constructs the component, mirroring the Scala private vals
// arrayNilFunc and emb. Scala lambdas are expressed as Go closures.
func NewSharedArrayComponentImpl() *SharedArrayComponentImpl {return newSharedArrayComponentImpl(false)}

func newSharedArrayComponentImpl(sourceMode bool)*SharedArrayComponentImpl{
	c := &SharedArrayComponentImpl{}

	// Generates:
	// function arrayNil(): Array[ [T@] ]
	//   ensures len(result) == 1 && Forall idx :: {array_get(result, idx)} array_get(result, idx) == [dflt(T@)]
	c.arrayNilFunc = newArrayFunctionGenerator(sourceMode,func(t *ComponentParameter, ctx context.Context) *vpr.Function {
		vResType := ctx.Array().Typ(ctx.Typ(t.ElemT))
		src := in.NewDfltVal(t.ArrayT(theory.Shared), reporting.ParserInternalSingleton)
		idx := in.NewBoundVar("idx", indexType(), src.GetInfo())
		vIdx := ctx.Variable(idx)
		// Scala: ctx.array.loc(vpr.Result(vResType)(), vIdx.localVar)()
		resAccess := ctx.Array().Loc(vpr.NewResult(vResType, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vIdx.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		idxEq := vpr.NewEqCmp(resAccess, util.CodePure(ctx.Expression(in.NewDfltVal(t.ElemT, src.GetInfo()))).Res, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		forall := vpr.NewForall(
			[]*vpr.LocalVarDecl{vIdx},
			[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{resAccess}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
			idxEq,
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)

		return vpr.NewFunction(
			names.ArrayNilFunc+"_"+t.Serialize(),
			nil, // formalArgs = Seq.empty
			vResType,
			[]vpr.Exp{decreasesWildcard()},
			// Scala: vpr.EqCmp(ctx.array.len(vpr.Result(vResType)())(), vpr.IntLit(1)())()
			[]vpr.Exp{vpr.NewEqCmp(ctx.Array().Len(vpr.NewResult(vResType, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewIntLit(big.NewInt(1), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), forall},
			rt.None[vpr.Exp](), // body = None
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)
	})

	// Embeds Arrays of fixed length as specified by ComponentParameter.
	c.emb = newArrayEmbedding(sourceMode,
		// p = (e, id) => ctx => len(e) == id.len || e == arrayNil
		func(e vpr.Exp, id *ComponentParameter) func(ctx context.Context) vpr.Exp {
			return func(ctx context.Context) vpr.Exp {
				// vpr.Or(len(e) == id.len || e == arrayNil())()
				return vpr.NewOr(
					vpr.NewEqCmp(ctx.Array().Len(e, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewIntLit(id.Len, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
					vpr.NewEqCmp(e, c.arrayNilFunc.Apply(nil, id)(vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)(ctx), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
					vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
				)
			}
		},
		// t = id => ctx => ctx.array.typ(ctx.typ(id.elemT))
		func(id *ComponentParameter) func(ctx context.Context) vpr.Type {
			return func(ctx context.Context) vpr.Type {
				return ctx.Array().Typ(ctx.Typ(id.ElemT))
			}
		},
	)
	return c
}

// Finalize is the Go port of override def finalize(addMemberFn).
func (c *SharedArrayComponentImpl) Finalize(addMemberFn func(vpr.Member)) {
	c.emb.Finalize(addMemberFn)
	c.arrayNilFunc.Finalize(addMemberFn)
}

// Typ returns type of exclusive-array domain.
func (c *SharedArrayComponentImpl) Typ(t *ComponentParameter, ctx context.Context) vpr.Type {
	return c.emb.Typ(t, ctx)
}

// Get is the getter of shared-array domain.
func (c *SharedArrayComponentImpl) Get(base vpr.Exp, idx vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	pos, info, errT := arrayMeta(src)
	// unbox(base)[idx]
	return ctx.Array().Loc(c.emb.Unbox(base, t, pos, info, errT, ctx), idx, pos, info, errT)
}

// Nil is the nil of shared-struct domain.
func (c *SharedArrayComponentImpl) Nil(t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	pos, info, errT := arrayMeta(src)
	// box(arrayNil())
	return c.emb.Box(c.arrayNilFunc.Apply(nil, t)(pos, info, errT)(ctx), t, pos, info, errT, ctx)
}

// Length is the length of shared-array domain.
func (c *SharedArrayComponentImpl) Length(arg vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	pos, info, errT := arrayMeta(src)
	// len(unbox(arg))
	return ctx.Array().Len(c.emb.Unbox(arg, t, pos, info, errT, ctx), pos, info, errT)
}

// Box is boxing in the context of the shared-array domain.
func (c *SharedArrayComponentImpl) Box(arg vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	pos, info, errT := arrayMeta(src)
	return c.emb.Box(arg, t, pos, info, errT, ctx)
}

// Unbox is unboxing in the context of the shared-array domain.
func (c *SharedArrayComponentImpl) Unbox(arg vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	pos, info, errT := arrayMeta(src)
	return c.emb.Unbox(arg, t, pos, info, errT, ctx)
}
