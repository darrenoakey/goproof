// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/arrays/ExclusiveArrayComponentImpl.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - ComponentParameter and arrayMeta are in array_encoding.go.
//   - Scala's empty argument lists `()` stand for NoPosition, NoInfo and NoTrafos, which are explicit here.
package arrays

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/context"
	"gobra-direct/translator/library/embeddings"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// ExclusiveArrayComponentImpl is the Go port of the Scala class ExclusiveArrayComponentImpl
// extends ExclusiveArrayComponent. It embeds sequences of fixed length as specified by
// ComponentParameter.
type ExclusiveArrayComponentImpl struct {
	// emb embeds Sequences of fixed length as specified by ComponentParameter.
	emb embeddings.EmbeddingComponent[*ComponentParameter]
}

var _ ExclusiveArrayComponent = (*ExclusiveArrayComponentImpl)(nil)

// NewExclusiveArrayComponentImpl constructs the component and its embedding, mirroring the
// Scala private val emb initialiser. Scala lambdas are expressed as Go closures.
func NewExclusiveArrayComponentImpl() *ExclusiveArrayComponentImpl {return newExclusiveArrayComponentImpl(false)}

func newExclusiveArrayComponentImpl(sourceMode bool)*ExclusiveArrayComponentImpl{
	return &ExclusiveArrayComponentImpl{
		emb: newArrayEmbedding(sourceMode,
			// p = (e, id) => ctx => len(e) == id.len
			func(e vpr.Exp, id *ComponentParameter) func(ctx context.Context) vpr.Exp {
				return func(ctx context.Context) vpr.Exp {
					return vpr.NewEqCmp(vpr.NewSeqLength(e, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewIntLit(id.Len, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
				}
			},
			// t = id => ctx => Seq[ctx.typ(id.elemT)]
			func(id *ComponentParameter) func(ctx context.Context) vpr.Type {
				return func(ctx context.Context) vpr.Type {
					return vpr.NewSeqType(ctx.Typ(id.ElemT))
				}
			},
		),
	}
}

// Finalize is the Go port of override def finalize(addMemberFn).
func (c *ExclusiveArrayComponentImpl) Finalize(addMemberFn func(vpr.Member)) {
	c.emb.Finalize(addMemberFn)
}

// Typ returns type of exclusive-array domain.
func (c *ExclusiveArrayComponentImpl) Typ(t *ComponentParameter, ctx context.Context) vpr.Type {
	return c.emb.Typ(t, ctx)
}

// Create is the constructor of exclusive-array domain.
func (c *ExclusiveArrayComponentImpl) Create(args []vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	pos, info, errT := arrayMeta(src)
	if len(args) == 0 {
		// box(Seq(args))
		return c.emb.Box(vpr.NewEmptySeq(ctx.Typ(t.ElemT), pos, info, errT), t, pos, info, errT, ctx)
	}
	// box(Seq(args))
	return c.emb.Box(vpr.NewExplicitSeq(args, pos, info, errT), t, pos, info, errT, ctx)
}

// Get is the getter of exclusive-array domain.
func (c *ExclusiveArrayComponentImpl) Get(base vpr.Exp, idx vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	pos, info, errT := arrayMeta(src)
	// unbox(base)[idx]
	return vpr.NewSeqIndex(c.emb.Unbox(base, t, pos, info, errT, ctx), idx, pos, info, errT)
}

// Update is the update function of exclusive-array domain (single element). It delegates
// to UpdateBatch with a single-entry map, as the Scala source does.
func (c *ExclusiveArrayComponentImpl) Update(base vpr.Exp, idx vpr.Exp, newVal vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	return c.UpdateBatch(base, rt.MapOf(rt.T2(idx, newVal)), t, src, ctx)
}

// UpdateBatch is the batch update function of exclusive-array domain.
// rt.Map has the key equality of Scala's Map, and iterates in insertion order.
func (c *ExclusiveArrayComponentImpl) UpdateBatch(base vpr.Exp, elems rt.Map[vpr.Exp, vpr.Exp], t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	pos, info, errT := arrayMeta(src)
	uBase := c.emb.Unbox(base, t, pos, info, errT, ctx)
	var uBody vpr.Exp = uBase
	elems.Foreach(func(key, value vpr.Exp) {
		uBody = vpr.NewSeqUpdate(uBody, key, value, pos, info, errT)
	})
	return c.emb.Box(uBody, t, pos, info, errT, ctx)
}

// Length is the length of exclusive-array domain.
func (c *ExclusiveArrayComponentImpl) Length(arg vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	pos, info, errT := arrayMeta(src)
	// len(unbox(arg))
	return vpr.NewSeqLength(c.emb.Unbox(arg, t, pos, info, errT, ctx), pos, info, errT)
}

// FromSeq returns an exclusive array from a sequence.
func (c *ExclusiveArrayComponentImpl) FromSeq(arg vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	pos, info, errT := arrayMeta(src)
	// box(arg)
	return c.emb.Box(arg, t, pos, info, errT, ctx)
}

// ToSeq returns argument as sequence.
func (c *ExclusiveArrayComponentImpl) ToSeq(arg vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	pos, info, errT := arrayMeta(src)
	// unbox(arg)
	return c.emb.Unbox(arg, t, pos, info, errT, ctx)
}
