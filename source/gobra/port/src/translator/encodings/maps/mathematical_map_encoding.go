// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/maps/MathematicalMapEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// The binding notes of map_encoding.go apply; mapContext, mapMeta and repeatedKeyErrorT are defined there.
// Scala `e :: ctx.MathematicalMap(k, v) / m` is context.MatchMathematicalMap(ctx, e.GetTyp()) together
// with e.GetTyp().GetAddressability().
package maps

import (
	"slices"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// MathematicalMapEncoding is the leaf type encoding for Gobra's mathematical map type.
type MathematicalMapEncoding struct {
	combinators.LeafTypeEncoding
}

var _ combinators.LeafTypeEncoding = (*MathematicalMapEncoding)(nil)

// NewMathematicalMapEncoding mirrors `new MathematicalMapEncoding`. The super-calls guard on the
// overridden `typ(ctx).isDefinedAt(t)`, hence this encoding is passed as Self.
func NewMathematicalMapEncoding() *MathematicalMapEncoding {
	e := &MathematicalMapEncoding{}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

// Typ translates a type into a Viper type: a Viper map when exclusive, Ref when shared.
func (e *MathematicalMapEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
	ctx := mapContext(leafCtx)
	isDefinedAt := func(x in.Type) bool {
		_, _, ok := context.MatchMathematicalMap(ctx, x)
		return ok
	}
	apply := func(x in.Type) vpr.Type {
		k, v, ok := context.MatchMathematicalMap(ctx, x)
		if !ok {
			panic(rt.NewMatchError(x))
		}
		if x.GetAddressability() == theory.Exclusive {
			return vpr.NewMapType(ctx.Typ(k), ctx.Typ(v))
		}
		return vpr.Ref
	}
	return util.NewPartialFunction(isDefinedAt, apply)
}

// Assignment encodes an assignment.
// The first and second argument is the left-hand side and right-hand side, respectively.
//
//	[(e: mmap[K]V)[idx] = rhs] -> [ e = e[idx := rhs] ]
func (e *MathematicalMapEncoding) Assignment(leafCtx combinators.Context) rt.PF[rt.Tuple3[in.Assignee, in.Expr, in.Node], util.CodeWriter[vpr.Stmt]] {
	ctx := mapContext(leafCtx)
	return rt.OrElse(func(x rt.Tuple3[in.Assignee, in.Expr, in.Node]) (util.CodeWriter[vpr.Stmt], bool) {
		rhs, src := x.F2, x.F3
		op, indexedType := context.MatchTyped(in.AssigneeOp(x.F1))
		indexed, ok := op.(*in.IndexedExp)
		if !ok {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		if _, _, ok := context.MatchMathematicalMap(ctx, indexed.Base.GetTyp()); !ok {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		if indexedType.GetAddressability() != theory.Exclusive {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		base := in.AssigneeOf(indexed.Base)
		update := in.NewGhostCollectionUpdate(indexed.Base, indexed.Index, rhs, indexed.BaseUnderlyingType, src.GetInfo())
		return ctx.Assignment(base, update, src), true
	}, e.LeafTypeEncoding.Assignment(leafCtx))
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
// To avoid conflicts with other encodings, a leaf encoding for type T should be defined at:
// (1) exclusive operations on T, which includes literals and default values
//
// Most cases are a one-to-one mapping to Viper's map operations.
//
//	R[ dflt(mmap[K]V°) ] -> EmptyMap([K], [V])
//	R[ mmapLit(E) ] -> if E.isEmpty then EmptyMap else ExplicitMap([E]) (also checks that the values of keys are all
//	                   distinct and throws an error if not)
//	R[ (e: mmap[K]V)[idx] ] -> MapLookup([e], [idx])
//	R[ (e: mmap[K]V)[idx = val] ] -> MapUpdate([e], [idx], [val])
//	R[ len(e: mmap[K]V) ] -> MapCardinality([e])
//	R[ keySet(e: mmap[K]V) ] -> MapDomain([e])
//	R[ valueSet(e: mmap[K]V) ] -> MapRange([e])
func (e *MathematicalMapEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := mapContext(leafCtx)
	isMathMap := func(x in.Expr) bool {
		_, _, ok := context.MatchMathematicalMap(ctx, x.GetTyp())
		return ok
	}

	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		switch n := x.(type) {
		case *in.DfltVal:
			typ, mode := context.MatchAddressability(n.GetTyp())
			if k, v, ok := context.MatchMathematicalMap(ctx, typ); ok && mode == theory.Exclusive {
				keyType := ctx.Typ(k)
				valueType := ctx.Typ(v)
				pos, info, errT := mapMeta(n)
				return util.UnitWriter[util.CodeKind](vpr.Exp(vpr.NewEmptyMap(keyType, valueType, pos, info, errT))), true
			}

		case *in.MathMapLit:
			typ, mode := context.MatchAddressability(n.GetTyp())
			if keyT, valT, ok := context.MatchMathematicalMap(ctx, typ); ok && mode == theory.Exclusive {
				return mathMapLit(n, keyT, valT, ctx), true
			}

		case *in.IndexedExp:
			if isMathMap(n.Base) {
				pos, info, errT := mapMeta(n)
				return util.FlatMap(ctx.Expression(n.Base), func(vE vpr.Exp) util.CodeWriter[vpr.Exp] {
					return util.Map(ctx.Expression(n.Index), func(vIdx vpr.Exp) vpr.Exp {
						return vpr.NewMapLookup(vE, vIdx, pos, info, errT)
					})
				}), true
			}

		case *in.GhostCollectionUpdate:
			if isMathMap(n.Base) {
				pos, info, errT := mapMeta(n)
				return util.FlatMap(ctx.Expression(n.Base), func(vBase vpr.Exp) util.CodeWriter[vpr.Exp] {
					return util.FlatMap(ctx.Expression(n.Left), func(vLeft vpr.Exp) util.CodeWriter[vpr.Exp] {
						return util.Map(ctx.Expression(n.Right), func(vRight vpr.Exp) vpr.Exp {
							return vpr.NewMapUpdate(vBase, vLeft, vRight, pos, info, errT)
						})
					})
				}), true
			}

		case *in.Length:
			if isMathMap(n.Exp) {
				pos, info, errT := mapMeta(n)
				return util.Map(ctx.Expression(n.Exp), func(v vpr.Exp) vpr.Exp { return vpr.NewMapCardinality(v, pos, info, errT) }), true
			}

		case *in.MapKeys:
			if isMathMap(n.Exp) {
				pos, info, errT := mapMeta(n)
				return util.Map(ctx.Expression(n.Exp), func(v vpr.Exp) vpr.Exp { return vpr.NewMapDomain(v, pos, info, errT) }), true
			}

		case *in.MapValues:
			if isMathMap(n.Exp) {
				pos, info, errT := mapMeta(n)
				return util.Map(ctx.Expression(n.Exp), func(v vpr.Exp) vpr.Exp { return vpr.NewMapRange(v, pos, info, errT) }), true
			}
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}

// mathMapLit is the in.MathMapLit case of Expression.
func mathMapLit(lit *in.MathMapLit, keyT, valT in.Type, ctx context.Context) util.CodeWriter[vpr.Exp] {
	pos, info, errT := mapMeta(lit)
	vprKeyT := ctx.Typ(keyT)
	vprValT := ctx.Typ(valT)

	entries := slices.Clone(lit.Entries) // Scala lit.entries.toVector
	maplets := make([]util.CodeWriter[*vpr.Maplet], len(entries))
	for i, entry := range entries {
		maplets[i] = util.FlatMap(ctx.Expression(entry.F0), func(k vpr.Exp) util.CodeWriter[*vpr.Maplet] {
			return util.Map(ctx.Expression(entry.F1), func(v vpr.Exp) *vpr.Maplet { return vpr.NewMaplet(k, v, pos, info, errT) })
		})
	}

	return util.FlatMap(util.SequenceWriters(maplets), func(mapletList []*vpr.Maplet) util.CodeWriter[vpr.Exp] {
		if len(mapletList) == 0 {
			return util.UnitWriter[util.CodeKind](vpr.Exp(vpr.NewEmptyMap(vprKeyT, vprValT, pos, info, errT)))
		}
		// silver assumes that the argument to ExplicitMap is not empty
		keySeq := rt.Map1(mapletList, func(maplet *vpr.Maplet) vpr.Exp {
			return maplet.Key()
		})
		// checks whether all keys are distinct
		checkAllDiffKeys := vpr.NewEqCmp(
			vpr.NewAnySetCardinality(vpr.NewExplicitSet(keySeq, pos, info, errT), pos, info, errT),
			vpr.NewSeqLength(vpr.NewExplicitSeq(keySeq, pos, info, errT), pos, info, errT),
			pos, info, errT,
		)
		return util.CodeAssertExp(checkAllDiffKeys, vpr.NewExplicitMap(rt.Up[vpr.Exp](mapletList), pos, info, errT), repeatedKeyErrorT, ctx)
	})
}
