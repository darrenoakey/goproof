// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/sequences/SequenceEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - The super-calls guard on the overridden `typ(ctx).isDefinedAt(t)`; the constructor passes this
//     encoding as Self so that they see its Typ.
//   - The hooks take combinators.Context, as TypeEncoding declares them; the `ctx.X` patterns and the
//     translation of subterms use the full translator context behind it.
//   - Scala `e :: ctx.X(t) / m` is context.MatchX(ctx, e.GetTyp()) with e.GetTyp().GetAddressability().
//   - in.SequenceLit.Elems retains the immutable source Map; unzip visits its source iterator.
package sequences

import (
	"fmt"
	"math/big"
	"sort"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/viper/deps/scalachamp"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	violation "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// SequenceEncoding is the leaf type encoding for Gobra's sequence type.
type SequenceEncoding struct {
	combinators.LeafTypeEncoding

	emptySeqFunc context.FunctionGenerator[emptySeqKey]
}

// emptySeqKey is the in.Type argument of emptySeqFunc. The generator compares its arguments with
// rt.Equal; Equals and HashCode provide Scala's case-class equality on types.
type emptySeqKey struct{ typ in.Type }

func (k emptySeqKey) Equals(other any) bool {
	o, ok := other.(emptySeqKey)
	return ok && in.EqualTypes(k.typ, o.typ)
}

// HashCode is consistent with Equals: equal types have equal serializations.
func (k emptySeqKey) HashCode() int32 { return rt.Hash(names.SerializeType(k.typ)) }

// NewSequenceEncoding mirrors `new SequenceEncoding`.
func NewSequenceEncoding() *SequenceEncoding{return newSequenceEncoding(false)}

// Actual dormant source constructor.
func NewScopedSourceSequenceEncoding()*SequenceEncoding{return newSequenceEncoding(true)}

func newSequenceEncoding(sourceMode bool)*SequenceEncoding{
	e := &SequenceEncoding{}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
    if sourceMode{
        // Original key is bare in.Type; native emptySeqKey retains its
        // actual reference, not a fresh source case class or synthetic ID.
        keys,known:=scalachamp.NewOps(
            func(k emptySeqKey)(uint32,bool){return in.ScopedSourceInternalTypeHash(k.typ)},
            func(a,b emptySeqKey)(bool,bool){return in.ScopedSourceInternalTypeEqual(a.typ,b.typ)},
            func(a,b emptySeqKey)(bool,bool){return in.ScopedSourceInternalTypeSame(a.typ,b.typ)},
        )
        if !known{panic("source sequence Type key operations unavailable")}
        e.emptySeqFunc=context.NewScopedSourceFunctionGenerator(keys,e.genEmptySeqFunction)
    }else{
	    e.emptySeqFunc = context.NewFunctionGenerator[emptySeqKey](e.genEmptySeqFunction)
    }
	return e
}

var _ combinators.LeafTypeEncoding = (*SequenceEncoding)(nil)

// sequenceContext recovers the complete translator context from the subset that TypeEncoding methods
// take. The translator only ever passes a context.Context; anything else is a violation.
func sequenceContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		violation.Violation("sequence encoding applied to an incomplete translator context")
	}
	return ctx
}

// sequenceMeta is Scala `val (pos, info, errT) = n.vprMeta`.
func sequenceMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

// sequenceBinary is Scala `for { l <- ctx.expression(left); r <- ctx.expression(right) } yield build(l, r)`.
func sequenceBinary(ctx context.Context, left, right in.Expr, build func(l, r vpr.Exp) vpr.Exp) util.CodeWriter[vpr.Exp] {
	return util.FlatMap(ctx.Expression(left), func(l vpr.Exp) util.CodeWriter[vpr.Exp] {
		return util.Map(ctx.Expression(right), func(r vpr.Exp) vpr.Exp { return build(l, r) })
	})
}

// Finalize registers the generated sequence helper members.
func (e *SequenceEncoding) Finalize(addMemberFn func(vpr.Member)) {
	e.emptySeqFunc.Finalize(addMemberFn)
}

// Typ translates a type into a Viper type: a Viper sequence when exclusive, Ref when shared.
func (e *SequenceEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
    return &sequenceTypPartialFunction{ctx:sequenceContext(leafCtx)}
}

// SequenceEncoding.scala35–41: match the outer / before the nested extractor.
// Guard-only lookup and the case-literal body retain the same successful
// element and addressability from their one match; shared has no Typ effect.
type sequenceTypPartialFunction struct { ctx context.Context }
func (p *sequenceTypPartialFunction) match(x in.Type) (in.Type,theory.Addressability,bool) {
    t,m:=context.MatchAddressability(x)
    elem,ok:=context.MatchSeq(p.ctx,t)
    return elem,m,ok
}
func (p *sequenceTypPartialFunction) IsDefinedAt(x in.Type) bool {
    _,_,ok:=p.match(x)
    return ok
}
func (p *sequenceTypPartialFunction) ApplyOrElse(x in.Type,fallback func(in.Type)vpr.Type) vpr.Type {
    elem,m,ok:=p.match(x)
    if !ok {return fallback(x)}
    if m==theory.Exclusive {return vpr.NewSeqType(p.ctx.Typ(elem))}
    return vpr.Ref
}
func (p *sequenceTypPartialFunction) Apply(x in.Type) vpr.Type {
    return p.ApplyOrElse(x,func(y in.Type)vpr.Type{panic(rt.NewMatchError(y))})
}
func (p *sequenceTypPartialFunction) Lift() func(in.Type)(vpr.Type,bool) {
    return func(x in.Type)(vpr.Type,bool) {
        defined:=true
        result:=p.ApplyOrElse(x,func(in.Type)vpr.Type{defined=false;return nil})
        return result,defined
    }
}

// Assignment encodes an assignment.
// The first and second argument is the left-hand side and right-hand side, respectively.
//
// To avoid conflicts with other encodings, an encoding for type T
// should be defined at the following left-hand sides:
// (1) exclusive variables of type T
// (2) exclusive operations on type T (e.g. a field access for structs)
// (3) shared expressions of type T
// In particular, being defined at shared operations on type T causes conflicts with (3)
//
// Super implements:
//
//	[v: T° = rhs] -> VAR[v] = [rhs]
//	[loc: T@ = rhs] -> [loc] = [rhs]
//
//	[(e: seq[T])[idx] = rhs] -> [ e = e[idx := rhs] ]
func (e *SequenceEncoding) Assignment(leafCtx combinators.Context) rt.PF[rt.Tuple3[in.Assignee, in.Expr, in.Node], util.CodeWriter[vpr.Stmt]] {
	ctx := sequenceContext(leafCtx)
	return rt.OrElse(func(x rt.Tuple3[in.Assignee, in.Expr, in.Node]) (util.CodeWriter[vpr.Stmt], bool) {
		rhs, src := x.F2, x.F3
		indexed, ok := in.AssigneeOp(x.F1).(*in.IndexedExp)
		if !ok || indexed.GetTyp().GetAddressability() != theory.Exclusive {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		if _, ok := context.MatchSeq(ctx, indexed.Base.GetTyp()); !ok {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		update := in.NewGhostCollectionUpdate(indexed.Base, indexed.Index, rhs, indexed.BaseUnderlyingType, src.GetInfo())
		return ctx.Assignment(in.AssigneeOf(indexed.Base), update, src), true
	}, e.LeafTypeEncoding.Assignment(leafCtx))
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
// To avoid conflicts with other encodings, a leaf encoding for type T should be defined at:
// (1) exclusive operations on T, which includes literals and default values
//
// Most cases are a one-to-one mapping to Viper's sequence operations.
//
//	R[ seq(e: [n]T) ] -> [e]
//	R[ set(e: [n]T) ] -> seqToSet([e])
//	R[ mset(e: [n]T) ] -> seqToMultiset([e])
//	R[ x # (e: [n]T) ] -> [x] # [e]
func (e *SequenceEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := sequenceContext(leafCtx)

	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		switch n := x.(type) {
		case *in.IndexedExp:
			if _, ok := context.MatchSeq(ctx, n.Base.GetTyp()); !ok {
				break
			}
			pos, info, errT := sequenceMeta(n)
			return sequenceBinary(ctx, n.Base, n.Index, func(vE, vIdx vpr.Exp) vpr.Exp {
				return vpr.NewSeqIndex(vE, vIdx, pos, info, errT)
			}), true

		case *in.GhostCollectionUpdate:
			if _, ok := context.MatchSeq(ctx, n.Base.GetTyp()); !ok {
				break
			}
			pos, info, errT := sequenceMeta(n)
			return util.FlatMap(ctx.Expression(n.Base), func(vBase vpr.Exp) util.CodeWriter[vpr.Exp] {
				return sequenceBinary(ctx, n.Left, n.Right, func(vLeft, vRight vpr.Exp) vpr.Exp {
					return vpr.NewSeqUpdate(vBase, vLeft, vRight, pos, info, errT)
				})
			}), true

		case *in.DfltVal:
			if t, ok := context.MatchSeq(ctx, n.GetTyp()); ok && n.GetTyp().GetAddressability() == theory.Exclusive {
				elemType := ctx.Typ(t)
				pos, info, errT := sequenceMeta(n)
				return util.UnitWriter[util.CodeKind, vpr.Exp](vpr.NewEmptySeq(elemType, pos, info, errT)), true
			}

		case *in.SequenceLit:
			t, ok := context.MatchSeq(ctx, n.GetTyp())
			if !ok {
				break
			}
			// Scala: val (indices, exprs) = lit.elems.unzip
            entries:=n.Elems.SourceEntries()
            indices:=make([]*big.Int,0,len(entries))
            exprs:=make([]in.Expr,0,len(entries))
            for _,entry:=range entries{indices=append(indices,entry.Index);exprs=append(exprs,entry.Value)}
			chunks := chunkify(indices, n.Length, 5)
			pos, info, errT := sequenceMeta(n)

			ws := rt.Map1(exprs, func(expr in.Expr) util.CodeWriter[vpr.Exp] {
				return ctx.Expression(expr)
			})

			return util.Map(util.SequenceWriters(ws), func(vExprs []vpr.Exp) vpr.Exp {
				vElems := make(map[string]vpr.Exp, len(indices))
				for i, idx := range indices {
					vElems[idx.String()] = vExprs[i]
				}
				vChunks := rt.Map1(chunks, func(chunk literalChunk) vpr.Exp {
					return e.translate(t, chunk, vElems, ctx, n)
				})
				if len(vChunks) == 0 {
					return vpr.NewEmptySeq(ctx.Typ(t), pos, info, errT)
				}
				res := vChunks[0]
				for _, value := range vChunks[1:] {
					res = vpr.NewSeqAppend(res, value, pos, info, errT)
				}
				return res
			}), true

		case *in.Length:
			if _, ok := context.MatchSeq(ctx, n.Exp.GetTyp()); !ok {
				break
			}
			pos, info, errT := sequenceMeta(n)
			return util.Map(ctx.Expression(n.Exp), func(v vpr.Exp) vpr.Exp {
				return vpr.NewSeqLength(v, pos, info, errT)
			}), true

		case *in.SequenceConversion:
			if _, ok := context.MatchSeq(ctx, n.Expr.GetTyp()); ok {
				return ctx.Expression(n.Expr), true
			}

		case *in.SetConversion:
			if _, ok := context.MatchSeq(ctx, n.Expr.GetTyp()); !ok {
				break
			}
			pos, info, errT := sequenceMeta(n)
			return util.Map(ctx.Expression(n.Expr), func(v vpr.Exp) vpr.Exp {
				return ctx.SeqToSet().Create(v, pos, info, errT)
			}), true

		case *in.MultisetConversion:
			if _, ok := context.MatchSeq(ctx, n.Expr.GetTyp()); !ok {
				break
			}
			pos, info, errT := sequenceMeta(n)
			return util.Map(ctx.Expression(n.Expr), func(v vpr.Exp) vpr.Exp {
				return ctx.SeqToMultiset().Create(v, pos, info, errT)
			}), true

		case *in.Contains:
			if _, ok := context.MatchSeq(ctx, n.Right.GetTyp()); !ok {
				break
			}
			pos, info, errT := sequenceMeta(n)
			return sequenceBinary(ctx, n.Left, n.Right, func(vX, vE vpr.Exp) vpr.Exp {
				return vpr.NewSeqContains(vX, vE, pos, info, errT)
			}), true

		case *in.Multiplicity:
			if _, ok := context.MatchSeq(ctx, n.Right.GetTyp()); !ok {
				break
			}
			pos, info, errT := sequenceMeta(n)
			return sequenceBinary(ctx, n.Left, n.Right, func(vX, vE vpr.Exp) vpr.Exp {
				return ctx.SeqMultiplicity().Create(vX, vE, pos, info, errT)
			}), true

		case *in.RangeSequence:
			pos, info, errT := sequenceMeta(n)
			return sequenceBinary(ctx, n.Low, n.High, func(low, high vpr.Exp) vpr.Exp {
				return vpr.NewRangeSeq(low, high, pos, info, errT)
			}), true

		case *in.SequenceAppend:
			pos, info, errT := sequenceMeta(n)
			return sequenceBinary(ctx, n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp {
				return vpr.NewSeqAppend(l, r, pos, info, errT)
			}), true

		case *in.SequenceDrop:
			pos, info, errT := sequenceMeta(n)
			return sequenceBinary(ctx, n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp {
				return vpr.NewSeqDrop(l, r, pos, info, errT)
			}), true

		case *in.SequenceTake:
			pos, info, errT := sequenceMeta(n)
			return sequenceBinary(ctx, n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp {
				return vpr.NewSeqTake(l, r, pos, info, errT)
			}), true
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}

// IsComparable encodes whether a value is comparable or not.
//
//	isComp[ e: seq[T] ] -> forall s :: { s in [e], isComp[s] } s in [e] ==> isComp[s]
func (e *SequenceEncoding) IsComparable(leafCtx combinators.Context) rt.PF[in.Expr, util.Either[bool, util.CodeWriter[vpr.Exp]]] {
	ctx := sequenceContext(leafCtx)
	return func(exp in.Expr) (util.Either[bool, util.CodeWriter[vpr.Exp]], bool) {
		t, ok := context.MatchSeq(ctx, exp.GetTyp())
		if !ok {
			return util.Either[bool, util.CodeWriter[vpr.Exp]]{}, false
		}
		base := util.MustApply(e.LeafTypeEncoding.IsComparable(leafCtx), exp)
		if _, isLeft := base.Left(); isLeft {
			return base, true
		}
		pos, info, errT := sequenceMeta(exp)
		// if this is executed, then type parameter must have dynamic comparability
		s := in.NewBoundVar("s", t, exp.GetInfo())
		vSDecl := ctx.Variable(s)
		vS := vSDecl.LocalVar()
		res := util.FlatMap(util.CodePure(ctx.Expression(exp)), func(vExp vpr.Exp) util.CodeWriter[vpr.Exp] {
			elem := ctx.IsComparable(s)
			if _, isLeft := elem.Left(); isLeft {
				violation.Violation("An incomparable sequence entails an incomparable element type.")
			}
			return util.Map(util.CodePure(elem.Right()), func(rhs vpr.Exp) vpr.Exp {
				contains := vpr.NewSeqContains(vS, vExp, pos, info, errT)
				return vpr.NewForall(
					[]*vpr.LocalVarDecl{vSDecl},
					[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{rhs, contains}, pos, info, errT)},
					vpr.NewImplies(contains, rhs, pos, info, errT),
					pos, info, errT,
				)
			})
		})
		return util.Right[bool, util.CodeWriter[vpr.Exp]](res), true
	}
}

// translate translates a literal chunk into a sequence expression.
//
//	[EmptyChunk(size)] -> emptySeq(size)
//	[NonEmptyChunk(e0,...,en)] -> Seq([e0], ..., [en])
func (e *SequenceEncoding) translate(typ in.Type, chunk literalChunk, elems map[string]vpr.Exp, ctx context.Context, src in.Node) vpr.Exp {
	pos, info, errT := sequenceMeta(src)

	switch c := chunk.(type) {
	case emptyChunk:
		return e.emptySeqFunc.Apply(
			[]vpr.Exp{vpr.NewIntLit(c.size(), pos, info, errT)}, emptySeqKey{typ},
		)(pos, info, errT)(ctx)
	case nonEmptyChunk:
		dfltElem := in.NewDfltVal(typ, reporting.ParserInternalSingleton)
		vDfltElem := ctx.Expression(dfltElem).Res
		vElems := make([]vpr.Exp, 0)
		for i := big.NewInt(0); i.Cmp(c.size()) < 0; i = new(big.Int).Add(i, big.NewInt(1)) {
			idx := new(big.Int).Add(c.firstIndex(), i)
			if v, ok := elems[idx.String()]; ok {
				vElems = append(vElems, v)
			} else {
				vElems = append(vElems, vDfltElem)
			}
		}
		return vpr.NewExplicitSeq(vElems, pos, info, errT)
	}
	violation.Violation(fmt.Sprintf("unexpected literal chunk %T", chunk))
	return nil
}

// genEmptySeqFunction generates, for any given type `T`:
//
//	function emptySeq_`T`(n : Int) : Seq[`T`]
//	  requires 0 <= n
//	  ensures |result| == n
//	  ensures forall i : Int :: { result[i] } 0 <= i < n ==> result[i] == dfltVal(`T`)
//	  decreases _
func (e *SequenceEncoding) genEmptySeqFunction(key emptySeqKey, ctx context.Context) *vpr.Function {
	t := key.typ
	// parameters
	nDecl := vpr.NewLocalVarDecl("n", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	iDecl := vpr.NewLocalVarDecl("i", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	// return type
	vInnerType := ctx.Typ(t)
	vResultType := vpr.NewSeqType(vInnerType)
	vResult := vpr.NewResult(vResultType, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	vResultLength := vpr.NewSeqLength(vResult, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	// default value of type `t`
	dfltElem := in.NewDfltVal(t, reporting.ParserInternalSingleton)
	vDfltElem := ctx.Expression(dfltElem).Res

	// preconditions
	pre1 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), nDecl.LocalVar(), pos, info, errT)
	}, "Sequence length might be negative")
	pre2 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), pos, info, errT)
	}, "This function is assumed to terminate")

	// postconditions
	post1 := vpr.NewEqCmp(vResultLength, nDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	vResultIndex := vpr.NewSeqIndex(vResult, iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post2 := vpr.NewForall(
		[]*vpr.LocalVarDecl{iDecl},
		[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{vResultIndex}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
		vpr.NewImplies(
			vpr.NewAnd(vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewLtCmp(iDecl.LocalVar(), nDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NewEqCmp(vResultIndex, vDfltElem, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		),
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)

	return vpr.NewFunction(
		fmt.Sprintf("%s_%s", names.EmptySequenceFunc, names.SerializeType(t)),
		[]*vpr.LocalVarDecl{nDecl},
		vResultType,
		[]vpr.Exp{pre1, pre2},
		[]vpr.Exp{post1, post2},
		rt.None[vpr.Exp](),
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)
}

// literalChunk is a chunk of a sequence literal: either an empty run of default
// values or a non-empty run of explicitly given indices.
type literalChunk interface {
	size() *big.Int
}

// emptyChunk is a run of `size` default-valued elements.
type emptyChunk struct {
	sz *big.Int
}

func newEmptyChunk(sz *big.Int) emptyChunk {
	rt.Require(sz.Sign() > 0, func() string { return "Positive size expected" })
	return emptyChunk{sz: sz}
}

func (c emptyChunk) size() *big.Int { return c.sz }

// nonEmptyChunk is a run of consecutive indices of a sequence literal.
type nonEmptyChunk struct {
	indices []*big.Int
}

func newNonEmptyChunk(indices []*big.Int) nonEmptyChunk {
	rt.Require(len(indices) != 0, func() string { return "Non-empty collection of indices expected" })
	return nonEmptyChunk{indices: indices}
}

func (c nonEmptyChunk) firstIndex() *big.Int { return c.indices[0] }

func (c nonEmptyChunk) lastIndex() *big.Int { return c.indices[len(c.indices)-1] }

func (c nonEmptyChunk) size() *big.Int {
	s := new(big.Int).Sub(c.lastIndex(), c.firstIndex())
	return s.Add(s, big.NewInt(1))
}

// groupNonEmptyChunks groups the indices according to patterns
// `false, true, true, true, ...` in the flags. For any such pattern encountered
// a new group is formed.
func groupNonEmptyChunks(indices []flaggedIndex) []nonEmptyChunk {
	var out []nonEmptyChunk
	for len(indices) > 0 {
		left := []flaggedIndex{indices[0]}
		rest := indices[1:]
		for len(rest) > 0 && rest[0].flag {
			left = append(left, rest[0])
			rest = rest[1:]
		}
		group := make([]*big.Int, len(left))
		for i, l := range left {
			group[i] = l.index
		}
		out = append(out, newNonEmptyChunk(group))
		indices = rest
	}
	return out
}

type flaggedIndex struct {
	flag  bool
	index *big.Int
}

// completeGaps inserts an emptyChunk between each pair of consecutive non-empty chunks.
func completeGaps(chunks []nonEmptyChunk) []literalChunk {
	switch len(chunks) {
	case 0:
		return nil
	case 1:
		return []literalChunk{chunks[0]}
	}
	c1, c2 := chunks[0], chunks[1]
	gap := new(big.Int).Sub(c2.firstIndex(), c1.lastIndex())
	gap.Sub(gap, big.NewInt(1))
	out := []literalChunk{c1, newEmptyChunk(gap)}
	return append(out, completeGaps(chunks[1:])...)
}

// chunkify transforms a sequence `indices` of keys used in a sequence literal into
// a list of chunks. Big gaps (at least `threshold`) between consecutive indices
// become emptyChunks; close indices are grouped into nonEmptyChunks.
//
// For example, the keys in `seq[int] { 2, 1, 5:3, 124:5, 127:9, 1000:12 }` are
// chunkified into
//
//	{ NonEmptyChunk({ 0, 1, 5 }), EmptyChunk(118), NonEmptyChunk({ 124, 127 }), EmptyChunk(872), NonEmptyChunk({ 1000 }) }
func chunkify(indices []*big.Int, length *big.Int, threshold int64) []literalChunk {
	rt.Require(length.Sign() >= 0, func() string { return "Non-negative length expected" })
	rt.Require(threshold > 0, func() string { return "Positive threshold expected" })
	thr := big.NewInt(threshold)

	sorted := make([]*big.Int, len(indices))
	copy(sorted, indices)
	sort.Slice(sorted, func(i, j int) bool { return sorted[i].Cmp(sorted[j]) < 0 })

	prependZero := func(xs []*big.Int) []*big.Int {
		if len(xs) == 0 {
			return xs
		}
		if xs[0].Sign() > 0 && xs[0].Cmp(thr) < 0 {
			return append([]*big.Int{big.NewInt(0)}, xs...)
		}
		return xs
	}

	appendLength := func(xs []*big.Int) []*big.Int {
		if len(xs) == 0 {
			return xs
		}
		last := xs[len(xs)-1]
		lastPlusOne := new(big.Int).Add(last, big.NewInt(1))
		lengthMinusOne := new(big.Int).Sub(length, big.NewInt(1))
		lastPlusThr := new(big.Int).Add(last, thr)
		if lastPlusOne.Cmp(length) < 0 && length.Cmp(lastPlusThr) < 0 {
			return append(append([]*big.Int{}, xs...), lengthMinusOne)
		}
		return xs
	}

	nonEmptyChunks := func(xs []*big.Int) []nonEmptyChunk {
		flagged := make([]flaggedIndex, len(xs))
		for i, x := range xs {
			flagged[i].index = x
			if i == 0 {
				flagged[i].flag = false
				continue
			}
			// Scala: sliding(2) window (x.head, x.last) with predicate x.last < x.head + threshold
			flagged[i].flag = xs[i].Cmp(new(big.Int).Add(xs[i-1], thr)) < 0
		}
		return groupNonEmptyChunks(flagged)
	}

	sortedIndices := prependZero(appendLength(sorted))
	if len(sortedIndices) == 0 {
		if length.Sign() == 0 {
			return nil
		}
		return []literalChunk{newEmptyChunk(length)}
	}

	var out []literalChunk
	if sortedIndices[0].Sign() > 0 {
		out = append(out, newEmptyChunk(sortedIndices[0]))
	}
	out = append(out, completeGaps(nonEmptyChunks(sortedIndices))...)
	lastIdx := sortedIndices[len(sortedIndices)-1]
	lastPlusOne := new(big.Int).Add(lastIdx, big.NewInt(1))
	if lastPlusOne.Cmp(length) < 0 {
		suffix := new(big.Int).Sub(length, lastIdx)
		suffix.Sub(suffix, big.NewInt(1))
		out = append(out, newEmptyChunk(suffix))
	}
	return out
}
