// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/maps/MapEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - The super-calls guard on the overridden `typ(ctx).isDefinedAt(t)`; NewMapEncoding passes this
//     encoding as Self so that they see MapEncoding.Typ.
//   - The hooks take combinators.Context, as TypeEncoding declares them; the `ctx.X` patterns and the
//     translation of subterms use the full translator context behind it.
//   - Scala `e :: ctx.Map(keys, values) / m` is context.MatchMap(ctx, e.GetTyp()) together with
//     e.GetTyp().GetAddressability().
//   - Scala `withSrc(vpr.X(a), n)` is vpr.NewX(a, pos, info, errT) with the metadata of n.
package maps

import (
	"math/big"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// MapEncoding is the leaf type encoding for Gobra's Go map type.
//
// Unlike slices, maps are not thread-safe; thus, all concurrent accesses to maps
// must be synchronized. In particular, assigning to different indices of a slice
// cannot occur in parallel. Besides, obtaining the length of a map requires read
// permissions because maps may change in size unlike slices, e.g.
//
//	m := make(map[int]int)
//	go f(m) // f(m) sets m[10] to 10
//	go g(m) // where g(m) computes len(m)
//
// This encoding prevents Gobra from verifying this example, which is correct
// because it contains a race condition.
type MapEncoding struct {
	combinators.LeafTypeEncoding
    sourceMode bool // exact selected MapEncoding diagnostic owner

	underlyingMapFieldGenerator util.PrimitiveGenerator[underlyingMapFieldKey, *vpr.Field]
}

var _ combinators.LeafTypeEncoding = (*MapEncoding)(nil)

// underlyingMapFieldKey is the argument (name, k, v) of underlyingMapFieldGenerator. Equal fields that
// are generated for different keys are emitted once, as the generator collects them in a set.
type underlyingMapFieldKey struct {
	name string
	k    vpr.Type
	v    vpr.Type
}

// underlyingMapFieldPrefix is the prefix of the generated underlyingMapField names.
const underlyingMapFieldPrefix = "underlyingMapField"

// NewMapEncoding constructs a MapEncoding with its underlyingMapField generator.
func NewMapEncoding() *MapEncoding {return newMapEncoding(false)}
// Select only the actual source make-map diagnostic guard; the
// underlying field generator remains constructed at its original slot.
func NewScopedSourceMapEncoding()*MapEncoding{return newMapEncoding(true)}
func newMapEncoding(sourceMode bool)*MapEncoding{
	e := &MapEncoding{sourceMode:sourceMode}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	e.underlyingMapFieldGenerator = util.NewSimpleGenerator(func(key underlyingMapFieldKey) (*vpr.Field, []vpr.Member) {
		f := vpr.NewField(key.name, vpr.NewMapType(key.k, key.v), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		return f, []vpr.Member{f}
	})
	return e
}

// mapContext recovers the complete translator context from the subset that TypeEncoding methods
// take. The translator only ever passes a context.Context; anything else is a violation.
func mapContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		gobrautil.Violation("map encoding applied to an incomplete translator context")
	}
	return ctx
}

// mapMeta is Scala `val (pos, info, errT) = n.vprMeta`.
func mapMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

// freshName is Scala ctx.freshNames.next() on the (infinite) fresh-name iterator.
func freshName(ctx context.Context) string {
	name, ok := ctx.FreshNames().Next()
	if !ok {
		gobrautil.Violation("fresh name iterator exhausted")
	}
	return name
}

// then is a Scala generator `_ <- w` that is followed by next.
func then[R any](w util.CodeWriter[util.Unit], next func() util.CodeWriter[R]) util.CodeWriter[R] {
	return util.FlatMap(w, func(util.Unit) util.CodeWriter[R] { return next() })
}

// mapType is the Viper type of exclusive maps: nil is an admissible value for maps.
var mapType vpr.Type = vpr.Ref

// Finalize registers the generated underlyingMapField members.
func (e *MapEncoding) Finalize(addMemberFn func(vpr.Member)) {
	e.underlyingMapFieldGenerator.Finalize(addMemberFn)
}

// Typ translates a type into a Viper type.
// Both Exclusive and Shared maps are encoded as vpr.Ref because nil is an admissible value for maps.
func (e *MapEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
	ctx := mapContext(leafCtx)
	return util.NewPartialFunction(
		func(x in.Type) bool {
			x, _ = context.MatchAddressability(x)
			_, _, ok := context.MatchMap(ctx, x)
			return ok
		},
		func(x in.Type) vpr.Type {
			x, m := context.MatchAddressability(x)
			if _, _, ok := context.MatchMap(ctx, x); !ok {
				panic(rt.NewMatchError(x))
			}
			if m == theory.Exclusive {
				return mapType
			}
			return vpr.Ref
		},
	)
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
//	R[ nil(map[K]V°) ] -> null
//	R[ dflt(map[K]V°) ] -> null
//	R[ len(e: map[K]V) ] -> [ e ] == null? 0 : | getCorrespondingMap([ e ]) |
//	R[ (e: map[K]V)[idx] ] -> [ e ] == null? [ dflt(V) ] : goMapLookup(e[idx])
//	R[ keySet(e: map[K]V) ] -> [ e ] == null? 0 : MapDomain(getCorrespondingMap([ e ]))
//	R[ valueSet(e: map[K]V) ] -> [ e ] == null? 0 : MapRange(getCorrespondingMap([ e ]))
//	R[ k in (e: map[K]V) ] -> [ e ] == null? false : MapContains([ k ], getCorrespondingMap([ e ]))
//	R[ dict(e: map[K]V) ] -> getCorrespondingMap([ e ])
func (e *MapEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := mapContext(leafCtx)
	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		switch n := x.(type) {
		case *in.DfltVal, *in.NilLit:
			if _, _, ok := context.MatchMap(ctx, x.GetTyp()); ok && x.GetTyp().GetAddressability() == theory.Exclusive {
				return util.UnitWriter[util.CodeKind](vpr.Exp(combinators.WithSrc(vpr.NewNullLit, x))), true
			}

		case *in.Length:
			if keys, values, ok := context.MatchMap(ctx, n.Exp.GetTyp()); ok {
				pos, info, errT := mapMeta(n)
				// Encodes
				// [ len(m) ] -> [ m ] == null? 0 : | getCorrespondingMap([m]) |
				return util.FlatMap(ctx.Expression(n.Exp), func(vE vpr.Exp) util.CodeWriter[vpr.Exp] {
					return util.Map(e.getCorrespondingMap(n.Exp, keys, values, ctx), func(correspondingMap *vpr.FieldAccess) vpr.Exp {
						return vpr.NewCondExp(
							vpr.NewEqCmp(vE, vpr.NewNullLit(pos, info, errT), pos, info, errT),
							vpr.NewIntLit(big.NewInt(0), pos, info, errT),
							vpr.NewMapCardinality(correspondingMap, pos, info, errT),
							pos, info, errT)
					})
				}), true
			}

		case *in.IndexedExp:
			if _, _, ok := context.MatchMap(ctx, n.Base.GetTyp()); ok {
				return util.Map(e.goMapLookup(n, ctx), func(p mapLookupResult) vpr.Exp { return p.value }), true
			}

		case *in.Contains:
			if keys, values, ok := context.MatchMap(ctx, n.Right.GetTyp()); ok {
				return util.FlatMap(ctx.Expression(n.Right), func(mapVpr vpr.Exp) util.CodeWriter[vpr.Exp] {
					return util.FlatMap(ctx.Expression(n.Left), func(keyVpr vpr.Exp) util.CodeWriter[vpr.Exp] {
						return util.FlatMap(checkKeyComparability(n.Left, ctx), func(isComp vpr.Exp) util.CodeWriter[vpr.Exp] {
							return util.FlatMap(e.getCorrespondingMap(n.Right, keys, values, ctx), func(correspondingMap *vpr.FieldAccess) util.CodeWriter[vpr.Exp] {
								nilTest := mapNilTest(mapVpr, n)
								nilCase := combinators.WithSrc(vpr.NewFalseLit, n)
								contains := combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.MapContains {
									return vpr.NewMapContains(keyVpr, correspondingMap, pos, info, errT)
								}, n)
								containsExp := mapCondAt(nilTest, nilCase, contains, n)
								return util.CodeAssertExp(isComp, containsExp, comparabilityErrorT, ctx)
							})
						})
					})
				}), true
			}

		case *in.MapKeys:
			if keys, values, ok := context.MatchMap(ctx, n.Exp.GetTyp()); ok {
				return util.FlatMap(ctx.Expression(n.Exp), func(vprMap vpr.Exp) util.CodeWriter[vpr.Exp] {
					return util.Map(e.getCorrespondingMap(n.Exp, keys, values, ctx), func(correspondingMap *vpr.FieldAccess) vpr.Exp {
						domain := combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.MapDomain {
							return vpr.NewMapDomain(correspondingMap, pos, info, errT)
						}, n)
						nilTest := mapNilTest(vprMap, n)
						keyType := ctx.Typ(keys)
						nilCase := combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.EmptySet {
							return vpr.NewEmptySet(keyType, pos, info, errT)
						}, n)
						return mapCondAt(nilTest, nilCase, domain, n)
					})
				}), true
			}

		case *in.MapValues:
			if keys, values, ok := context.MatchMap(ctx, n.Exp.GetTyp()); ok {
				return util.FlatMap(ctx.Expression(n.Exp), func(vprMap vpr.Exp) util.CodeWriter[vpr.Exp] {
					return util.Map(e.getCorrespondingMap(n.Exp, keys, values, ctx), func(correspondingMap *vpr.FieldAccess) vpr.Exp {
						rangeExp := combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.MapRange {
							return vpr.NewMapRange(correspondingMap, pos, info, errT)
						}, n)
						nilTest := mapNilTest(vprMap, n)
						valueType := ctx.Typ(values)
						nilCase := combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.EmptySet {
							return vpr.NewEmptySet(valueType, pos, info, errT)
						}, n)
						return mapCondAt(nilTest, nilCase, rangeExp, n)
					})
				}), true
			}

		case *in.MapConversion:
			if keys, values, ok := context.MatchMap(ctx, n.Expr.GetTyp()); ok {
				return util.Map(e.getCorrespondingMap(n.Expr, keys, values, ctx), func(m *vpr.FieldAccess) vpr.Exp { return m }), true
			}
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}

// mapNilTest mirrors the nested withSrc calls on NullLit and EqCmp.
func mapNilTest(vprMap vpr.Exp, src in.Node) *vpr.EqCmp {
	null := combinators.WithSrc(vpr.NewNullLit, src)
	return combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.EqCmp {
		return vpr.NewEqCmp(vprMap, null, pos, info, errT)
	}, src)
}

// mapCondAt is the outer withSrc on CondExp after its three arguments are available.
func mapCondAt(cond, nilCase, otherwise vpr.Exp, src in.Node) *vpr.CondExp {
	return combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.CondExp {
		return vpr.NewCondExp(cond, nilCase, otherwise, pos, info, errT)
	}, src)
}

// TriggerExpr encodes expressions when they occur as the top-level expression in a trigger.
// Notice that using the expression encoding for the following triggers,
// results in ill-formed triggers at the Viper level (e.g., because
// they have ternary operations).
//
//	{ m[i] } -> { getCorrespondingMap([ m ])[ [ i ] ] }
//	{ k in m } -> { [ k ] in getCorrespondingMap([ m ]) }
//	{ k in domain(m) } -> { [ k ] in domain(getCorrespondingMap([ m ])) }
//	{ k in range(m) } -> { [ k ] in range(getCorrespondingMap([ m ])) }
func (e *MapEncoding) TriggerExpr(leafCtx combinators.Context) util.PartialFunction[in.TriggerExpr, util.CodeWriter[vpr.Exp]] {
    // Scala default(super.triggerExpr(ctx)){ cases } evaluates the super
    // partial function once and gives the new cases priority.
    inherited:=e.LeafTypeEncoding.TriggerExpr(leafCtx)
    cases:=&mapTriggerPartialFunction{encoding:e,ctx:mapContext(leafCtx)}
    return util.PartialFunctionOrElse(cases,inherited)
}

type mapTriggerCase uint8
const (
    triggerMapLookup mapTriggerCase=iota
    triggerMapContains
    triggerMapDomainContains
    triggerMapRangeContains
)
type mapTriggerMatch struct {
    branch mapTriggerCase
    src in.Node
    arg,m in.Expr
    keys,values in.Type
}
type mapTriggerPartialFunction struct {
    encoding *MapEncoding
    ctx context.Context
}

// MapEncoding.scala:144–176. Try the four source cases in order.
// Capture the successful map extractor's keys and values for the body.
func (p *mapTriggerPartialFunction) match(x in.TriggerExpr) (mapTriggerMatch,bool) {
    onMap:=func(branch mapTriggerCase,src in.Node,arg,m in.Expr)(mapTriggerMatch,bool) {
        keys,values,ok:=context.MatchMap(p.ctx,m.GetTyp())
        if !ok {return mapTriggerMatch{},false}
        return mapTriggerMatch{branch:branch,src:src,arg:arg,m:m,keys:keys,values:values},true
    }
    switch l:=x.(type) {
    case *in.IndexedExp:
        return onMap(triggerMapLookup,l,l.Index,l.Base)
    case *in.Contains:
        if matched,ok:=onMap(triggerMapContains,l,l.Left,l.Right);ok{return matched,true}
        switch set:=l.Right.(type) {
        case *in.MapKeys: return onMap(triggerMapDomainContains,l,l.Left,set.Exp)
        case *in.MapValues: return onMap(triggerMapRangeContains,l,l.Left,set.Exp)
        }
    }
    return mapTriggerMatch{},false
}
func (p *mapTriggerPartialFunction) IsDefinedAt(x in.TriggerExpr) bool {
    _,ok:=p.match(x)
    return ok
}
func (p *mapTriggerPartialFunction) ApplyOrElse(x in.TriggerExpr,fallback func(in.TriggerExpr)util.CodeWriter[vpr.Exp]) util.CodeWriter[vpr.Exp] {
    m,ok:=p.match(x)
    if !ok { return fallback(x) }
    return util.FlatMap(p.ctx.Expression(m.arg),func(vArg vpr.Exp)util.CodeWriter[vpr.Exp] {
        return util.Map(p.encoding.getCorrespondingMap(m.m,m.keys,m.values,p.ctx),func(correspondingMap *vpr.FieldAccess)vpr.Exp {
            switch m.branch {
            case triggerMapLookup:
                pos,info,errT:=mapMeta(m.src)
                return vpr.NewMapLookup(correspondingMap,vArg,pos,info,errT)
            case triggerMapContains:
                pos,info,errT:=mapMeta(m.src)
                return vpr.NewMapContains(vArg,correspondingMap,pos,info,errT)
            case triggerMapDomainContains:
                domain:=combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.MapDomain {
                    return vpr.NewMapDomain(correspondingMap,pos,info,errT)
                },m.src)
                return combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.AnySetContains{
                    return vpr.NewAnySetContains(vArg,domain,pos,info,errT)
                },m.src)
            case triggerMapRangeContains:
                rangeExp:=combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.MapRange{
                    return vpr.NewMapRange(correspondingMap,pos,info,errT)
                },m.src)
                return combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.AnySetContains{
                    return vpr.NewAnySetContains(vArg,rangeExp,pos,info,errT)
                },m.src)
            }
            panic("unreachable map trigger case")
        })
    })
}
func (p *mapTriggerPartialFunction) Apply(x in.TriggerExpr) util.CodeWriter[vpr.Exp] {
    return p.ApplyOrElse(x,func(y in.TriggerExpr)util.CodeWriter[vpr.Exp]{panic(rt.NewMatchError(y))})
}
func (p *mapTriggerPartialFunction) Lift() func(in.TriggerExpr)(util.CodeWriter[vpr.Exp],bool) {
    return func(x in.TriggerExpr)(util.CodeWriter[vpr.Exp],bool) {
        defined:=true
        result:=p.ApplyOrElse(x,func(in.TriggerExpr)util.CodeWriter[vpr.Exp]{defined=false;return util.CodeWriter[vpr.Exp]{}})
        return result,defined
    }
}

// Statement encodes the allocation of a new map
//
//	[r := make(map[T1]T2, n)] ->
//	  asserts 0 <= [n]
//	  var a Ref := new(underlyingMapField)
//	  inhales len(m) == 0, where m is the underlying map of a
//	  [r] := a
//
//	[v, ok := exp[idx] ->
//	   var res [T1]
//	   var ok' Bool
//	   let (lookupVal, okCond) be the result of goMapLookup(exp[idx])
//	   res := lookupVal
//	   ok' := okCond
//	   [v] := res
//	   [ok] := ok'
//
//	R[ map[K]V { idx1: v1 ... idxn: vn } ] ->
//	   e s.t. getCorrespondingMap(e) == { [idx1]: [v1] ... [idxn]: [vn] } (also checks that the values of keys are all
//	   distinct and throws an error if not)
func (e *MapEncoding) Statement(leafCtx combinators.Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	ctx := mapContext(leafCtx)
	return rt.OrElse(func(x in.Stmt) (util.CodeWriter[vpr.Stmt], bool) {
		switch n := x.(type) {
		case *in.MakeMap:
			return e.makeMap(n, ctx), true
		case *in.SafeMapLookup:
			return e.safeMapLookup(n, ctx), true
		case *in.NewMapLit:
			return e.newMapLit(n, ctx), true
		}
		return util.CodeWriter[vpr.Stmt]{}, false
	}, e.LeafTypeEncoding.Statement(leafCtx))
}

// makeMap is the in.MakeMap case of Statement.
func (e *MapEncoding) makeMap(makeStmt *in.MakeMap, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	type stmtWriter = util.CodeWriter[vpr.Stmt]

	pos, info, errT := mapMeta(makeStmt)
	t := makeStmt.TypeParam
	keys, values := t.Keys, t.Values

	// Runtime check asserting 0 <= [n]
	var runtimeCheck []util.CodeWriter[vpr.Stmt]
	if makeStmt.InitialSpaceArg.Defined {
		runtimeCheck = append(runtimeCheck, util.Map(ctx.Expression(makeStmt.InitialSpaceArg.Value), func(nVpr vpr.Exp) vpr.Stmt {
			runtimeCheckExp := vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), pos, info, errT), nVpr, pos, info, errT)
			return vpr.NewExhale(runtimeCheckExp, pos, info, errT)
		}))
	}

	return util.CodeSeqn(util.FlatMap(util.SequenceWriters(runtimeCheck), func(checks []vpr.Stmt) stmtWriter {
		return then(util.CodeWrite(checks...), func() stmtWriter {
			checkErrorT := util.UnitWriter[util.CodeKind](util.Unit{})
			if len(checks) != 0 {
				checkErrorT = util.CodeErrorT(func(err vpr.VerificationError) (reporting.VerificationError, bool) {
					failed, ok := err.(*vpr.ExhaleFailed)
                    if e.sourceMode{
                        // MapEncoding.scala220: pattern Source(info)
                        // before the guard's actual checks(0) read.
                        if !ok{return nil,false}
                        info,known:=reporting.Source(failed.OffendingNode())
                        if !known||!reporting.ScopedSourceCausedBy(failed,checks[0]){return nil,false}
                        return reporting.NewMapMakePreconditionError(info),true
                    }
					if !ok || !reporting.CausedBy(failed, checks[0]) {
						return nil, false
					}
					info, ok := reporting.Source(failed.OffendingNode())
					if !ok {
						return nil, false
					}
					return reporting.NewMapMakePreconditionError(info), true
				})
			}
			return then(checkErrorT, func() stmtWriter {
				mapVar := in.NewLocalVar(freshName(ctx), t.WithAddressability(theory.Exclusive), makeStmt.GetInfo())
				mapVarVpr := ctx.Variable(mapVar)
				return then(util.CodeLocal(mapVarVpr), func() stmtWriter {
					return util.FlatMap(e.getCorrespondingMap(mapVar, keys, values, ctx), func(correspondingMap *vpr.FieldAccess) stmtWriter {
						newStmt := vpr.NewNewStmt(mapVarVpr.LocalVar(), []*vpr.Field{e.underlyingMapField(ctx, keys, values)}, pos, info, errT)
						return then(util.CodeWrite(newStmt), func() stmtWriter {
							emptyMap := vpr.NewEmptyMap(ctx.Typ(keys), ctx.Typ(values), pos, info, errT)
							inhale := vpr.NewInhale(vpr.NewEqCmp(correspondingMap, emptyMap, pos, info, errT), pos, info, errT)
							return then(util.CodeWrite(inhale), func() stmtWriter {
								return ctx.Assignment(in.NewAssigneeVar(makeStmt.Target), mapVar, makeStmt)
							})
						})
					})
				})
			})
		})
	}))
}

// safeMapLookup is the in.SafeMapLookup case of Statement.
func (e *MapEncoding) safeMapLookup(l *in.SafeMapLookup, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	type stmtWriter = util.CodeWriter[vpr.Stmt]

	pos, info, errT := mapMeta(l)
	indexedExp := l.MapLookup
	res := in.NewLocalVar(freshName(ctx), indexedExp.GetTyp().WithAddressability(theory.Exclusive), l.GetInfo())
	vprRes := ctx.Variable(res)
	ok := in.NewLocalVar(freshName(ctx), in.NewBoolT(theory.Exclusive), l.GetInfo())
	vprOk := ctx.Variable(ok)

	return util.CodeSeqn(then(util.CodeLocal(vprRes), func() stmtWriter {
		return then(util.CodeLocal(vprOk), func() stmtWriter {
			return util.FlatMap(e.goMapLookup(indexedExp, ctx), func(lookup mapLookupResult) stmtWriter {
				lookupValAss := vpr.NewLocalVarAssign(vprRes.LocalVar(), lookup.value, pos, info, errT)
				okAss := vpr.NewLocalVarAssign(vprOk.LocalVar(), lookup.contained, pos, info, errT)
				return then(util.CodeWrite(okAss, lookupValAss), func() stmtWriter {
					return util.FlatMap(ctx.Assignment(in.NewAssigneeVar(l.ResTarget), res, l), func(resAss vpr.Stmt) stmtWriter {
						return then(util.CodeWrite(resAss), func() stmtWriter {
							return ctx.Assignment(in.NewAssigneeVar(l.SuccessTarget), ok, l)
						})
					})
				})
			})
		})
	}))
}

// newMapLit is the in.NewMapLit case of Statement.
func (e *MapEncoding) newMapLit(lit *in.NewMapLit, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	type stmtWriter = util.CodeWriter[vpr.Stmt]

	pos, info, errT := mapMeta(lit)
	res := in.NewLocalVar(freshName(ctx), lit.GetTyp().WithAddressability(theory.Exclusive), lit.GetInfo())
	vRes := ctx.Variable(res)

	maplets := make([]util.CodeWriter[*vpr.Maplet], len(lit.Entries))
	for i, entry := range lit.Entries {
		key, value := entry.F0, entry.F1
		maplets[i] = util.FlatMap(ctx.Expression(key), func(kVpr vpr.Exp) util.CodeWriter[*vpr.Maplet] {
			return util.FlatMap(checkKeyComparability(key, ctx), func(isCompKey vpr.Exp) util.CodeWriter[*vpr.Maplet] {
				// key must be comparable
				return util.FlatMap(util.CodeAssertExp(isCompKey, kVpr, comparabilityErrorT, ctx), func(k vpr.Exp) util.CodeWriter[*vpr.Maplet] {
					return util.Map(ctx.Expression(value), func(v vpr.Exp) *vpr.Maplet { return vpr.NewMaplet(k, v, pos, info, errT) })
				})
			})
		})
	}

	return util.FlatMap(util.SequenceWriters(maplets), func(mapletList []*vpr.Maplet) stmtWriter {
		var underlyingMapW util.CodeWriter[vpr.Exp]
		if len(mapletList) != 0 {
			// silver assumes that the argument of ExplicitMap is not empty
			keySeq := make([]vpr.Exp, len(mapletList))
			elems := make([]vpr.Exp, len(mapletList))
			for i, maplet := range mapletList {
				keySeq[i], elems[i] = maplet.Key(), maplet
			}
			// checks whether all keys are distinct
			checkAllDiffKeys := vpr.NewEqCmp(
				vpr.NewAnySetCardinality(vpr.NewExplicitSet(keySeq, pos, info, errT), pos, info, errT),
				vpr.NewSeqLength(vpr.NewExplicitSeq(keySeq, pos, info, errT), pos, info, errT),
				pos, info, errT,
			)
			underlyingMapW = util.CodeAssertExp(checkAllDiffKeys, vpr.NewExplicitMap(elems, pos, info, errT), repeatedKeyErrorT, ctx)
		} else {
			underlyingMapW = util.UnitWriter[util.CodeKind](vpr.Exp(vpr.NewEmptyMap(ctx.Typ(lit.Keys), ctx.Typ(lit.Values), pos, info, errT)))
		}
		return util.FlatMap(underlyingMapW, func(underlyingMap vpr.Exp) stmtWriter {
			return then(util.CodeLocal(vRes), func() stmtWriter {
				return util.FlatMap(e.getCorrespondingMap(res, lit.Keys, lit.Values, ctx), func(correspondingMap *vpr.FieldAccess) stmtWriter {
					// inhale acc(res.underlyingMapField)
                    var inhaleAcc *vpr.Inhale
                    if e.sourceMode {
                        location:=vpr.NewFieldAccess(vRes.LocalVar(),e.underlyingMapField(ctx,lit.Keys,lit.Values),pos,info,errT)
                        permission:=vpr.NewFullPerm(pos,info,errT)
                        access,known:=vpr.ScopedSourceNewFieldAccessPredicateSome(location,permission,pos,info,errT)
                        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source map literal permission Option"})}
                        inhaleAcc=vpr.NewInhale(access,pos,info,errT)
                    }else{
					inhaleAcc = vpr.NewInhale(
						vpr.NewFieldAccessPredicate(
							vpr.NewFieldAccess(vRes.LocalVar(), e.underlyingMapField(ctx, lit.Keys, lit.Values), pos, info, errT),
							rt.Some[vpr.Exp](vpr.NewFullPerm(pos, info, errT)),
							pos, info, errT,
						),
						pos, info, errT,
					)
                    }
					// inhale getCorrespondingMap(res) == underlyingMap; recall that underlyingMap == ExplicitMap(mapletList)
					inhaleEq := vpr.NewInhale(vpr.NewEqCmp(underlyingMap, correspondingMap, pos, info, errT), pos, info, errT)
					return then(util.CodeWrite(inhaleAcc, inhaleEq), func() stmtWriter {
						return ctx.Assignment(in.NewAssigneeVar(lit.Target), res, lit)
					})
				})
			})
		})
	})
}

// IsComparable encodes whether a value is comparable or not. Maps are never comparable.
func (e *MapEncoding) IsComparable(leafCtx combinators.Context) rt.PF[in.Expr, util.Either[bool, util.CodeWriter[vpr.Exp]]] {
	ctx := mapContext(leafCtx)
	return func(x in.Expr) (util.Either[bool, util.CodeWriter[vpr.Exp]], bool) {
		if _, _, ok := context.MatchMap(ctx, x.GetTyp()); !ok {
			return util.Either[bool, util.CodeWriter[vpr.Exp]]{}, false
		}
		return util.Left[bool, util.CodeWriter[vpr.Exp]](false), true
	}
}

// Assignment encodes an assignment.
//
//	[ mapExp[idx] = newVal ] ->
//	    var m: Map[ [k], [v] ]
//	    m = [mapExp].underlyingMapField
//	    [mapExp].underlyingMapField := m[ [idx] = [newVal] ]
func (e *MapEncoding) Assignment(leafCtx combinators.Context) rt.PF[rt.Tuple3[in.Assignee, in.Expr, in.Node], util.CodeWriter[vpr.Stmt]] {
	type stmtWriter = util.CodeWriter[vpr.Stmt]

	ctx := mapContext(leafCtx)
	return rt.OrElse(func(x rt.Tuple3[in.Assignee, in.Expr, in.Node]) (stmtWriter, bool) {
		rhs, src := x.F2, x.F3
		indexed, ok := in.AssigneeOp(x.F1).(*in.IndexedExp)
		if !ok {
			return stmtWriter{}, false
		}
		m, idx := indexed.Base, indexed.Index
		keys, values, ok := context.MatchMap(ctx, m.GetTyp())
		if !ok {
			return stmtWriter{}, false
		}
		pos, info, errT := mapMeta(src)
		return util.CodeSeqn(util.FlatMap(checkKeyComparability(idx, ctx), func(isCompKey vpr.Exp) stmtWriter {
			// key must be comparable
			return then(util.CodeAssertStmtInContext(ctx,isCompKey, comparabilityErrorT), func() stmtWriter {
				return util.FlatMap(ctx.Expression(rhs), func(vRhs vpr.Exp) stmtWriter {
					return util.FlatMap(ctx.Expression(idx), func(vIdx vpr.Exp) stmtWriter {
						return util.Map(e.getCorrespondingMap(m, keys, values, ctx), func(correspondingMapM *vpr.FieldAccess) vpr.Stmt {
							return vpr.NewFieldAssign(correspondingMapM, vpr.NewMapUpdate(correspondingMapM, vIdx, vRhs, pos, info, errT), pos, info, errT)
						})
					})
				})
			})
		})), true
	}, e.LeafTypeEncoding.Assignment(leafCtx))
}

// Assertion encodes assertions.
//
//	[acc(m: map[K]V, perm)] -> acc([m].underlyingMapField, [perm])
func (e *MapEncoding) Assertion(leafCtx combinators.Context) rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]] {
	ctx := mapContext(leafCtx)
	return rt.OrElse(func(x in.Assertion) (util.CodeWriter[vpr.Exp], bool) {
		n, ok := x.(*in.Access)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		acc, ok := n.E.(*in.AccessibleExprAccess)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
        if e.sourceMode{
            exp,perm:=acc.Op,n.P
            keys,values,matched:=context.MatchMap(ctx,exp.GetTyp())
            if !matched{return util.CodeWriter[vpr.Exp]{},false}
            pos,info,errT:=mapMeta(n)
            return util.FlatMap(ctx.Expression(exp),func(vE vpr.Exp)util.CodeWriter[vpr.Exp]{
                return util.Map(ctx.Expression(perm),func(vP vpr.Exp)vpr.Exp{
                    loc:=vpr.NewFieldAccess(vE,e.underlyingMapField(ctx,keys,values),pos,info,errT)
                    result,known:=vpr.ScopedSourceNewFieldAccessPredicateSome(loc,vP,pos,info,errT)
                    if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source map assertion permission Option"})}
                    return result
                })
            }),true
        }
		keys, values, ok := context.MatchMap(ctx, acc.Op.GetTyp())
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		pos, info, errT := mapMeta(n)
		return util.FlatMap(ctx.Expression(acc.Op), func(vE vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.Map(ctx.Expression(n.P), func(vP vpr.Exp) vpr.Exp {
				return vpr.NewFieldAccessPredicate(
					vpr.NewFieldAccess(vE, e.underlyingMapField(ctx, keys, values), pos, info, errT),
					rt.Some(vP),
					pos, info, errT,
				)
			})
		}), true
	}, e.LeafTypeEncoding.Assertion(leafCtx))
}

// getCorrespondingMap builds the expression `[exp].underlyingMapField`.
func (e *MapEncoding) getCorrespondingMap(exp in.Expr, keys, values in.Type, ctx context.Context) util.CodeWriter[*vpr.FieldAccess] {
	return util.Map(ctx.Expression(exp), func(vExp vpr.Exp) *vpr.FieldAccess {
		field := e.underlyingMapField(ctx, keys, values)
		pos, info, errT := mapMeta(exp)
		return vpr.NewFieldAccess(vExp, field, pos, info, errT)
	})
}

// goMapContains builds the expression `idx in Domain(vprMap)`.
func goMapContains(vprMap vpr.Exp, idx vpr.Exp, src in.Node) vpr.Exp {
	domain := combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.MapDomain {
		return vpr.NewMapDomain(vprMap, pos, info, errT)
	}, src)
	return combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.AnySetContains {
		return vpr.NewAnySetContains(idx, domain, pos, info, errT)
	}, src)
}

// mapLookupResult is the Scala tuple (lookupResCheckComp, containsExp) of goMapLookup.
type mapLookupResult struct {
	value     vpr.Exp
	contained vpr.Exp
}

// goMapLookup computes the result of looking up a value in an indexed expression and a bool
// expression asserting whether the key is in the map.
func (e *MapEncoding) goMapLookup(l *in.IndexedExp, ctx context.Context) util.CodeWriter[mapLookupResult] {
	type resultWriter = util.CodeWriter[mapLookupResult]

	exp, idx := l.Base, l.Index
	keys, values, ok := context.MatchMap(ctx, exp.GetTyp())
	if !ok {
		gobrautil.Violation("unexpected case reached")
	}
	return util.FlatMap(ctx.Expression(idx), func(vIdx vpr.Exp) resultWriter {
		return util.FlatMap(checkKeyComparability(idx, ctx), func(isComp vpr.Exp) resultWriter {
			return util.FlatMap(ctx.Expression(in.NewDfltVal(values, l.GetInfo())), func(vDflt vpr.Exp) resultWriter {
				return util.FlatMap(ctx.Expression(exp), func(mapVpr vpr.Exp) resultWriter {
					return util.FlatMap(e.getCorrespondingMap(exp, keys, values, ctx), func(correspondingMap *vpr.FieldAccess) resultWriter {
						nilTest := mapNilTest(mapVpr, l)
						nilCase := combinators.WithSrc(vpr.NewFalseLit, l)
						contains := goMapContains(correspondingMap, vIdx, l)
						containsExp := mapCondAt(nilTest, nilCase, contains, l)
						lookup := combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.MapLookup {
							return vpr.NewMapLookup(correspondingMap, vIdx, pos, info, errT)
						}, l)
						lookupRes := mapCondAt(containsExp, lookup, vDflt, l)
						return util.Map(util.CodeAssertExp(isComp, lookupRes, comparabilityErrorT, ctx), func(lookupResCheckComp vpr.Exp) mapLookupResult {
							return mapLookupResult{value: lookupResCheckComp, contained: containsExp}
						})
					})
				})
			})
		})
	})
}

// internalMemberName builds `prefix$K$V` with the serialized key and value types.
func internalMemberName(prefix string, k, v in.Type) string {
	return prefix + "$" + names.SerializeType(k) + "$" + names.SerializeType(v)
}

// underlyingMapField returns the field of the corresponding map type.
func (e *MapEncoding) underlyingMapField(ctx context.Context, k, v in.Type) *vpr.Field {
	name := internalMemberName(underlyingMapFieldPrefix, k, v)
	vprK := ctx.Typ(k)
	vprV := ctx.Typ(v)
	return e.underlyingMapFieldGenerator.Apply(underlyingMapFieldKey{name: name, k: vprK, v: vprV})
}

// checkKeyComparability returns the condition under which a map key is comparable.
func checkKeyComparability(key in.Expr, ctx context.Context) util.CodeWriter[vpr.Exp] {
	isComp := ctx.IsComparable(key)
	pos, info, errT := mapMeta(key)
	isComparable, isLeft := isComp.Left()
	switch {
	case !isLeft:
		return isComp.Right()
	case isComparable:
		return util.UnitWriter[util.CodeKind](vpr.Exp(vpr.NewTrueLit(pos, info, errT)))
	default:
		return util.UnitWriter[util.CodeKind](vpr.Exp(vpr.NewFalseLit(pos, info, errT)))
	}
}

// comparabilityErrorT reports a failed comparability check of a map key.
func comparabilityErrorT(info util.VerifierInfo, reason util.ErrorReason) reporting.VerificationError {
	if _, ok := reason.(*vpr.AssertionFalse); !ok {
		gobrautil.Violation("unexpected case reached")
	}
	return reporting.NewAssertError(info).DueTo(reporting.NewKeyNotComparableReason(info))
}

// repeatedKeyErrorT reports repeated keys in a map literal.
func repeatedKeyErrorT(info util.VerifierInfo, reason util.ErrorReason) reporting.VerificationError {
	if _, ok := reason.(*vpr.AssertionFalse); !ok {
		gobrautil.Violation("unexpected case reached")
	}
	return reporting.NewAssertError(info).DueTo(reporting.NewRepeatedMapKeyReason(info))
}
