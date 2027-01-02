// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/interfaces/InterfaceEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - The super-calls guard on the overridden `typ(ctx).isDefinedAt(t)`; NewInterfaceEncoding passes
//     this encoding as Self so that they see InterfaceEncoding.Typ.
//   - in.Type and in.PredicateProxy have no structural equality for Go maps. toInterface functions are
//     therefore found with in.EqualTypes, and predicate families are keyed by the constructor arguments.
//   - Finalize emits the typeOf functions in the traversal order of Scala's immutable
//     typeOfWithSubtypeFactFuncMap (InterfaceEncoding.scala, finalize); see scalaCollectionOrder.
//   - predicateFamilyTuple numbers families in the traversal order of Scala's immutable Sets. The
//     hashes this needs are those of Scala 2.13.18 (SyntheticMethods.scala, MurmurHash3.scala). One
//     case has no reproducible order; see scalaMPredicateSetOrder.
package interfaces

import (
	"fmt"
	"math/big"
	"slices"
	"sort"
	"strings"
	"unicode/utf16"

	in "gobra-direct/ast/ast_internal"
	itheory "gobra-direct/ast/ast_internal/theory"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
    "gobra-direct/frontend/sourcebase/scalasorted"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	gutil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

type interfaceConversion struct {
	typ      in.Type
	function *vpr.Function
}

type predicateFamilySignature struct {
	name     string
	argTypes []in.Type
}

type predicateFamilyKey struct {
	method     bool
	name       string
	uniqueName string
}

type predicateFamilies struct {
	ids        map[predicateFamilyKey]int
	members    map[int][]in.PredicateProxy
	signatures map[int]predicateFamilySignature
}

// InterfaceEncoding generates the Silver representation of Go interfaces and
// the dispatch predicates and methods that use it.
type InterfaceEncoding struct {
	combinators.LeafTypeEncoding
	interfaces InterfaceComponent
	types      TypeComponent
	poly       PolymorphValueComponent
	utils      InterfaceUtils

	genMembers                 []vpr.Member
	conversions                []interfaceConversion
	typeOfWithSubtypeFactFuncs map[string]*vpr.Function
	typeOfWithSubtypeFactNames []string // keys of typeOfWithSubtypeFactFuncs in insertion order
	comparableFunc             *vpr.DomainFunc
	predicates                 map[int]*vpr.Predicate
	genPredicates              []*vpr.Predicate
	families                   *predicateFamilies
    scopedFamilies *scopedFamilyTuple
    scopedFamilyOwner *in.LookupTable
}

var _ combinators.LeafTypeEncoding = (*InterfaceEncoding)(nil)

func NewInterfaceEncoding() *InterfaceEncoding {
	interfaces := InterfaceComponentImpl{}
	types := NewTypeComponentImpl()
	poly := NewPolymorphValueComponentImplFromComponents(interfaces, types)
	e := &InterfaceEncoding{
		interfaces: interfaces, types: types, poly: poly,
		utils:                      InterfaceUtils{Interfaces: interfaces, Types: types, Poly: poly},
		typeOfWithSubtypeFactFuncs: make(map[string]*vpr.Function),
		predicates:                 make(map[int]*vpr.Predicate),
	}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

func (e *InterfaceEncoding) Finalize(addMemberFn func(vpr.Member)) {
	e.poly.Finalize(addMemberFn)
	e.types.Finalize(addMemberFn)
	for i := len(e.conversions) - 1; i >= 0; i-- {
		addMemberFn(e.conversions[i].function)
	}
	for i := len(e.genMembers) - 1; i >= 0; i-- {
		addMemberFn(e.genMembers[i])
	}
	// typeOfWithSubtypeFactFuncMap.values foreach addMemberFn
	hashes := make([]int32, len(e.typeOfWithSubtypeFactNames))
	for i, name := range e.typeOfWithSubtypeFactNames {
		hashes[i] = scalaStringHash(name)
	}
	for _, i := range scalaCollectionOrder(hashes) {
		addMemberFn(e.typeOfWithSubtypeFactFuncs[e.typeOfWithSubtypeFactNames[i]])
	}
	for i := len(e.genPredicates) - 1; i >= 0; i-- {
		addMemberFn(e.genPredicates[i])
	}
}

// scalaCollectionOrder returns the positions, in insertion order, of the elements of a Scala 2.13
// immutable Set or Map in the order in which it is traversed. hashes are the elements' `##`.
// Set1..Set4 and Map1..Map4 traverse in insertion order; HashSet and HashMap traverse their CHAMP
// trie, where a node's own elements precede those of its child nodes.
func scalaCollectionOrder(hashes []int32) []int {
	positions := make([]int, len(hashes))
	for i := range positions {
		positions[i] = i
	}
	if len(hashes) <= 4 {
		return positions
	}
	improved := make([]uint32, len(hashes))
	for i, hash := range hashes {
		// scala.collection.Hashing.improve
		h := uint32(hash)
		h += ^(h << 9)
		h ^= h >> 14
		h += h << 4
		improved[i] = h ^ h>>10
	}
	order := make([]int, 0, len(hashes))
	var visit func([]int, uint)
	visit = func(node []int, shift uint) {
		if shift >= 32 {
			// hash collision node: insertion order
			order = append(order, node...)
			return
		}
		var buckets [32][]int
		for _, i := range node {
			b := improved[i] >> shift & 31
			buckets[b] = append(buckets[b], i)
		}
		for _, bucket := range buckets {
			if len(bucket) == 1 {
				order = append(order, bucket[0])
			}
		}
		for _, bucket := range buckets {
			if len(bucket) > 1 {
				visit(bucket, shift+5)
			}
		}
	}
	visit(positions, 0)
	return order
}

// scalaStringHash is String.hashCode, over UTF-16 code units.
func scalaStringHash(s string) int32 {
	var h int32
	for _, c := range utf16.Encode([]rune(s)) {
		h = 31*h + int32(c)
	}
	return h
}

// scalaSetOrder returns distinct elements, given in insertion order, in the order in which a Scala
// 2.13 immutable Set of them is traversed. hash is an element's `##`.
func scalaSetOrder[T any](elements []T, hash func(T) int32) []T {
	if len(elements) <= 4 {
		return elements
	}
	hashes := make([]int32, len(elements))
	for i, element := range elements {
		hashes[i] = hash(element)
	}
	ordered := make([]T, 0, len(elements))
	for _, i := range scalaCollectionOrder(hashes) {
		ordered = append(ordered, elements[i])
	}
	return ordered
}

// The following functions mirror scala.util.hashing.MurmurHash3 of Scala 2.13.18, copyright EPFL and
// Lightbend, Inc. dba Akka, licensed under Apache License 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

func scalaMixLast(h uint32, data int32) uint32 {
	k := uint32(data) * 0xcc9e2d51
	k = k<<15 | k>>17
	return h ^ k*0x1b873593
}

func scalaMix(h uint32, data int32) uint32 {
	h = scalaMixLast(h, data)
	h = h<<13 | h>>19
	return h*5 + 0xe6546b64
}

func scalaAvalanche(h uint32) int32 {
	h ^= h >> 16
	h *= 0x85ebca6b
	h ^= h >> 13
	h *= 0xc2b2ae35
	h ^= h >> 16
	return int32(h)
}

// scalaProductHash is the hashCode of a case class with at least one constructor argument. A case
// object hashes like its name.
func scalaProductHash(className string, args ...int32) int32 {
	h := scalaMix(0xcafebabe, scalaStringHash(className))
	for _, arg := range args {
		h = scalaMix(h, arg)
	}
	return scalaAvalanche(h ^ uint32(len(args)))
}

// scalaVectorHash mirrors MurmurHash3.indexedSeqHash: elements whose hashes form an arithmetic
// progression hash like the corresponding Range.
func scalaVectorHash[T any](elements []T, hash func(T) int32) int32 {
	h := uint32(scalaStringHash("Seq"))
	hashes := make([]int32, len(elements))
	for i, element := range elements {
		hashes[i] = hash(element)
	}
	if n := len(hashes); n >= 2 {
		step := hashes[1] - hashes[0]
		isRange := true
		for i := 2; i < n; i++ {
			if step == 0 || hashes[i]-hashes[i-1] != step {
				isRange = false
				break
			}
		}
		if isRange {
			return scalaAvalanche(scalaMix(scalaMix(scalaMix(h, hashes[0]), step), hashes[n-1]))
		}
	}
	for _, hash := range hashes {
		h = scalaMix(h, hash)
	}
	return scalaAvalanche(h ^ uint32(len(hashes)))
}

// scalaTypeSetHash is the hashCode of a SortedSet[in.Type] (MurmurHash3.setHash).
func scalaTypeSetHash(types []in.Type) int32 {
	var sum, xor int32
	product := int32(1)
	for _, t := range types {
		h := scalaTypeHash(t)
		sum += h
		xor ^= h
		product *= h | 1
	}
	h := scalaMix(uint32(scalaStringHash("Set")), sum)
	h = scalaMix(h, xor)
	h = scalaMixLast(h, product)
	return scalaAvalanche(h ^ uint32(len(types)))
}

func scalaBooleanHash(b bool) int32 {
	if b {
		return 1231
	}
	return 1237
}

// scalaBigIntHash mirrors BigInt.hashCode.
func scalaBigIntHash(x *big.Int) int32 {
	if x.IsInt64() {
		n := x.Int64()
		if int64(int32(n)) == n {
			return int32(n)
		}
		return int32(n ^ int64(uint64(n)>>32))
	}
	// java.math.BigInteger hashes the big-endian 32-bit words of the magnitude.
	magnitude := x.FillBytes(make([]byte, (x.BitLen()+31)/32*4))
	var h int32
	for i := 0; i < len(magnitude); i += 4 {
		word := uint32(magnitude[i])<<24 | uint32(magnitude[i+1])<<16 | uint32(magnitude[i+2])<<8 | uint32(magnitude[i+3])
		h = 31*h + int32(word)
	}
	return h * int32(x.Sign())
}

func scalaFieldHash(f *in.Field) int32 {
	return scalaProductHash("Field", scalaStringHash(f.Name), scalaTypeHash(f.Typ), scalaBooleanHash(f.Ghost))
}

// scalaTypeHash is the hashCode of an in.Type: every subclass is a case class or case object whose
// constructor arguments hash by value.
func scalaTypeHash(t in.Type) int32 {
	addressability := func() int32 { return scalaStringHash(t.GetAddressability().String()) }
	switch t := t.(type) {
	case *in.BoolT:
		return scalaProductHash("BoolT", addressability())
	case *in.IntT:
		return scalaProductHash("IntT", addressability(), scalaProductHash("IntegerKind", scalaStringHash(t.Kind.Name())))
	case *in.Float32T:
		return scalaProductHash("Float32T", addressability())
	case *in.Float64T:
		return scalaProductHash("Float64T", addressability())
	case *in.StringT:
		return scalaProductHash("StringT", addressability())
	case *in.VoidT:
		return scalaStringHash("VoidT")
	case *in.FunctionT:
		return scalaProductHash("FunctionT", scalaVectorHash(t.Args, scalaTypeHash), scalaVectorHash(t.Res, scalaTypeHash), addressability())
	case *in.PermissionT:
		return scalaProductHash("PermissionT", addressability())
	case *in.SortT:
		return scalaStringHash("SortT")
	case *in.ArrayT:
		return scalaProductHash("ArrayT", scalaBigIntHash(t.Length), scalaTypeHash(t.Elems), addressability())
	case *in.SliceT:
		return scalaProductHash("SliceT", scalaTypeHash(t.Elems), addressability())
	case *in.MapT:
		return scalaProductHash("MapT", scalaTypeHash(t.Keys), scalaTypeHash(t.Values), addressability())
	case *in.SequenceT:
		return scalaProductHash("SequenceT", scalaTypeHash(t.T), addressability())
	case *in.SetT:
		return scalaProductHash("SetT", scalaTypeHash(t.T), addressability())
	case *in.MultisetT:
		return scalaProductHash("MultisetT", scalaTypeHash(t.T), addressability())
	case *in.MathMapT:
		return scalaProductHash("MathMapT", scalaTypeHash(t.Keys), scalaTypeHash(t.Values), addressability())
	case *in.OptionT:
		return scalaProductHash("OptionT", scalaTypeHash(t.T), addressability())
	case *in.DefinedT:
		return scalaProductHash("DefinedT", scalaStringHash(t.Name), addressability())
	case *in.PointerT:
		return scalaProductHash("PointerT", scalaTypeHash(t.T), addressability())
	case *in.TupleT:
		return scalaProductHash("TupleT", scalaVectorHash(t.Ts, scalaTypeHash), addressability())
	case *in.PredT:
		return scalaProductHash("PredT", scalaVectorHash(t.Args, scalaTypeHash), addressability())
	case *in.StructT:
		return scalaProductHash("StructT", scalaVectorHash(t.Fields.Values(), scalaFieldHash), scalaBooleanHash(t.Ghost), addressability())
	case *in.InterfaceT:
		return scalaProductHash("InterfaceT", scalaStringHash(t.Name), addressability())
	case *in.DomainT:
		return scalaProductHash("DomainT", scalaStringHash(t.Name), addressability())
	case *in.AdtT:
		return scalaProductHash("AdtT", scalaStringHash(t.Name), scalaStringHash(t.DefinedName), addressability())
	case *in.AdtClauseT:
		return scalaProductHash("AdtClauseT", scalaStringHash(t.Name), scalaTypeHash(t.AdtT), scalaVectorHash(t.Fields, scalaFieldHash), addressability())
	case *in.ChannelT:
		return scalaProductHash("ChannelT", scalaTypeHash(t.Elem), addressability())
	default:
		panic(rt.NewMatchError(t))
	}
}

func scalaPredicateProxyHash(proxy in.PredicateProxy) int32 {
	switch p := proxy.(type) {
	case *in.MPredicateProxy:
		return scalaProductHash("MPredicateProxy", scalaStringHash(p.Name), scalaStringHash(p.UniqueName))
	case *in.FPredicateProxy:
		return scalaProductHash("FPredicateProxy", scalaStringHash(p.Name))
	default:
		panic(fmt.Sprintf("unexpected predicate proxy %T", proxy))
	}
}

// scalaMPredicateSetOrder returns the members of `ctx.table.getMPredicates.toSet` in traversal order.
// The second result is false, and the members are returned as given, if that order is not
// reproducible: above four members it depends on the hashCode of every member, hence of every
// predicate body. A body with a FullPerm(info), NoPerm(info) or WildcardPerm(info) hashes its
// Source.Parser.Info, i.e. the parse tree and the source path, or the identity of the plain object
// Unsourced. This file does not hash any bodies.
func scalaMPredicateSetOrder(members []in.MPredicateLikeMember) ([]in.MPredicateLikeMember, bool) {
	if len(members) <= 4 {
		return members, true
	}
	for _, member := range members {
		if m, ok := member.(*in.MPredicate); ok && m.Body.Defined {
			return members, false
		}
	}
	parameterHash := func(p *in.ParameterIn) int32 {
		return scalaProductHash("In", scalaStringHash(p.Id), scalaTypeHash(p.GetTyp()))
	}
	return scalaSetOrder(members, func(member in.MPredicateLikeMember) int32 {
		switch m := member.(type) {
		case *in.MPredicate:
			return scalaProductHash("MPredicate", parameterHash(m.Receiver), scalaPredicateProxyHash(m.Name),
				scalaVectorHash(m.Args, parameterHash), scalaStringHash("None"))
		case *in.BuiltInMPredicate:
			return scalaProductHash("BuiltInMPredicate", scalaTypeHash(m.ReceiverT), scalaStringHash(m.Tag.Name()),
				scalaPredicateProxyHash(m.Name), scalaVectorHash(m.ArgsT, scalaTypeHash))
		default:
			panic(rt.NewMatchError(member))
		}
	}), true
}

// fullInterfaceContext recovers the complete translator context from the subset that TypeEncoding
// methods take: the interface components also need its lookup table, conditions and member encoders.
// The translator only ever passes a context.Context; anything else is a violation.
func fullInterfaceContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		gutil.Violation("interface encoding applied to an incomplete translator context")
	}
	return ctx
}

func interfaceMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

func (e *InterfaceEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
	ctx := fullInterfaceContext(leafCtx)
	isDefinedAt := func(t in.Type) bool {
		t, _ = context.MatchAddressability(t)
		if _, ok := context.MatchInterface(ctx, t); ok {
			return true
		}
		_, ok := t.(*in.SortT)
		return ok
	}
	apply := func(t in.Type) vpr.Type {
		t, m := context.MatchAddressability(t)
		if _, ok := context.MatchInterface(ctx, t); ok {
			if m == theory.Exclusive {
				return e.vprInterfaceType(ctx)
			}
			return vpr.Ref
		}
		if _, ok := t.(*in.SortT); ok {
			if m == theory.Exclusive {
				return e.types.Typ(ctx)
			}
			return vpr.Ref
		}
		panic(rt.NewMatchError(t))
	}
	return util.NewPartialFunction(isDefinedAt, apply)
}

func (e *InterfaceEncoding) vprInterfaceType(ctx context.Context) vpr.Type {
	return e.interfaces.Typ(e.poly.Typ(ctx), e.types.Typ(ctx), ctx)
}

func (e *InterfaceEncoding) Member(leafCtx combinators.Context) rt.PF[in.Member, util.MemberWriter[[]vpr.Member]] {
	ctx := fullInterfaceContext(leafCtx)
	return rt.OrElse(func(m in.Member) (util.MemberWriter[[]vpr.Member], bool) {
		var proxy in.PredicateProxy
		switch p := m.(type) {
		case *in.FPredicate:
			proxy = p.Name
		case *in.MPredicate:
			proxy = p.Name
		default:
			return util.MemberWriter[[]vpr.Member]{}, false
		}
		if !e.HasFamily(proxy, ctx) {
			return util.MemberWriter[[]vpr.Member]{}, false
		}
		ctx.Predicate(m)
        if util.ScopedSourceMemberWriterContext(ctx){return util.SourceMemberEmptyWriter(),true}
		return util.UnitWriter[util.MemberKind]([]vpr.Member{}), true
	}, e.LeafTypeEncoding.Member(leafCtx))
}

func (e *InterfaceEncoding) Predicate(leafCtx combinators.Context) rt.PF[in.Member, util.MemberWriter[*vpr.Predicate]] {
	ctx := fullInterfaceContext(leafCtx)
	return func(m in.Member) (util.MemberWriter[*vpr.Predicate], bool) {
		var proxy in.PredicateProxy
		switch p := m.(type) {
		case *in.MPredicate:
			proxy = p.Name
		case *in.FPredicate:
			proxy = p.Name
		default:
			return util.MemberWriter[*vpr.Predicate]{}, false
		}
		id, ok := e.familyID(proxy, ctx)
		if !ok {
			return util.MemberWriter[*vpr.Predicate]{}, false
		}
		return util.UnitWriter[util.MemberKind](e.genPredicate(id, ctx)), true
	}
}

func (e *InterfaceEncoding) Function(leafCtx combinators.Context) rt.PF[in.Member, util.MemberWriter[*vpr.Function]] {
	ctx := fullInterfaceContext(leafCtx)
	return func(m in.Member) (util.MemberWriter[*vpr.Function], bool) {
		switch p := m.(type) {
		case *in.PureMethod:
			if itf, ok := p.Receiver.GetTyp().(*in.InterfaceT); ok {
				return e.function(p, itf, ctx), true
			}
		case *in.PureMethodSubtypeProof:
			return e.functionProof(p, ctx), true
		}
		return util.MemberWriter[*vpr.Function]{}, false
	}
}

func (e *InterfaceEncoding) Method(leafCtx combinators.Context) rt.PF[in.Member, util.MemberWriter[*vpr.Method]] {
	ctx := fullInterfaceContext(leafCtx)
	return func(m in.Member) (util.MemberWriter[*vpr.Method], bool) {
		switch p := m.(type) {
		case *in.Method:
			if _, ok := p.Receiver.GetTyp().(*in.InterfaceT); ok {
				pos, info, errT := interfaceMeta(p)
				srcInfo := info.(*reporting.SourceVerifierInfo)
				return util.Map(ctx.DefaultEncoding().Method(p, leafCtx), func(method *vpr.Method) *vpr.Method {
					recv := method.FormalArgs()[0].(*vpr.LocalVarDecl).LocalVar()
					pres := append([]vpr.Exp{e.utils.ReceiverNotNil(recv, pos, srcInfo, errT, ctx)}, method.Pres()...)
					return copyInterfaceMethod(method, pres, method.Posts(), pos, info, errT)
				}), true
			}
		case *in.MethodSubtypeProof:
			return e.methodProof(p, ctx), true
		}
		return util.MemberWriter[*vpr.Method]{}, false
	}
}

func (e *InterfaceEncoding) Equal(leafCtx combinators.Context) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	ctx := fullInterfaceContext(leafCtx)
	return rt.OrElse(func(x rt.Tuple3[in.Expr, in.Expr, in.Node]) (util.CodeWriter[vpr.Exp], bool) {
		_, left := context.MatchInterface(ctx, x.F1.GetTyp())
		_, right := context.MatchInterface(ctx, x.F2.GetTyp())
		if !left && !right {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		lhs, rhs := x.F1, x.F2
		if !left {
			lhs, rhs = rhs, lhs
		}
		if !left || !right {
			rhs = in.NewToInterface(rhs, lhs.GetTyp(), x.F3.GetInfo())
		}
		pos, info, errT := interfaceMeta(x.F3)
		return withInterfaceOperands(lhs, rhs, ctx, func(a, b vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.UnitWriter[util.CodeKind, vpr.Exp](vpr.NewEqCmp(a, b, pos, info, errT))
		}), true
	}, e.LeafTypeEncoding.Equal(leafCtx))
}

func withInterfaceOperands(lhs, rhs in.Expr, ctx context.Context, f func(vpr.Exp, vpr.Exp) util.CodeWriter[vpr.Exp]) util.CodeWriter[vpr.Exp] {
	return util.FlatMap(ctx.Expression(lhs), func(a vpr.Exp) util.CodeWriter[vpr.Exp] {
		return util.FlatMap(ctx.Expression(rhs), func(b vpr.Exp) util.CodeWriter[vpr.Exp] { return f(a, b) })
	})
}

func (e *InterfaceEncoding) GoEqual(leafCtx combinators.Context) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	ctx := fullInterfaceContext(leafCtx)
	return rt.OrElse(func(x rt.Tuple3[in.Expr, in.Expr, in.Node]) (util.CodeWriter[vpr.Exp], bool) {
		_, left := context.MatchInterface(ctx, x.F1.GetTyp())
		_, right := context.MatchInterface(ctx, x.F2.GetTyp())
		if !left || !right {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		_, leftNil := x.F1.(*in.NilLit)
		_, rightNil := x.F2.(*in.NilLit)
		pos, info, errT := interfaceMeta(x.F3)
		return withInterfaceOperands(x.F1, x.F2, ctx, func(a, b vpr.Exp) util.CodeWriter[vpr.Exp] {
			eq := vpr.NewEqCmp(a, b, pos, info, errT)
			if leftNil || rightNil {
				return util.UnitWriter[util.CodeKind, vpr.Exp](eq)
			}
			cond := vpr.NewOr(e.isComparableInterface(a, pos, info, errT, ctx), e.isComparableInterface(b, pos, info, errT, ctx), pos, info, errT)
			return util.CodeAssertExp(cond, eq, comparisonError, ctx)
		}), true
	}, e.LeafTypeEncoding.GoEqual(leafCtx))
}

func comparisonError(info util.VerifierInfo, _ util.ErrorReason) reporting.VerificationError {
	return reporting.NewComparisonError(info).DueTo(reporting.NewComparisonOnIncomparableInterfaces(info))
}

func dynamicSubtypeError(info util.VerifierInfo, _ util.ErrorReason) reporting.VerificationError {
	return reporting.NewTypeAssertionError(info).DueTo(reporting.NewDynamicValueNotASubtypeReason(info))
}

func safeInterfaceAssertionError(info util.VerifierInfo, _ util.ErrorReason) reporting.VerificationError {
	return reporting.NewTypeAssertionError(info).DueTo(reporting.NewSafeTypeAssertionsToInterfaceNotSucceedingReason(info))
}

func interfaceExprs(exprs []in.Expr, ctx context.Context) util.CodeWriter[[]vpr.Exp] {
	ws := make([]util.CodeWriter[vpr.Exp], len(exprs))
	for i, exp := range exprs {
		ws[i] = ctx.Expression(exp)
	}
	return util.SequenceWriters(ws)
}

func (e *InterfaceEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := fullInterfaceContext(leafCtx)
	return rt.OrElse(func(expr in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		switch n := expr.(type) {
		case *in.DfltVal, *in.NilLit:
			if _, ok := context.MatchInterface(ctx, expr.GetTyp()); !ok {
				break
			}
			if _, isDefault := n.(*in.DfltVal); isDefault && expr.GetTyp().GetAddressability() != theory.Exclusive {
				break
			}
			pos, info, errT := interfaceMeta(n)
			return util.UnitWriter[util.CodeKind](e.utils.NilInterface(pos, info, errT, ctx)), true
		case *in.ToInterface:
			if _, ok := context.MatchInterface(ctx, n.Exp.GetTyp()); ok {
				return ctx.Expression(n.Exp), true
			}
			pos, info, errT := interfaceMeta(n)
			typ := n.Exp.GetTyp()
			_, static := itheory.ComparableType(typ, ctx.LookupDefinedT)
			return util.Map(ctx.Expression(n.Exp), func(arg vpr.Exp) vpr.Exp {
				if static {
					return e.boxInterface(arg, e.types.TypeToExpr(typ, pos, info, errT, ctx), pos, info, errT, ctx)
				}
				fn := e.toInterfaceFunction(typ, ctx)
				return vpr.NewFuncApp(fn.Name(), []vpr.Exp{arg}, pos, info, fn.Typ(), errT)
			}), true
		case *in.IsBehaviouralSubtype:
			pos, info, errT := interfaceMeta(n)
			return withInterfaceOperands(n.Subtype, n.Supertype, ctx, func(sub, sup vpr.Exp) util.CodeWriter[vpr.Exp] {
				return util.UnitWriter[util.CodeKind](e.types.BehavioralSubtype(sub, sup, pos, info, errT, ctx))
			}), true
		case *in.TypeAssertion:
			itf, ok := context.MatchInterface(ctx, n.Exp.GetTyp())
			if !ok {
				break
			}
			pos, info, errT := interfaceMeta(n)
			return util.FlatMap(ctx.Expression(n.Exp), func(arg vpr.Exp) util.CodeWriter[vpr.Exp] {
				dynType := e.typeOfWithSubtypeFact(arg, in.NewInterfaceT(itf, theory.Exclusive), pos, info, errT, ctx)
				staticType := e.types.TypeToExpr(n.Arg, pos, info, errT, ctx)
				cond := e.types.BehavioralSubtype(dynType, staticType, pos, info, errT, ctx)
				res := arg
				if context.MatchNotInterface(ctx, n.Arg) {
					res = e.valueOf(arg, n.Arg, pos, info, errT, ctx)
				}
				return util.CodeAssertExp(cond, res, dynamicSubtypeError, ctx)
			}), true
		case *in.TypeOf:
			itf, ok := context.MatchInterface(ctx, n.Exp.GetTyp())
			if !ok {
				break
			}
			pos, info, errT := interfaceMeta(n)
			return util.Map(ctx.Expression(n.Exp), func(arg vpr.Exp) vpr.Exp {
				return e.typeOfWithSubtypeFact(arg, in.NewInterfaceT(itf, theory.Exclusive), pos, info, errT, ctx)
			}), true
		case *in.IsComparableInterface:
			pos, info, errT := interfaceMeta(n)
			return util.Map(ctx.Expression(n.Exp), func(arg vpr.Exp) vpr.Exp {
				return e.isComparableInterface(arg, pos, info, errT, ctx)
			}), true
		case *in.IsComparableType:
			pos, info, errT := interfaceMeta(n)
			return util.Map(ctx.Expression(n.Exp), func(arg vpr.Exp) vpr.Exp {
				return e.types.IsComparableType(arg, pos, info, errT, ctx)
			}), true
		case in.TypeExpr:
			return util.Map(interfaceExprs(itheory.ChildrenExpr(n), ctx), func(args []vpr.Exp) vpr.Exp {
				pos, info, errT := interfaceMeta(n)
				return e.types.TypeApp(itheory.TypeHeadOfExpr(n), args, pos, info, errT, ctx)
			}), true
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}

func (e *InterfaceEncoding) Assertion(leafCtx combinators.Context) rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]] {
	ctx := fullInterfaceContext(leafCtx)
	return rt.OrElse(func(a in.Assertion) (util.CodeWriter[vpr.Exp], bool) {
		n, ok := a.(*in.Access)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		predicate, ok := n.E.(*in.AccessiblePredicate)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		var instance util.CodeWriter[*vpr.PredicateAccess]
		switch access := predicate.Op.(type) {
		case *in.MPredicateAccess:
			if !e.HasFamily(access.Pred, ctx) {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			instance = e.mpredicateInstance(access.Recv, access.Pred, access.Args, n, ctx)
		case *in.FPredicateAccess:
			if !e.HasFamily(access.Pred, ctx) {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			instance = e.fpredicateInstance(access.Pred, access.Args, n, ctx)
		default:
			return util.CodeWriter[vpr.Exp]{}, false
		}
		pos, info, errT := interfaceMeta(n)
		return util.FlatMap(instance, func(loc *vpr.PredicateAccess) util.CodeWriter[vpr.Exp] {
			return util.Map(ctx.Expression(n.P), func(p vpr.Exp) vpr.Exp {
				return vpr.NewPredicateAccessPredicate(loc, rt.Some[vpr.Exp](p), pos, info, errT)
			})
		}), true
	}, e.LeafTypeEncoding.Assertion(leafCtx))
}

func (e *InterfaceEncoding) IsComparable(leafCtx combinators.Context) rt.PF[in.Expr, util.Either[bool, util.CodeWriter[vpr.Exp]]] {
	ctx := fullInterfaceContext(leafCtx)
	return func(expr in.Expr) (util.Either[bool, util.CodeWriter[vpr.Exp]], bool) {
		if _, ok := context.MatchInterface(ctx, expr.GetTyp()); !ok {
			return util.Either[bool, util.CodeWriter[vpr.Exp]]{}, false
		}
		base := util.MustApply(e.LeafTypeEncoding.IsComparable(leafCtx), expr)
		if _, ok := base.Left(); ok {
			return base, true
		}
		pos, info, errT := interfaceMeta(expr)
		dynamic := util.Map(ctx.Expression(expr), func(arg vpr.Exp) vpr.Exp {
			return e.isComparableInterface(arg, pos, info, errT, ctx)
		})
		return util.Right[bool, util.CodeWriter[vpr.Exp]](dynamic), true
	}
}

func (e *InterfaceEncoding) typeOfWithSubtypeFact(arg vpr.Exp, itf *in.InterfaceT, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	if itf.IsEmpty() {
		return e.typeOf(arg, pos, info, errT, ctx)
	}
	fn := e.typeOfWithSubtypeFactFunction(itf, ctx)
	return vpr.FuncAppObj.Apply(fn, []vpr.Exp{arg}, pos, info, errT)
}

func (e *InterfaceEncoding) typeOf(arg vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	return e.interfaces.DynTypeOf(arg, pos, info, errT, ctx)
}

func (e *InterfaceEncoding) valueOf(arg vpr.Exp, typ in.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	return e.poly.Unbox(e.interfaces.PolyValOf(arg, pos, info, errT, ctx), typ, pos, info, errT, ctx)
}

func (e *InterfaceEncoding) boxInterface(value, typ vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	return e.interfaces.Create(e.poly.Box(value, pos, info, errT, ctx), typ, pos, info, errT, ctx)
}

func (e *InterfaceEncoding) isComparableInterface(arg vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) *vpr.DomainFuncApp {
	return comparableInterfaceApp(e.genComparableInterfaceFunc(ctx), arg, pos, info, errT)
}

// comparableInterfaceApp is Scala `vpr.DomainFuncApp(func = func, Seq(arg), Map.empty)(pos, info, errT)`.
func comparableInterfaceApp(fn *vpr.DomainFunc, arg vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	return vpr.DomainFuncAppObj.Apply(fn, []vpr.Exp{arg}, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), pos, info, errT)
}

func (e *InterfaceEncoding) genComparableInterfaceFunc(ctx context.Context) *vpr.DomainFunc {
	if e.comparableFunc != nil {
		return e.comparableFunc
	}
	pos, info, errT := vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos
	const domainName = "ComparableInterfaceDomain"
	vItfT := e.vprInterfaceType(ctx)
	decl := vpr.NewLocalVarDecl("i", vItfT, pos, info, errT)
	arg := decl.LocalVar()
	fn := vpr.NewDomainFunc("comparableInterface", []vpr.AnyLocalVarDecl{decl}, vpr.Bool, false, rt.None[string](), pos, info, domainName, errT)
	app := comparableInterfaceApp(fn, arg, pos, info, errT)
	triggers := []*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{app}, pos, info, errT)}
	comparableType := e.types.IsComparableType(e.typeOf(arg, pos, info, errT, ctx), pos, info, errT, ctx)
	body := vpr.NewImplies(comparableType, app, pos, info, errT)
	forall := vpr.NewForall([]*vpr.LocalVarDecl{decl}, triggers, body, pos, info, errT)
	axiom := vpr.NewAnonymousDomainAxiom(forall, pos, info, domainName, errT)
	e.genMembers = append(e.genMembers, vpr.NewDomain(domainName, []*vpr.DomainFunc{fn}, []vpr.DomainAxiom{axiom}, nil, rt.None[rt.Map[string, string]](), pos, info, errT))
	e.comparableFunc = fn
	return fn
}

func (e *InterfaceEncoding) Statement(leafCtx combinators.Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	ctx := fullInterfaceContext(leafCtx)
	return rt.OrElse(func(stmt in.Stmt) (util.CodeWriter[vpr.Stmt], bool) {
		n, ok := stmt.(*in.SafeTypeAssertion)
		if !ok {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		itf, ok := context.MatchInterface(ctx, n.Expr.GetTyp())
		if !ok {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		_, toInterface := context.MatchInterface(ctx, n.Typ)
		pos, info, errT := interfaceMeta(n)
		if !toInterface {
			e.types.GenPreciseEqualityAxioms(n.Typ, ctx)
		}
		body := util.FlatMap(ctx.Expression(n.Expr), func(arg vpr.Exp) util.CodeWriter[vpr.Stmt] {
			dynType := e.typeOfWithSubtypeFact(arg, in.NewInterfaceT(itf, theory.Exclusive), pos, info, errT, ctx)
			staticType := e.types.TypeToExpr(n.Typ, pos, info, errT, ctx)
			seq := func(stmts ...vpr.Stmt) *vpr.Seqn { return vpr.NewSeqn(stmts, nil, pos, info, errT) }
			if toInterface {
				cond := e.types.BehavioralSubtype(dynType, staticType, pos, info, errT, ctx)
				return util.Map(util.CodeAssertStmtInContext(ctx,cond, safeInterfaceAssertionError), func(util.Unit) vpr.Stmt {
					res := ctx.Variable(n.ResTarget).LocalVar()
					success := ctx.Variable(n.SuccessTarget).LocalVar()
					return seq(vpr.NewLocalVarAssign(res, arg, pos, info, errT),
						vpr.NewLocalVarAssign(success, vpr.NewTrueLit(pos, info, errT), pos, info, errT))
				})
			}
			res := ctx.Variable(n.ResTarget).LocalVar()
			success := ctx.Variable(n.SuccessTarget).LocalVar()
			return util.FlatMap(util.CodeBind(success, vpr.NewEqCmp(dynType, staticType, pos, info, errT)), func(util.Unit) util.CodeWriter[vpr.Stmt] {
				return util.Map(ctx.Expression(in.NewDfltVal(n.ResTarget.GetTyp(), n.Info)), func(dflt vpr.Exp) vpr.Stmt {
					value := e.valueOf(arg, n.Typ, pos, info, errT, ctx)
					return vpr.NewIf(success, seq(vpr.NewLocalVarAssign(res, value, pos, info, errT)),
						seq(vpr.NewLocalVarAssign(res, dflt, pos, info, errT)), pos, info, errT)
				})
			})
		})
		return util.CodeSeqn(body), true
	}, e.LeafTypeEncoding.Statement(leafCtx))
}

func (e *InterfaceEncoding) toInterfaceFunction(t in.Type, ctx context.Context) *vpr.Function {
	for _, entry := range e.conversions {
		if in.EqualTypes(entry.typ, t) {
			return entry.function
		}
	}
	pos, info, errT := vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos
	x := in.NewLocalVar("x", t.WithAddressability(theory.Exclusive), reporting.ParserInternalSingleton)
	decl := ctx.Variable(x)
	comp := ctx.IsComparable(x)
	var isComparable vpr.Exp
	if b, ok := comp.Left(); ok {
		if b {
			isComparable = vpr.NewTrueLit(pos, info, errT)
		} else {
			isComparable = vpr.NewFalseLit(pos, info, errT)
		}
	} else {
		isComparable = util.CodePure(comp.Right()).Res
	}
	itf := e.vprInterfaceType(ctx)
	res := vpr.NewResult(itf, pos, info, errT)
	boxed := e.boxInterface(decl.LocalVar(), e.types.TypeToExpr(t, pos, info, errT, ctx), pos, info, errT, ctx)
	posts := []vpr.Exp{
		vpr.NewEqCmp(res, boxed, pos, info, errT),
		vpr.NewImplies(isComparable, e.isComparableInterface(res, pos, info, errT, ctx), pos, info, errT),
	}
	fn := vpr.NewFunction(names.ToInterfaceFunc, []*vpr.LocalVarDecl{decl}, itf, nil, posts, rt.None[vpr.Exp](), pos, info, errT)
	e.conversions = append(e.conversions, interfaceConversion{typ: t, function: fn})
	return fn
}

func (e *InterfaceEncoding) typeOfWithSubtypeFactFunction(itf *in.InterfaceT, ctx context.Context) *vpr.Function {
	if fn, ok := e.typeOfWithSubtypeFactFuncs[itf.Name]; ok {
		return fn
	}
	pos, info, errT := vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos
	interfaceT := e.vprInterfaceType(ctx)
	resT := e.types.Typ(ctx)
	formal := vpr.NewLocalVarDecl("itf", interfaceT, pos, info, errT)
	name := names.TypeOfFunc + "_" + itf.Name
	pres := []vpr.Exp{vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), pos, info, errT)}
	posts := []vpr.Exp{
		vpr.NewEqCmp(vpr.NewResult(resT, pos, info, errT), e.typeOf(formal.LocalVar(), pos, info, errT, ctx), pos, info, errT),
		e.types.BehavioralSubtype(vpr.NewResult(resT, pos, info, errT), e.types.TypeToExpr(itf, pos, info, errT, ctx), pos, info, errT, ctx),
	}
	fn := vpr.NewFunction(name, []*vpr.LocalVarDecl{formal}, resT, pres, posts, rt.None[vpr.Exp](), pos, info, errT)
	e.typeOfWithSubtypeFactFuncs[itf.Name] = fn
	e.typeOfWithSubtypeFactNames = append(e.typeOfWithSubtypeFactNames, itf.Name)
	return fn
}

func predicateFamilyMemberKey(proxy in.PredicateProxy) predicateFamilyKey {
	switch p := proxy.(type) {
	case *in.MPredicateProxy:
		return predicateFamilyKey{method: true, name: p.Name, uniqueName: p.UniqueName}
	case *in.FPredicateProxy:
		return predicateFamilyKey{name: p.Name}
	default:
		panic(fmt.Sprintf("unexpected predicate proxy %T", proxy))
	}
}

func (e *InterfaceEncoding) HasFamily(proxy in.PredicateProxy, ctx context.Context) bool {
	_, ok := e.familyID(proxy, ctx)
	return ok
}

func (e *InterfaceEncoding) familyID(proxy in.PredicateProxy, ctx context.Context) (int, bool) {
    if family,selected:=e.scopedPredicateFamilyTuple(ctx);selected{
        id,found,known:=family.nodesID.Get(proxy)
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"predicate family ID get"})}
        return int(id),found
    }
	id, ok := e.predicateFamilyTuple(ctx).ids[predicateFamilyMemberKey(proxy)]
	return id, ok
}

// Original per-InterfaceEncoding predicateFamilyTupleRes uses getOrElse
// and only assigns after the complete body succeeds. Context copies share
// the actual immutable source table owner, not a native display key.
func (e *InterfaceEncoding) scopedPredicateFamilyTuple(ctx context.Context)(*scopedFamilyTuple,bool){
    table:=ctx.Table()
    if _,selected:=table.ScopedSourceFields();!selected{
        if e.scopedFamilies!=nil{panic(in.ScopedLookupTableUnavailable{Stage:"predicate family encoder mode"})}
        return nil,false
    }
    if e.families!=nil{panic(in.ScopedLookupTableUnavailable{Stage:"predicate family encoder mode"})}
    if e.scopedFamilies!=nil{
        if !table.SameScopedSourceOwner(e.scopedFamilyOwner){panic(in.ScopedLookupTableUnavailable{Stage:"predicate family source owner"})}
        return e.scopedFamilies,true
    }
    result,known:=computeScopedFamilyTuple(ctx)
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"predicate family source tuple"})}
    e.scopedFamilyOwner=&table
    e.scopedFamilies=result
    // Source assigns Some((...)) and then constructs a distinct outer
    // tuple containing the same retained collections for this miss.
    returned:=*result
    return &returned,true
}

func (e *InterfaceEncoding) predicateFamilyTuple(ctx context.Context) *predicateFamilies {
	if e.families != nil {
		return e.families
	}
	table := ctx.Table()
	type implementation struct {
		itf   *in.InterfaceT
		impls []in.Type
	}
	var implementations []implementation
	for key, impls := range table.GetImplementations() {
		implementations = append(implementations, implementation{implementedInterface(string(key)), impls})
	}
	// ctx.table.getImplementations.toSet
	implementations = scalaSetOrder(implementations, func(i implementation) int32 {
		return scalaProductHash("Tuple2", scalaTypeHash(i.itf), scalaTypeSetHash(i.impls))
	})
	type familyInterfaceNode struct {
		proxy *in.MPredicateProxy
		itf   *in.InterfaceT
		impls []in.Type
	}
	// itfNodes = implementedItfNodes ++ unimplementedItfNodes
	var nodes []familyInterfaceNode
	implemented := make(map[string]bool)
	for _, i := range implementations {
		for _, member := range table.LookupMembers(i.itf) {
			if proxy, ok := member.(*in.MPredicateProxy); ok {
				nodes = append(nodes, familyInterfaceNode{proxy, i.itf, i.impls})
				implemented[i.itf.Name] = true
			}
		}
	}
	// Interface predicates without known implementations still need the
	// dispatching family encoding so their instances can be folded.
	unimplemented := 0
	mpredicates, mpredicateOrderKnown := scalaMPredicateSetOrder(table.GetMPredicates())
	for _, p := range mpredicates {
		if m, ok := p.(*in.MPredicate); ok {
			if itf, ok := m.Receiver.GetTyp().(*in.InterfaceT); ok && !implemented[itf.Name] {
				nodes = append(nodes, familyInterfaceNode{m.Name, in.NewInterfaceT(itf.Name, theory.Exclusive), nil})
				unimplemented++
			}
		}
	}
	nodes = scalaSetOrder(nodes, func(n familyInterfaceNode) int32 {
		return scalaProductHash("Tuple3", scalaPredicateProxyHash(n.proxy), scalaTypeHash(n.itf), scalaTypeSetHash(n.impls))
	})
	proxies := make(map[predicateFamilyKey]in.PredicateProxy)
	var keys []predicateFamilyKey
	add := func(proxy in.PredicateProxy) predicateFamilyKey {
		key := predicateFamilyMemberKey(proxy)
		if _, ok := proxies[key]; !ok {
			keys = append(keys, key)
			proxies[key] = proxy
		}
		return key
	}
	for _, n := range nodes {
		add(n.proxy)
	}
	itfKeys := len(keys)
	// The order of the edges is irrelevant: up to four nodes, the least index of a component is that of
	// an interface predicate, and above four nodes the order of the nodes is independent of insertion.
	var edges []gutil.AlgorithmEdge[predicateFamilyKey]
	for _, n := range nodes {
		itfKey := predicateFamilyMemberKey(n.proxy)
		for _, impl := range n.impls {
			proxy, ok := table.LookupImplementationPredicate(impl, n.itf, n.proxy.Name)
			if !ok {
				gutil.Violation(fmt.Sprintf("Did not find predicate %s for type %s.", n.proxy.Name, impl))
			}
			implKey := add(proxy)
			edges = append(edges, gutil.AlgorithmEdge[predicateFamilyKey]{Left: itfKey, Right: implKey},
				gutil.AlgorithmEdge[predicateFamilyKey]{Left: implKey, Right: itfKey})
		}
	}
	// nodes = itfNodes.map(_._1) ++ edges.map(_._2). A component's id is its least index in this Set.
	if !mpredicateOrderKnown && unimplemented > 1 && len(nodes) <= 4 && len(keys) <= 4 {
		// Not Scala's order, which is not reproducible here; uniqueName order keeps the ids stable.
		sort.SliceStable(keys[:itfKeys], func(i, j int) bool {
			return proxies[keys[i]].Compare(proxies[keys[j]]) < 0
		})
	}
	keys = scalaSetOrder(keys, func(key predicateFamilyKey) int32 { return scalaPredicateProxyHash(proxies[key]) })
	ids, groups := gutil.Connected(keys, edges)
	members := make(map[int][]in.PredicateProxy, len(groups))
	for _, key := range keys {
		id := ids[key]
		members[id] = append(members[id], proxies[key])
	}
	for id, family := range members {
		sort.SliceStable(family, func(i, j int) bool { return family[i].Compare(family[j]) < 0 })
		members[id] = slices.CompactFunc(family, func(l, r in.PredicateProxy) bool { return l.Compare(r) == 0 })
	}
	// sigs = itfNodes.map{ ... }.toMap: of several signatures of a family, the last one in the Set wins.
	type identifiedSignature struct {
		id int
		predicateFamilySignature
	}
	var sigs []identifiedSignature
	for _, n := range nodes {
		params := ctx.LookupMPredicate(n.proxy).Args
		args := make([]in.Type, len(params))
		for i, p := range params {
			args[i] = p.GetTyp()
		}
		sig := identifiedSignature{ids[predicateFamilyMemberKey(n.proxy)], predicateFamilySignature{name: n.proxy.Name, argTypes: args}}
		if !slices.ContainsFunc(sigs, func(s identifiedSignature) bool {
			return s.id == sig.id && s.name == sig.name && slices.EqualFunc(s.argTypes, sig.argTypes, in.EqualTypes)
		}) {
			sigs = append(sigs, sig)
		}
	}
	sigs = scalaSetOrder(sigs, func(s identifiedSignature) int32 {
		return scalaProductHash("Tuple2", int32(s.id),
			scalaProductHash("Tuple2", scalaStringHash(s.name), scalaVectorHash(s.argTypes, scalaTypeHash)))
	})
	signatures := make(map[int]predicateFamilySignature)
	for _, s := range sigs {
		signatures[s.id] = s.predicateFamilySignature
	}
	e.families = &predicateFamilies{ids: ids, members: members, signatures: signatures}
	return e.families
}

// implementedInterface recovers the interface type of a GetImplementations key. The lookup table keys
// implementations by the rendering of the exclusive interface type, which embeds only its name.
func implementedInterface(key string) *in.InterfaceT {
	const hole = "\x00"
	prefix, suffix, _ := strings.Cut(in.NewInterfaceT(hole, theory.Exclusive).String(), hole)
	name, hasPrefix := strings.CutPrefix(key, prefix)
	name, hasSuffix := strings.CutSuffix(name, suffix)
	if !hasPrefix || !hasSuffix {
		gutil.Violation(fmt.Sprintf("expected an interface type, but got %s", key))
	}
	return in.NewInterfaceT(name, theory.Exclusive)
}

func genPredicateName(id int) string { return fmt.Sprintf("%s_%d", names.DynamicPredicate, id) }

func (e *InterfaceEncoding) genPredicate(id int, ctx context.Context) *vpr.Predicate {
	if pred, ok := e.predicates[id]; ok {
		return pred
	}
	pos, info, errT := vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos
    scoped,selected:=e.scopedPredicateFamilyTuple(ctx)
    var family *predicateFamilies
    var sourceMembers scalasorted.Set[in.PredicateProxy]
    var sig predicateFamilySignature
    if selected{
        // Source predicateFamily(id) getOrElse precedes the receiver and
        // predicateFamilySignature(id) apply. Preserve lazy empty factory.
        var found,known bool
        sourceMembers,found,known=scoped.sortedFamilies.Get(int32(id))
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"predicate family SortedSet get"})}
        if !found{
            order,known:=scalasorted.NewOps(
                func(a,b in.PredicateProxy)(bool,bool){return in.ScopedSourceInternalProxySame(a,b)},
                func(a,b in.PredicateProxy)(int,bool){return in.ScopedSourceInternalProxyCompare(a,b)})
            if !known{panic(in.ScopedLookupTableUnavailable{Stage:"predicate family empty Ordering"})}
            sourceMembers,known=scalasorted.FromSeq([]in.PredicateProxy(nil),order)
            if !known{panic(in.ScopedLookupTableUnavailable{Stage:"predicate family empty SortedSet"})}
        }
    }else{
        family=e.predicateFamilyTuple(ctx)
        sig=family.signatures[id]
    }
	recvDecl := vpr.NewLocalVarDecl("i", e.vprInterfaceType(ctx), pos, info, errT)
	recv := recvDecl.LocalVar()
    if selected{
        sourceSig,found,known:=scoped.signatures.Get(int32(id))
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"predicate family signature apply"})}
        if !found{panic(rt.NewNoSuchElementException(fmt.Sprintf("key not found: %d",id)))}
        sig=predicateFamilySignature{name:sourceSig.name,argTypes:sourceSig.argTypes}
    }
	argDecls := make([]*vpr.LocalVarDecl, len(sig.argTypes))
	args := make([]vpr.Exp, len(argDecls))
    if selected{
        // Original independent argTypes.map(ctx.typ), then zipWithIndex
        // and decl map, then args.map(_.localVar).
        argTypes:=make([]vpr.Type,len(sig.argTypes))
        for i,t:=range sig.argTypes{argTypes[i]=ctx.Typ(t)}
        for i,t:=range argTypes{argDecls[i]=vpr.NewLocalVarDecl(fmt.Sprintf("x%d",i),t,pos,info,errT)}
        for i,decl:=range argDecls{args[i]=decl.LocalVar()}
    }else{
        for i, t := range sig.argTypes {
            argDecls[i] = vpr.NewLocalVarDecl(fmt.Sprintf("x%d", i), ctx.Typ(t), pos, info, errT)
            args[i] = argDecls[i].LocalVar()
        }
    }
	formals := append([]*vpr.LocalVarDecl{recvDecl}, argDecls...)
	name := genPredicateName(id)
	defaultName := name + "_unknown"
	defaultPred := vpr.NewPredicate(defaultName, formals, rt.None[vpr.Exp](), pos, info, errT)
	e.genPredicates = append(e.genPredicates, defaultPred)
	defaultAccess := vpr.NewPredicateAccess(append([]vpr.Exp{recv}, args...), defaultName, pos, info, errT)
	var body vpr.Exp = vpr.NewPredicateAccessPredicate(defaultAccess, rt.Some[vpr.Exp](vpr.NewFullPerm(pos, info, errT)), pos, info, errT)

	type dispatchClause struct {
		typ             in.Type
		condition, body vpr.Exp
	}
	var clauses []dispatchClause
    var members []in.PredicateProxy
    if selected{
        // Source family.toVector occurs only here, after default predicate
        // construction. It traverses the actual retained TreeSet.
        var known bool
        members,known=sourceMembers.Elements()
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"predicate family toVector"})}
    }else{members=family.members[id]}
	for _, proxy := range members {
		var typ in.Type
		var pred *vpr.Predicate
		switch p := proxy.(type) {
		case *in.MPredicateProxy:
			m := ctx.LookupMPredicate(p)
			typ, pred = m.Receiver.GetTyp(), ctx.DefaultEncoding().MPredicate(m, ctx).Res
		case *in.FPredicateProxy:
			f := ctx.LookupFPredicate(p)
			typ, pred = f.Args[0].GetTyp(), ctx.DefaultEncoding().FPredicate(f, ctx).Res
		}
		predBody, hasBody := pred.Body().Unpack()
		if !hasBody {
			continue
		}
		e.types.GenPreciseEqualityAxioms(typ, ctx)
		condition := vpr.NewEqCmp(e.typeOf(recv, pos, info, errT, ctx), e.types.TypeToExpr(typ, pos, info, errT, ctx), pos, info, errT)
		values := append([]vpr.Exp{e.valueOf(recv, typ, pos, info, errT, ctx)}, args...)
		inst := vpr.Expressions.InstantiateVariables2(predBody, rt.CastSeq[*vpr.LocalVarDecl](pred.FormalArgs()), values, rt.EmptySet[string]())
		clauses = append(clauses, dispatchClause{typ, condition, vpr.Simplifier.Simplify(inst, false)})
	}
	// Preserve the pinned check: clauseTypes is a projection, not a deduplicated set.
	clauseTypes := make([]in.Type, len(clauses))
	for i, c := range clauses {
		clauseTypes[i] = c.typ
	}
	if len(clauseTypes) != len(clauses) {
		panic(gutil.NewUglyErrorMessage(reporting.NewDiamondError(fmt.Sprintf("Detected an inheritance diamond for predicate %[1]s. "+
			"\nThat means that there exists a subtype S and three interfaces A, B, and C, together with "+
			"\nthe implementation proofs (S implements A), (S implements B), (A implements C), and (B implements C),"+
			"\nwhere the predicate %[1]s is aliased with different predicates in the proofs (S implements A) and (S implements B).", sig.name))))
	}
	for i := len(clauses) - 1; i >= 0; i-- {
		c := clauses[i]
		body = vpr.NewCondExp(c.condition, c.body, body, pos, info, errT)
	}
	pred := vpr.NewPredicate(name, formals, rt.Some(body), pos, info, errT)
	e.genPredicates = append(e.genPredicates, pred)
	e.predicates[id] = pred
	return pred
}

func (e *InterfaceEncoding) mpredicateInstance(recv in.Expr, proxy *in.MPredicateProxy, args []in.Expr, src in.Node, ctx context.Context) util.CodeWriter[*vpr.PredicateAccess] {
	return e.predicateInstance(recv, proxy, args, func() in.Type { return ctx.LookupMPredicate(proxy).Receiver.GetTyp() }, src, ctx)
}

func (e *InterfaceEncoding) fpredicateInstance(proxy *in.FPredicateProxy, args []in.Expr, src in.Node, ctx context.Context) util.CodeWriter[*vpr.PredicateAccess] {
	return e.predicateInstance(args[0], proxy, args[1:], func() in.Type { return ctx.LookupFPredicate(proxy).Args[0].GetTyp() }, src, ctx)
}

func (e *InterfaceEncoding) predicateInstance(recv in.Expr, proxy in.PredicateProxy, args []in.Expr, receiverType func() in.Type, src in.Node, ctx context.Context) util.CodeWriter[*vpr.PredicateAccess] {
	pos, info, errT := interfaceMeta(src)
	id, ok := e.familyID(proxy, ctx)
	if !ok {
		gutil.Violation("expected dynamic predicate")
	}
	return util.FlatMap(ctx.Expression(recv), func(value vpr.Exp) util.CodeWriter[*vpr.PredicateAccess] {
		if _, ok := receiverType().(*in.InterfaceT); !ok {
			typ := e.types.TypeToExpr(recv.GetTyp(), pos, info, errT, ctx)
			value = e.boxInterface(value, typ, pos, info, errT, ctx)
		}
		return util.Map(interfaceExprs(args, ctx), func(args []vpr.Exp) *vpr.PredicateAccess {
			return vpr.NewPredicateAccess(append([]vpr.Exp{value}, args...), genPredicateName(id), pos, info, errT)
		})
	})
}

type interfaceMethodImplementation struct {
	typ   in.Type
	proxy in.MemberProxy
}

func (e *InterfaceEncoding) function(p *in.PureMethod, itf *in.InterfaceT, ctx context.Context) util.MemberWriter[*vpr.Function] {
	if len(p.Results) != 1 {
		gutil.Violation(fmt.Sprintf("expected a single result, but got %v", p.Results))
	}
	pos, info, errT := interfaceMeta(p)
	srcInfo := info.(*reporting.SourceVerifierInfo)
	origin := names.InterfaceMethodOrigin(p.Name)
	table := ctx.Table()
	var cases []interfaceMethodImplementation
	for _, impl := range table.LookupNonInterfaceImplementations(itf) {
		if proxy, ok := table.LookupMember(impl, origin.Name); ok {
			cases = append(cases, interfaceMethodImplementation{impl, proxy})
		}
	}
	recvDecl := vpr.NewLocalVarDecl(names.ImplicitThis, e.vprInterfaceType(ctx), pos, info, errT)
	recv := recvDecl.LocalVar()
	formals := append([]*vpr.LocalVarDecl{recvDecl}, interfaceVarDecls(p.Args, ctx)...)
	args := interfaceLocalVars(formals[1:])
	resultType := ctx.Variable(p.Results[0]).Typ()
	result := vpr.NewResult(resultType, pos, info, errT)
	clause := func(c interfaceMethodImplementation) vpr.Exp {
		lhs := vpr.NewEqCmp(e.typeOf(recv, pos, info, errT, ctx), e.types.TypeToExpr(c.typ, pos, info, errT, ctx), pos, info, errT)
		fullArgs := append([]vpr.Exp{e.valueOf(recv, c.typ, pos, info, errT, ctx)}, args...)
		call := vpr.NewFuncApp(proofName(c.typ, c.proxy, origin), fullArgs, pos, info, resultType, errT)
		return vpr.NewImplies(lhs, vpr.NewEqCmp(result, call, pos, info, errT), pos, info, errT)
	}
	fixResult := func(x vpr.Exp) vpr.Exp {
		return rt.As[vpr.Exp](x.Transform(func(n vpr.Node) (vpr.Node, bool) {
			if v, ok := n.(*vpr.LocalVar); ok && v.Name() == p.Results[0].Id {
				return vpr.NewResult(resultType, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), true
			}
			return nil, false
		}, vpr.Traverse.Innermost()))
	}
	return util.FlatMap(interfaceMemberExprs(p.Pres, ctx.Precondition), func(pres []vpr.Exp) util.MemberWriter[*vpr.Function] {
		return util.FlatMap(interfaceMemberExprs(p.TerminationMeasures, func(m in.TerminationMeasure) util.MemberWriter[vpr.Exp] {
			return util.MemberPure(ctx.Assertion(m))
		}), func(measures []vpr.Exp) util.MemberWriter[*vpr.Function] {
			return util.FlatMap(interfaceMemberExprs(p.Posts, func(a in.Assertion) util.MemberWriter[vpr.Exp] {
				return util.Map(ctx.Postcondition(a), fixResult)
			}), func(posts []vpr.Exp) util.MemberWriter[*vpr.Function] {
				body := util.UnitWriter[util.MemberKind](rt.None[vpr.Exp]())
				if p.Body.Defined {
					body = util.Map(util.MemberPure(ctx.Expression(p.Body.Value)), rt.Some[vpr.Exp])
				}
				return util.Map(body, func(exp rt.Option[vpr.Exp]) *vpr.Function {
					allPres := append([]vpr.Exp{e.utils.ReceiverNotNil(recv, pos, srcInfo, errT, ctx)}, pres...)
					allPres = append(allPres, measures...)
					allPosts := make([]vpr.Exp, 0, len(cases)+len(posts))
					for _, c := range cases {
						allPosts = append(allPosts, clause(c))
					}
					allPosts = append(allPosts, posts...)
					return vpr.NewFunction(p.Name.UniqueName, formals, resultType, allPres, allPosts, exp, pos, info, errT)
				})
			})
		})
	})
}

func interfaceMemberExprs[T any](nodes []T, encode func(T) util.MemberWriter[vpr.Exp]) util.MemberWriter[[]vpr.Exp] {
	ws := make([]util.MemberWriter[vpr.Exp], len(nodes))
	for i, n := range nodes {
		ws[i] = encode(n)
	}
	return util.SequenceWriters(ws)
}

func interfaceVarDecls[T in.BodyVar](args []T, ctx context.Context) []*vpr.LocalVarDecl {
	decls := make([]*vpr.LocalVarDecl, len(args))
	for i, arg := range args {
		decls[i] = ctx.Variable(arg)
	}
	return decls
}

func interfaceLocalVars(decls []*vpr.LocalVarDecl) []vpr.Exp {
	args := make([]vpr.Exp, len(decls))
	for i, decl := range decls {
		args[i] = decl.LocalVar()
	}
	return args
}

func interfaceParameterExprs(args []*in.ParameterIn) []in.Expr {
	exprs := make([]in.Expr, len(args))
	for i, p := range args {
		exprs[i] = p
	}
	return exprs
}

func interfaceParameters(args []*in.ParameterIn, results []*in.ParameterOut) []in.Parameter {
	params := make([]in.Parameter, 0, len(args)+len(results))
	for _, p := range args {
		params = append(params, p)
	}
	for _, p := range results {
		params = append(params, p)
	}
	return params
}

func (e *InterfaceEncoding) functionProof(p *in.PureMethodSubtypeProof, ctx context.Context) util.MemberWriter[*vpr.Function] {
	if len(p.Results) != 1 {
		gutil.Violation(fmt.Sprintf("expected a single result, but got %v", p.Results))
	}
	itfSymb := ctx.LookupMethod(p.SuperProxy).(*in.PureMethod)
	itfFn := ctx.DefaultEncoding().PureMethod(itfSymb, ctx).Res
	body := p.Body
	if !body.Defined {
		body = in.ExprOpt{Value: in.NewPureMethodCall(p.Receiver, p.SubProxy, interfaceParameterExprs(p.Args), p.Results[0].GetTyp(), false, p.Info), Defined: true}
	}
	name := in.NewMethodProxy(p.SuperProxy.Name, proofName(p.Receiver.GetTyp(), p.SubProxy, p.SuperProxy), p.Info)
	member := in.NewPureMethod(p.Receiver, name, p.Args, p.Results, nil, nil, nil, nil, body, false, p.Info)
	dummy := ctx.DefaultEncoding().PureMethod(member, ctx)
	formals := rt.CastSeq[*vpr.LocalVarDecl](itfFn.FormalArgs())
	params := interfaceParameters(p.Args, nil)
	pres := e.instantiateProofSpecs(itfFn.Pres(), formals, p.Receiver, params, p.SuperT, p, ctx)
	posts := e.instantiateProofSpecs(itfFn.Posts(), formals, p.Receiver, params, p.SuperT, p, ctx)
	pos, info, errT := interfaceMeta(p)
	return util.Map(dummy, func(fn *vpr.Function) *vpr.Function {
		return vpr.NewFunction(fn.Name(), rt.CastSeq[*vpr.LocalVarDecl](fn.FormalArgs()), fn.Typ(), pres, posts, fn.Body(), pos, info, errT)
	})
}

func (e *InterfaceEncoding) methodProof(p *in.MethodSubtypeProof, ctx context.Context) util.MemberWriter[*vpr.Method] {
	itfSymb := ctx.LookupMethod(p.SuperProxy).(*in.Method)
	itfMethod := ctx.DefaultEncoding().Method(itfSymb, ctx).Res
	body := p.Body
	if body == nil {
		targets := make([]*in.LocalVar, len(p.Results))
		for i, out := range p.Results {
			targets[i] = in.NewLocalVar(out.Id, out.GetTyp(), out.Info)
		}
		call := in.NewMethodCall(targets, p.Receiver, p.SubProxy, interfaceParameterExprs(p.Args), p.Info)
		body = in.NewBlock(nil, []in.Stmt{call}, p.Info)
	}
	name := in.NewMethodProxy(p.SuperProxy.Name, proofName(p.Receiver.GetTyp(), p.SubProxy, p.SuperProxy), p.Info)
	member := in.NewMethod(p.Receiver, name, p.Args, p.Results, nil, nil, nil, nil, body.ToMethodBody(), p.Info)
	dummy := ctx.DefaultEncoding().Method(member, ctx)
	formals := append(rt.CastSeq[*vpr.LocalVarDecl](itfMethod.FormalArgs()), itfMethod.FormalReturns()...)
	params := interfaceParameters(p.Args, p.Results)
	pres := e.instantiateProofSpecs(itfMethod.Pres(), formals, p.Receiver, params, p.SuperT, p, ctx)
	posts := e.instantiateProofSpecs(itfMethod.Posts(), formals, p.Receiver, params, p.SuperT, p, ctx)
	pos, info, errT := interfaceMeta(p)
	return util.Map(dummy, func(method *vpr.Method) *vpr.Method {
		return copyInterfaceMethod(method, pres, posts, pos, info, errT)
	})
}

func copyInterfaceMethod(method *vpr.Method, pres, posts []vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.Method {
	return vpr.NewMethod(method.Name(), rt.CastSeq[*vpr.LocalVarDecl](method.FormalArgs()), method.FormalReturns(), pres, posts, method.Body(), pos, info, errT)
}

func (e *InterfaceEncoding) instantiateProofSpecs(specs []vpr.Exp, formals []*vpr.LocalVarDecl, recv *in.ParameterIn, params []in.Parameter, itf *in.InterfaceT, src in.Node, ctx context.Context) []vpr.Exp {
	result := make([]vpr.Exp, len(specs))
	for i, exp := range specs {
		result[i] = e.instantiateInterfaceSpecForProof(exp, formals, recv, params, itf, src, ctx)
	}
	return result
}

func (e *InterfaceEncoding) instantiateInterfaceSpecForProof(exp vpr.Exp, formals []*vpr.LocalVarDecl, recv *in.ParameterIn, otherParams []in.Parameter, itf *in.InterfaceT, src in.Node, ctx context.Context) vpr.Exp {
	impl := recv.GetTyp()
	vRecv := ctx.Variable(recv).LocalVar()
	vArgs := interfaceLocalVars(interfaceVarDecls(otherParams, ctx))
	table := ctx.Table()
    sourceNames,selected:=scopedInterfaceProofNames(&table,itf,impl,ctx)
	var nameMap map[string]string
    if !selected{
	nameMap = make(map[string]string)
	for _, member := range table.LookupMembers(itf) {
		proxy, ok := member.(*in.MethodProxy)
		if !ok {
			continue
		}
		if _, pure := ctx.LookupMethod(proxy).(*in.PureMethod); !pure {
			continue
		}
		implProxy, ok := table.LookupMember(impl, proxy.Name)
		if !ok {
			panic(rt.NewNoSuchElementException("None.get")) // Scala: ctx.table.lookup(impl, f.name).get
		}
		nameMap[proxy.UniqueName] = proofName(impl, implProxy, proxy)
	}
    }
	np, ni, nt := vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos
	newRecv := e.boxInterface(vRecv, e.types.TypeToExpr(impl, np, ni, nt, ctx), np, ni, nt, ctx)
	changedFormals := vpr.Expressions.InstantiateVariables2(exp, formals, append([]vpr.Exp{newRecv}, vArgs...), rt.EmptySet[string]())
	changedFuncs := changedFormals.Transform(func(n vpr.Node) (vpr.Node, bool) {
		call, ok := n.(*vpr.FuncApp)
		if !ok {
			return nil, false
		}
        var name string
        if selected{
            // Original guard calls isDefinedAt before argument equality;
            // the selected body performs the actual second Map.apply.
            found,known:=sourceNames.Contains(call.Funcname())
            if !known{panic(in.ScopedLookupTableUnavailable{Stage:"interface proof nameMap.isDefinedAt"})}
            if !found||!rt.Equal(call.Args()[0],newRecv){return nil,false}
            name,found,known=sourceNames.Get(call.Funcname())
            if !known||!found{panic(in.ScopedLookupTableUnavailable{Stage:"interface proof nameMap.apply"})}
        }else{
            var ok bool
            name,ok=nameMap[call.Funcname()]
            if !ok||!rt.Equal(call.Args()[0],newRecv){return nil,false}
        }
		args := append([]vpr.Exp{vRecv}, call.Args()[1:]...)
		return vpr.NewFuncApp(name, args, call.Pos(), call.Info(), call.Typ(), call.ErrT()), true
	}, vpr.Traverse.Innermost())
	pos, info, errT := interfaceMeta(src)
	return rt.As[vpr.Exp](changedFuncs.WithMeta(rt.T3(pos, info, errT)))
}

func proofName(subType in.Type, subProxy, superProxy in.MemberProxy) string {
	return fmt.Sprintf("%s_%s_%s_proof", names.SerializeType(subType), subProxy.GetUniqueName(), superProxy.GetUniqueName())
}
