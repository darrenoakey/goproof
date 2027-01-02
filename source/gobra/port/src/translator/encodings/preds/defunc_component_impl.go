// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/preds/DefuncComponentImpl.scala.

package preds

import (
	"fmt"
	"math/big"
	"slices"
	"unicode/utf16"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/context"
	"gobra-direct/translator/names"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

type predicateConstructor struct {
	proxy       in.PredicateProxy
	pattern     []bool
	appliedArgs []vpr.Type
	appliedArgsReady bool
}

// A kind corresponds one-to-one to Scala's token and holds its domain state.
type predicateKind struct {
	token        string
	sourceArgs   []in.Type
	kindArgs     []vpr.Type
	constructors []predicateConstructor
	defaultFunc  *vpr.DomainFunc // nil until the default value is requested
}

// DefuncComponentImpl records the kinds and constructors emitted at finalization.
type DefuncComponentImpl struct {
	kinds []*predicateKind
	// Scala encounteredTokens is updated only after translating kindArgs;
	// recursive type translation may encounter another kind before this one.
	encounteredKinds []*predicateKind
}

var _ DefuncComponent = (*DefuncComponentImpl)(nil)

func NewDefuncComponentImpl() *DefuncComponentImpl { return &DefuncComponentImpl{} }

func (d *DefuncComponentImpl) embedPredType(ts []in.Type, ctx context.Context) *predicateKind {
	for _, kind := range d.kinds {
		if slices.EqualFunc(kind.sourceArgs, ts, in.EqualTypes) {
			return kind
		}
	}
	kind := &predicateKind{token: fmt.Sprintf("S%d", len(d.kinds)), sourceArgs: slices.Clone(ts)}
	// Publish the token before translating the argument types, as in Scala.
	d.kinds = append(d.kinds, kind)
	kind.kindArgs = predicateSilverTypes(ts, ctx)
	d.encounteredKinds = append(d.encounteredKinds, kind)
	return kind
}

func predicateSilverTypes(ts []in.Type, ctx context.Context) []vpr.Type {
	out := make([]vpr.Type, len(ts))
	for i, t := range ts {
		out[i] = ctx.Typ(t)
	}
	return out
}

func (k *predicateKind) domainName() string { return names.PredDomain + "_" + k.token }
func (k *predicateKind) domainType() *vpr.DomainType {
	return vpr.NewDomainType(k.domainName(), rt.EmptyMap[*vpr.TypeVar, vpr.Type](), nil)
}
func (k *predicateKind) evalName() string { return "eval_" + k.domainName() }

func (d *DefuncComponentImpl) Typ(ts []in.Type, ctx context.Context) vpr.Type {
	return d.embedPredType(ts, ctx).domainType()
}

func (d *DefuncComponentImpl) ID(predicate in.PredicateProxy, predTs []in.Type, pattern []bool, ctx context.Context) *big.Int {
	kind := d.embedPredType(ComputeConstructTs(predTs, pattern), ctx)
	for id, ctor := range kind.constructors {
		if samePredicateProxy(ctor.proxy, predicate) && slices.Equal(ctor.pattern, pattern) {
			return big.NewInt(int64(id))
		}
	}
	id := len(kind.constructors)
	kind.constructors = append(kind.constructors, predicateConstructor{proxy: predicate, pattern: slices.Clone(pattern)})
	applied := predicateSilverTypes(ComputeAppliedTs(predTs, pattern), ctx)
	kind.constructors[id].appliedArgs = applied
	kind.constructors[id].appliedArgsReady = true
	return big.NewInt(int64(id))
}

func samePredicateProxy(a, b in.PredicateProxy) bool {
	switch p := a.(type) {
	case *in.FPredicateProxy:
		q, ok := b.(*in.FPredicateProxy)
		return ok && p.Name == q.Name
	case *in.MPredicateProxy:
		q, ok := b.(*in.MPredicateProxy)
		return ok && p.Name == q.Name && p.UniqueName == q.UniqueName
	default:
		panic(fmt.Sprintf("unexpected predicate proxy %T", a))
	}
}

func (d *DefuncComponentImpl) Construct(predicate in.PredicateProxy, predTs []in.Type, args []vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	return construct(d, predicate, predTs, args, pos, info, errT, ctx)
}

func predicateFormals(prefix string, types []vpr.Type) []*vpr.LocalVarDecl {
	formals := make([]*vpr.LocalVarDecl, len(types))
	for i, typ := range types {
		formals[i] = vpr.NewLocalVarDecl(fmt.Sprintf("%s%d", prefix, i), typ, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	}
	return formals
}

// domainFunc is Scala's vpr.DomainFunc(name, formalArgs, typ)(domainName = domainName(S)).
func (k *predicateKind) domainFunc(name string, formalArgs []vpr.AnyLocalVarDecl) *vpr.DomainFunc {
	return vpr.NewDomainFunc(name, formalArgs, k.domainType(), false, rt.None[string](),
		vpr.NoPosition, vpr.NoInfo, k.domainName(), vpr.NoTrafos)
}

func (k *predicateKind) makeFunc(id int) *vpr.DomainFunc {
	rt.Require(id >= 0 && id < len(k.constructors) && k.constructors[id].appliedArgsReady, nil)
	decls := predicateFormals("x", k.constructors[id].appliedArgs)
	formals := make([]vpr.AnyLocalVarDecl, len(decls))
	for i, decl := range decls {
		formals[i] = decl
	}
	return k.domainFunc(fmt.Sprintf("%s_make_%d", k.domainName(), id), formals)
}

// domainFuncApp is Scala's vpr.DomainFuncApp(func, args, Map.empty)(pos, info, errT).
func domainFuncApp(fn *vpr.DomainFunc, args []vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	return vpr.DomainFuncAppObj.Apply(fn, args, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), pos, info, errT)
}

func (d *DefuncComponentImpl) Make(id *big.Int, args []vpr.Exp, resTs []in.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	kind := d.embedPredType(resTs, ctx)
	rt.Require(id != nil && id.IsInt64() && id.Sign() >= 0 && id.Int64() < int64(len(kind.constructors)), nil)
	return domainFuncApp(kind.makeFunc(int(id.Int64())), args, pos, info, errT)
}

func (d *DefuncComponentImpl) Instance(base vpr.Exp, baseTs []in.Type, args []vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) *vpr.PredicateAccess {
	kind := d.embedPredType(baseTs, ctx)
	return vpr.NewPredicateAccess(append([]vpr.Exp{base}, args...), kind.evalName(), pos, info, errT)
}

func (d *DefuncComponentImpl) Default(ts []in.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	kind := d.embedPredType(ts, ctx)
	if kind.defaultFunc == nil {
		kind.defaultFunc = kind.domainFunc(kind.domainName()+"_default", nil)
	}
	return domainFuncApp(kind.defaultFunc, nil, pos, info, errT)
}

func (d *DefuncComponentImpl) Finalize(addMemberFn func(vpr.Member)) {
	// DefuncComponentImpl.scala, finalize: both loops traverse the immutable Set encounteredTokens.
	hashes := make([]int32, len(d.encounteredKinds))
	for i, k := range d.encounteredKinds {
		hashes[i] = scalaStringHash(k.token)
	}
	order := scalaCollectionOrder(hashes)
	for _, i := range order {
		addMemberFn(d.encounteredKinds[i].genDomain())
	}
	for _, i := range order {
		addMemberFn(d.encounteredKinds[i].genEval())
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

func (k *predicateKind) genDomain() vpr.Member {
	// DefuncComponentImpl.scala, genDomain: `for (id <- ids) funcs ::= makeFunc(S, id)` traverses the
	// immutable Set of identifiers and prepends. The `##` of an identifier is its value.
	hashes := make([]int32, len(k.constructors))
	for id := range hashes {
		hashes[id] = int32(id)
	}
	ids := scalaCollectionOrder(hashes)
	var funcs []*vpr.DomainFunc
	for i := len(ids) - 1; i >= 0; i-- {
		funcs = append(funcs, k.makeFunc(ids[i]))
	}
	if k.defaultFunc != nil {
		funcs = append(funcs, k.defaultFunc)
	}
	return vpr.NewDomain(k.domainName(), funcs, nil, nil, rt.None[rt.Map[string, string]](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
}

func (k *predicateKind) genEval() vpr.Member {
	base := vpr.NewLocalVarDecl("p", k.domainType(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	formals := append([]*vpr.LocalVarDecl{base}, predicateFormals("y", k.kindArgs)...)
	// Deliberately abstract: fold and unfold transfer permission to and from eval.
	return vpr.NewPredicate(k.evalName(), formals, rt.None[vpr.Exp](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
}
