// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/ast/internal/Program.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06,
// `class LookupTable(...)`. Scala keys maps by case-class structural equality; Go has no
// structural equality for the node types, so maps keyed by a Type are keyed by its String(),
// maps keyed by a proxy by its uniqueName (MethodProxy, MPredicateProxy) or else its name, and
// maps keyed by (String, Addressability) by a comparable struct. The desugarer fills the maps
// with the same keys. SortedSet is a duplicate-free slice kept sorted by the Scala ordering
// (Type.compare via Names.serializeType; MemberProxy.compare via uniqueName), so member order
// is consistent across runs, as the Scala comment requires.
//
// GetImplementations, GetMembers and GetMPredicates follow the iteration order of the Scala Maps.
// Above four entries that order is a function of the keys' hash codes. Up to four entries it is the
// insertion order: for the implementations that order is again determined by hash codes, because
// Desugar.scala:127 builds the map with groupMapReduce; for the members it follows from the order of
// the implementations, because Desugar.scala:148 takes the keys from there; for the predicates it has
// to be recorded with RecordMPredicateOrder.
//
// Scala's lookup methods throw NoSuchElementException for a missing key. The Lookup* methods
// return nil instead, and their callers raise the exception.
package internal

import (
	"cmp"
	"fmt"
	"iter"
	"math/big"
	"math/bits"
	"reflect"
	"slices"
	"strings"
	"unicode/utf16"

	"gobra-direct/theory"
	"gobra-direct/util"
)

// typeKey is the map key for a Type: its rendering.
type typeKey string

func keyOfType(t Type) typeKey { return typeKey(t.String()) }

// definedTypesKey is Scala's (String, Addressability).
type definedTypesKey struct {
	Name          string
	Addressability theory.Addressability
}

// itfImplKey is Scala's (Type, InterfaceT, String) of implementationProofPredicateAliases.
type itfImplKey struct {
	Impl typeKey
	Itf  typeKey
	Name string
}

// LookupTable mirrors `class LookupTable(definedTypes, definedMethods, ..., implementationProofPredicateAliases)`.
type LookupTable struct {
    // A source table has exactly these retained immutable maps, not a
    // shadow projection through the ordinary native string-key maps.
    scopedSource *ScopedSourceLookupTableFields
    scopedTransitive *scopedLookupTransitiveCache
	definedTypes                      map[definedTypesKey]Type
	definedMethods                    map[string]MethodLikeMember
	definedFunctions                  map[string]FunctionLikeMember
	definedMPredicates                map[string]MPredicateLikeMember
	definedFPredicates                map[string]FPredicateLikeMember
	definedFuncLiterals               map[string]FunctionLitLike
	directMemberProxies               map[typeKey][]MemberProxy
	directInterfaceImplementations    map[typeKey][]Type
	implementationProofPredicateAliases map[itfImplKey]*FPredicateProxy

	// mPredicateOrder is the recorded insertion order of definedMPredicates, by uniqueName.
	mPredicateOrder []string

	transitiveOnce  chan struct{}
	transitiveDone  bool
	transitiveImpls map[typeKey][]Type
	// transitiveImplOrder is the Scala iteration order of the keys of transitiveImpls.
	transitiveImplOrder []typeKey
	transitiveProxies map[typeKey][]MemberProxy
}

// NewLookupTable mirrors the constructor with all-empty defaults.
func NewLookupTable() *LookupTable {
	return &LookupTable{
		definedTypes:                      map[definedTypesKey]Type{},
		definedMethods:                    map[string]MethodLikeMember{},
		definedFunctions:                  map[string]FunctionLikeMember{},
		definedMPredicates:                map[string]MPredicateLikeMember{},
		definedFPredicates:                map[string]FPredicateLikeMember{},
		definedFuncLiterals:               map[string]FunctionLitLike{},
		directMemberProxies:               map[typeKey][]MemberProxy{},
		directInterfaceImplementations:    map[typeKey][]Type{},
		implementationProofPredicateAliases: map[itfImplKey]*FPredicateProxy{},
	}
}

// DefinedTypes / Defined* expose the `private[internal]` constructor maps to this package.
func (l *LookupTable) DefinedTypes() map[definedTypesKey]Type { l.rejectScopedRaw("DefinedTypes"); return l.definedTypes }
func (l *LookupTable) DefinedMethods() map[string]MethodLikeMember { l.rejectScopedRaw("DefinedMethods"); return l.definedMethods }
func (l *LookupTable) DefinedFunctions() map[string]FunctionLikeMember { l.rejectScopedRaw("DefinedFunctions"); return l.definedFunctions }
func (l *LookupTable) DefinedMPredicates() map[string]MPredicateLikeMember { l.rejectScopedRaw("DefinedMPredicates"); return l.definedMPredicates }
func (l *LookupTable) DefinedFPredicates() map[string]FPredicateLikeMember { l.rejectScopedRaw("DefinedFPredicates"); return l.definedFPredicates }
func (l *LookupTable) DefinedFuncLiterals() map[string]FunctionLitLike { l.rejectScopedRaw("DefinedFuncLiterals"); return l.definedFuncLiterals }
func (l *LookupTable) DirectMemberProxies() map[typeKey][]MemberProxy { l.rejectScopedRaw("DirectMemberProxies"); return l.directMemberProxies }
func (l *LookupTable) DirectInterfaceImplementations() map[typeKey][]Type { l.rejectScopedRaw("DirectInterfaceImplementations"); return l.directInterfaceImplementations }
func (l *LookupTable) ImplementationProofPredicateAliases() map[itfImplKey]*FPredicateProxy { l.rejectScopedRaw("ImplementationProofPredicateAliases"); return l.implementationProofPredicateAliases }

// LookupType mirrors `def lookup(t: DefinedT): Type = definedTypes(t.name, t.addressability)`.
func (l *LookupTable) LookupType(t *DefinedT) Type {
    if l.scopedSource!=nil{return l.scopedLookupDefinedType(t)}
	return l.definedTypes[definedTypesKey{t.Name, t.GetAddressability()}]
}

// Lookup mirrors the five overloaded `def lookup(p: P)` of Program.scala:54-58, which Scala resolves on the
// proxy's static type. Go has no overloads, so one method dispatches on the dynamic type. The five overloads
// return five different types (MethodLikeMember, FunctionLikeMember, MPredicateLikeMember,
// FPredicateLikeMember, FunctionLitLike); their only common supertype in the pinned hierarchy is Node
// (Member extends Node; FunctionLitLike extends Lit extends Expr extends Node), so Lookup returns Node and
// callers type-switch on the concrete member, as CGEdgesTerminationTransform.scala:42 does. A proxy type the
// pinned table cannot look up is a Violation, not a nil result.
func (l *LookupTable) Lookup(p Proxy) Node {
	switch x := p.(type) {
	case *MethodProxy:
		return l.LookupMethod(x)
	case *FunctionProxy:
		return l.LookupFunction(x)
	case *MPredicateProxy:
		return l.LookupMPredicate(x)
	case *FPredicateProxy:
		return l.LookupFPredicate(x)
	case *FunctionLitProxy:
		return l.LookupFunctionLit(x)
	default:
		util.Violation("LookupTable.Lookup: unexpected member proxy of type " + reflect.TypeOf(p).String())
		return nil
	}
}

// LookupMethod mirrors `def lookup(m: MethodProxy): MethodLikeMember = definedMethods(m)`.
func (l *LookupTable) LookupMethod(m *MethodProxy) MethodLikeMember {
    if l.scopedSource!=nil{return scopedLookupProxyApply(l.scopedSource.Methods,m)}
    return l.definedMethods[m.UniqueName]
}

// LookupFunction mirrors `def lookup(f: FunctionProxy): FunctionLikeMember`.
func (l *LookupTable) LookupFunction(f *FunctionProxy) FunctionLikeMember {
    if l.scopedSource!=nil{return scopedLookupProxyApply(l.scopedSource.Functions,f)}
    return l.definedFunctions[f.Name]
}

// LookupMPredicate mirrors `def lookup(m: MPredicateProxy): MPredicateLikeMember`.
func (l *LookupTable) LookupMPredicate(m *MPredicateProxy) MPredicateLikeMember {
    if l.scopedSource!=nil{return scopedLookupProxyApply(l.scopedSource.MPredicates,m)}
    return l.definedMPredicates[m.UniqueName]
}

// LookupFPredicate mirrors `def lookup(f: FPredicateProxy): FPredicateLikeMember`.
func (l *LookupTable) LookupFPredicate(f *FPredicateProxy) FPredicateLikeMember {
    if l.scopedSource!=nil{return scopedLookupProxyApply(l.scopedSource.FPredicates,f)}
    return l.definedFPredicates[f.Name]
}

// LookupFunctionLit mirrors `def lookup(l: FunctionLitProxy): FunctionLitLike`.
func (l *LookupTable) LookupFunctionLit(lit *FunctionLitProxy) FunctionLitLike {
    if l.scopedSource!=nil{return scopedLookupProxyApply(l.scopedSource.FuncLiterals,lit)}
    return l.definedFuncLiterals[lit.Name]
}

func values[M comparable, V any](m map[M]V) []V {
	out := make([]V, 0, len(m))
	for _, v := range m {
		out = append(out, v)
	}
	return out
}

// GetMethods mirrors `def getMethods: Iterable[MethodLikeMember] = definedMethods.values`.
func (l *LookupTable) GetMethods() []MethodLikeMember {
    if l.scopedSource!=nil{return scopedLookupValues(l.scopedSource.Methods)}
    return values(l.definedMethods)
}

// GetFunctions mirrors `def getFunctions`.
func (l *LookupTable) GetFunctions() []FunctionLikeMember {
    if l.scopedSource!=nil{return scopedLookupValues(l.scopedSource.Functions)}
    return values(l.definedFunctions)
}

// GetMPredicates mirrors `def getMPredicates`, in the iteration order of the Scala Map.
func (l *LookupTable) GetMPredicates() []MPredicateLikeMember {
    if l.scopedSource!=nil{return scopedLookupValues(l.scopedSource.MPredicates)}
	keys := l.mPredicateKeys()
	out := make([]MPredicateLikeMember, len(keys))
	for i, k := range keys {
		out[i] = l.definedMPredicates[k]
	}
	return out
}

// RecordMPredicateOrder records the insertion order of definedMPredicates, by uniqueName. Successive
// calls append, and a repeated name keeps its first position, as in `desugarers.flatMap(f).toMap`.
func (l *LookupTable) RecordMPredicateOrder(uniqueNames []string) {
    l.rejectScopedRaw("RecordMPredicateOrder")
	l.mPredicateOrder = append(l.mPredicateOrder, uniqueNames...)
}

// mPredicateKeys returns the keys of definedMPredicates in the iteration order of the Scala Map.
// Unrecorded keys count as inserted last, by uniqueName: Desugar.scala:135 appends the built-in
// predicates to the declared ones.
func (l *LookupTable) mPredicateKeys() []string {
	rest := make([]string, 0, len(l.definedMPredicates))
	for k := range l.definedMPredicates {
		rest = append(rest, k)
	}
	slices.SortFunc(rest, compareStrings)
	order := make([]string, 0, len(rest))
	seen := make(map[string]bool, len(rest))
	for _, k := range slices.Concat(l.mPredicateOrder, rest) {
		if _, ok := l.definedMPredicates[k]; ok && !seen[k] {
			seen[k] = true
			order = append(order, k)
		}
	}
	return scalaMapOrder(order, func(k string) uint32 {
		proxy := l.definedMPredicates[k].GetName()
		return scala213HashImprove(scalaCaseClassHash("MPredicateProxy", proxy.Name, proxy.UniqueName))
	})
}

// interfaceOfKey returns the InterfaceT that keyOfType rendered as k.
func interfaceOfKey(k typeKey) *InterfaceT {
	const hole = "\x00"
	for _, addressability := range []theory.Addressability{theory.Exclusive, theory.Shared} {
		prefix, suffix, _ := strings.Cut(NewInterfaceT(hole, addressability).String(), hole)
		if rest, ok := strings.CutPrefix(string(k), prefix); ok {
			if name, ok := strings.CutSuffix(rest, suffix); ok {
				return NewInterfaceT(name, addressability)
			}
		}
	}
	util.Violation("expected an interface type, but got " + string(k))
	return nil
}

// interfaceKeyHash is `##` of the InterfaceT that keyOfType rendered as k.
func interfaceKeyHash(k typeKey) uint32 { return scalaTypeHash(interfaceOfKey(k)) }

// scalaMutableMapOrder returns the iteration order of a Scala 2.13 mutable.HashMap with at most
// eleven keys, i.e. with the initial table of 16 buckets: buckets ascending, and within a bucket
// by ascending signed hash. mutable/HashMap.scala improves a hash by `h ^ (h >>> 16)`.
func scalaMutableMapOrder[K any](keys []K, hash func(K) uint32) []K {
	improved := func(k K) int32 {
		h := hash(k)
		return int32(h ^ h>>16)
	}
	out := slices.Clone(keys)
	slices.SortStableFunc(out, func(a, b K) int {
		x, y := improved(a), improved(b)
		return cmp.Or(cmp.Compare(x&15, y&15), cmp.Compare(x, y))
	})
	return out
}

// javaStringHash mirrors java.lang.String.hashCode.
func javaStringHash(s string) uint32 {
	var h uint32
	for _, c := range utf16.Encode([]rune(s)) {
		h = 31*h + uint32(c)
	}
	return h
}

// scalaCaseClassHash is scalaProductHash for constructor arguments that hash like the given strings.
func scalaCaseClassHash(className string, args ...string) uint32 {
	hashes := make([]uint32, len(args))
	for i, arg := range args {
		hashes[i] = javaStringHash(arg)
	}
	return scalaProductHash(className, hashes)
}

// scalaProductHash mirrors the hashCode that scalac 2.13.18 synthesizes (SyntheticMethods.scala,
// MurmurHash3.productHash) for a case class with at least one constructor argument, given the hashes
// of the arguments.
// Algorithm: Scala 2.13.18 MurmurHash3.scala, copyright EPFL and Lightbend, Inc. dba Akka, licensed
// under Apache License 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
func scalaProductHash(className string, args []uint32) uint32 {
	h := murmurMix(0xcafebabe, javaStringHash(className))
	for _, arg := range args {
		h = murmurMix(h, arg)
	}
	return murmurAvalanche(h ^ uint32(len(args)))
}

// scalaVectorHash mirrors MurmurHash3.indexedSeqHash(_, seqSeed), the hashCode of a Vector, given the
// hashes of the elements. Two or more hashes in arithmetic progression hash like a Range. The
// progression is only compared from the third element on, and a step of zero does not count there.
func scalaVectorHash(elems []uint32) uint32 {
	h := javaStringHash("Seq")
	if len(elems) < 2 {
		for _, elem := range elems {
			h = murmurMix(h, elem)
		}
		return murmurAvalanche(h ^ uint32(len(elems)))
	}
	step := elems[1] - elems[0]
	isRange := true
	for i := 2; i < len(elems); i++ {
		if step == 0 || elems[i]-elems[i-1] != step {
			isRange = false
		}
	}
	if isRange {
		h = murmurMix(h, elems[0])
		return murmurAvalanche(murmurMix(murmurMix(h, step), elems[len(elems)-1]))
	}
	for _, elem := range elems {
		h = murmurMix(h, elem)
	}
	return murmurAvalanche(h ^ uint32(len(elems)))
}

// murmurMix mirrors MurmurHash3.mix.
func murmurMix(h, data uint32) uint32 {
	k := bits.RotateLeft32(data*0xcc9e2d51, 15) * 0x1b873593
	return bits.RotateLeft32(h^k, 13)*5 + 0xe6546b64
}

// murmurAvalanche mirrors MurmurHash3.avalanche.
func murmurAvalanche(h uint32) uint32 {
	h ^= h >> 16
	h *= 0x85ebca6b
	h ^= h >> 13
	h *= 0xc2b2ae35
	return h ^ h>>16
}

// scalaBigIntHash mirrors scala.math.BigInt.hashCode: the hash of a Long if the value fits, and
// java.math.BigInteger.hashCode otherwise.
func scalaBigIntHash(x *big.Int) uint32 {
	if x.IsInt64() {
		n := x.Int64()
		if int64(int32(n)) == n {
			return uint32(n)
		}
		return uint32(n) ^ uint32(uint64(n)>>32)
	}
	// The magnitude as big-endian 32-bit words.
	magnitude := x.Bytes()
	magnitude = append(make([]byte, (4-len(magnitude)%4)%4), magnitude...)
	var h uint32
	for i := 0; i < len(magnitude); i += 4 {
		h = 31*h + (uint32(magnitude[i])<<24 | uint32(magnitude[i+1])<<16 | uint32(magnitude[i+2])<<8 | uint32(magnitude[i+3]))
	}
	if x.Sign() < 0 {
		h = -h
	}
	return h
}

// scalaTypeHash is `##` of a Type, or of a value that occurs in the first parameter list of one of
// the Type case classes of Program.scala:1378-1657 (or of Field, Program.scala:180). None of these
// classes overrides hashCode, and none of the values has an identity hash code, so that the hash is
// the same in every run of the JVM.
func scalaTypeHash(x any) uint32 {
	switch x := x.(type) {
	case string:
		return javaStringHash(x)
	case bool:
		if x {
			return 1231
		}
		return 1237
	case *big.Int:
		return scalaBigIntHash(x)
	case theory.Addressability:
		// The hashCode of a case object is that of its name.
		return javaStringHash(x.String())
	case *VoidT:
		return javaStringHash("VoidT")
	case *SortT:
		return javaStringHash("SortT")
	case util.IntegerKind:
		// TypeBounds.scala:34: `sealed abstract case class IntegerKind(name: String)`. The kinds are
		// plain objects that inherit its hashCode.
		return scalaCaseClassHash("IntegerKind", x.Name())
	}
	v := reflect.ValueOf(x)
	switch v.Kind() {
	case reflect.Slice:
		elems := make([]uint32, v.Len())
		for i := range elems {
			elems[i] = scalaTypeHash(v.Index(i).Interface())
		}
		return scalaVectorHash(elems)
	case reflect.Pointer:
		if v = v.Elem(); v.Kind() == reflect.Struct && v.Type().PkgPath() == internalPkgPath {
			// The Go structs have the names of the case classes, and their fields the same order.
			var args []uint32
			for _, arg := range constructorArguments(v) {
				args = append(args, scalaTypeHash(arg.Interface()))
			}
			return scalaProductHash(v.Type().Name(), args)
		}
	}
	util.Violation(fmt.Sprintf("no Scala hash code is known for %T", x))
	return 0
}

// GetFPredicates mirrors `def getFPredicates`.
func (l *LookupTable) GetFPredicates() []FPredicateLikeMember {
    if l.scopedSource!=nil{return scopedLookupValues(l.scopedSource.FPredicates)}
    return values(l.definedFPredicates)
}

// LookupImplementations mirrors `def lookupImplementations(t: InterfaceT) = getImplementations.getOrElse(t.withAddressability(Exclusive), SortedSet.empty)`.
func (l *LookupTable) LookupImplementations(t *InterfaceT) []Type {
	l.computeTransitive()
	if ts, ok := l.transitiveImpls[keyOfType(t.WithAddressability(theory.Exclusive))]; ok {
		return ts
	}
	return []Type{}
}

// LookupNonInterfaceImplementations mirrors `lookupImplementations(t).filterNot(_.isInstanceOf[InterfaceT])`.
func (l *LookupTable) LookupNonInterfaceImplementations(t *InterfaceT) []Type {
    if l.scopedSource!=nil{
        // The sole current source consumer immediately calls .toVector
        // (InterfaceEncoding.scala704). Preserve the actual filtered
        // SortedSet builder result before projecting its iterator.
        filtered,selected:=l.ScopedSourceLookupNonInterfaceImplementations(t)
        if !selected{panic(ScopedLookupTableUnavailable{Stage:"lookupNonInterfaceImplementations source mode"})}
        values,ok:=filtered.Elements()
        if !ok{panic(ScopedLookupTableUnavailable{Stage:"lookupNonInterfaceImplementations.toVector"})}
        return values
    }
	var out []Type
	for _, x := range l.LookupImplementations(t) {
		if _, isItf := x.(*InterfaceT); !isItf {
			out = append(out, x)
		}
	}
	return out
}

// LookupMembers mirrors `def lookupMembers(t: Type) = getMembers.getOrElse(t.withAddressability(Exclusive), SortedSet.empty)`.
func (l *LookupTable) LookupMembers(t Type) []MemberProxy {
	l.computeTransitive()
	if ps, ok := l.transitiveProxies[keyOfType(t.WithAddressability(theory.Exclusive))]; ok {
		return ps
	}
	return []MemberProxy{}
}

// LookupMember mirrors `def lookup(t: Type, name: String): Option[MemberProxy] = lookupMembers(t).find(_.name == name)`.
func (l *LookupTable) LookupMember(t Type, name string) (MemberProxy, bool) {
    if l.scopedSource!=nil{return l.scopedSourceLookupMember(t,name)}
	for _, p := range l.LookupMembers(t) {
		if p.GetName() == name {
			return p, true
		}
	}
	return nil, false
}

// LookupImplementationPredicate mirrors `def lookupImplementationPredicate(impl, itf, name): Option[PredicateProxy]`
// = lookup(impl, name).collect { case m: MPredicateProxy => m }.orElse(implementationProofPredicateAliases.get(impl, itf, name)).
// The result is the PredicateProxy interface value itself, not a pointer to it. Failed lookup returns (nil, false).
func (l *LookupTable) LookupImplementationPredicate(impl Type, itf *InterfaceT, name string) (PredicateProxy, bool) {
    if l.scopedSource!=nil{return l.scopedSourceLookupImplementationPredicate(impl,itf,name)}
	if m, ok := l.LookupMember(impl, name); ok {
		if p, isPred := m.(*MPredicateProxy); isPred {
			return p, true
		}
	}
	if p, ok := l.implementationProofPredicateAliases[itfImplKey{keyOfType(impl), keyOfType(itf), name}]; ok {
		return p, true
	}
	return nil, false
}

// GetImplementations mirrors `def getImplementations = transitiveInterfaceImplementations`: the
// entries, in the iteration order of the Scala Map.
func (l *LookupTable) GetImplementations() iter.Seq2[typeKey, []Type] {
	l.computeTransitive()
	return func(yield func(typeKey, []Type) bool) {
		for _, k := range l.transitiveImplOrder {
			if !yield(k, l.transitiveImpls[k]) {
				return
			}
		}
	}
}

// GetMembers mirrors `def getMembers = transitiveMemberProxies`: the entries, in the iteration order
// of the Scala Map.
func (l *LookupTable) GetMembers() iter.Seq2[Type, []MemberProxy] {
	l.computeTransitive()
	keys := l.memberKeys()
	return func(yield func(Type, []MemberProxy) bool) {
		for _, t := range keys {
			if !yield(t, l.transitiveProxies[keyOfType(t)]) {
				return
			}
		}
	}
}

// memberKeys returns the keys of transitiveProxies in the iteration order of the Scala Map.
//
// The keys are those of directMemberProxies, which Desugar.computeMemberProxies derives from the
// direct implementations: `itfImpls.flatMap{ case (k, v) => v union Set(k) }.toSet`
// (Desugar.scala:148). Hence, up to four keys are inserted by interface, and for each interface in
// the order of the SortedSet; keys.map (:149) and pairs.toMap (:174) keep that order. The
// transitive closure (Program.scala:117) only updates entries that exist, which keeps their position,
// because every interface that it reaches is one of the keys. More than four keys are ordered by hash.
// (Two of them with the same 32-bit hash would have the order of `pairs`, which is not modelled.)
func (l *LookupTable) memberKeys() []Type {
	var keys []Type
	seen := map[typeKey]bool{}
	for _, k := range l.directImplementationKeys() {
		for _, t := range sortedSet(CompareType, l.directInterfaceImplementations[k], []Type{interfaceOfKey(k)}) {
			if key := keyOfType(t); !seen[key] {
				seen[key] = true
				keys = append(keys, t)
			}
		}
	}
	for k := range l.transitiveProxies {
		util.ViolationCondition(seen[k], func() string {
			return "the order of the members is unknown, because " + string(k) + " does not occur in the implementation relation"
		})
	}
	util.ViolationCondition(len(seen) == len(l.transitiveProxies), func() string {
		return "the order of the members is unknown, because a type of the implementation relation has no member set"
	})
	return scalaMapOrder(keys, func(t Type) uint32 { return scala213HashImprove(scalaTypeHash(t)) })
}

// directImplementationKeys returns the keys of directInterfaceImplementations in the iteration order
// of the Scala Map that groupMapReduce builds from a mutable.HashMap (Desugar.scala:127).
func (l *LookupTable) directImplementationKeys() []typeKey {
	keys := make([]typeKey, 0, len(l.directInterfaceImplementations))
	for k := range l.directInterfaceImplementations {
		keys = append(keys, k)
	}
	slices.Sort(keys)
	if len(keys) <= 4 {
		return scalaMutableMapOrder(keys, interfaceKeyHash)
	}
	return scalaMapOrder(keys, improvedInterfaceKeyHash)
}

func improvedInterfaceKeyHash(k typeKey) uint32 { return scala213HashImprove(interfaceKeyHash(k)) }

// Merge mirrors `def merge(other)`: a table with all maps unioned (other's entries win).
func (l *LookupTable) Merge(other *LookupTable) *LookupTable {
    if l.scopedSource!=nil{return l.scopedSourceMerge(other)}
    other.rejectScopedRaw("Merge")
	m := NewLookupTable()
	unionT := func(a, b map[definedTypesKey]Type) map[definedTypesKey]Type {
		out := make(map[definedTypesKey]Type, len(a)+len(b))
		for k, v := range a {
			out[k] = v
		}
		for k, v := range b {
			out[k] = v
		}
		return out
	}
	m.definedTypes = unionT(l.definedTypes, other.definedTypes)
	unionS := func(a, b map[string]MethodLikeMember) map[string]MethodLikeMember {
		out := map[string]MethodLikeMember{}
		for k, v := range a {
			out[k] = v
		}
		for k, v := range b {
			out[k] = v
		}
		return out
	}
	m.definedMethods = unionS(l.definedMethods, other.definedMethods)
	uf := func(a, b map[string]FunctionLikeMember) map[string]FunctionLikeMember {
		out := map[string]FunctionLikeMember{}
		for k, v := range a {
			out[k] = v
		}
		for k, v := range b {
			out[k] = v
		}
		return out
	}
	m.definedFunctions = uf(l.definedFunctions, other.definedFunctions)
	ump := func(a, b map[string]MPredicateLikeMember) map[string]MPredicateLikeMember {
		out := map[string]MPredicateLikeMember{}
		for k, v := range a {
			out[k] = v
		}
		for k, v := range b {
			out[k] = v
		}
		return out
	}
	m.definedMPredicates = ump(l.definedMPredicates, other.definedMPredicates)
	m.RecordMPredicateOrder(l.mPredicateKeys())
	m.RecordMPredicateOrder(other.mPredicateKeys())
	ufp := func(a, b map[string]FPredicateLikeMember) map[string]FPredicateLikeMember {
		out := map[string]FPredicateLikeMember{}
		for k, v := range a {
			out[k] = v
		}
		for k, v := range b {
			out[k] = v
		}
		return out
	}
	m.definedFPredicates = ufp(l.definedFPredicates, other.definedFPredicates)
	ufl := func(a, b map[string]FunctionLitLike) map[string]FunctionLitLike {
		out := map[string]FunctionLitLike{}
		for k, v := range a {
			out[k] = v
		}
		for k, v := range b {
			out[k] = v
		}
		return out
	}
	m.definedFuncLiterals = ufl(l.definedFuncLiterals, other.definedFuncLiterals)
	umpx := func(a, b map[typeKey][]MemberProxy) map[typeKey][]MemberProxy {
		out := map[typeKey][]MemberProxy{}
		for k, v := range a {
			out[k] = v
		}
		for k, v := range b {
			out[k] = v
		}
		return out
	}
	m.directMemberProxies = umpx(l.directMemberProxies, other.directMemberProxies)
	uimpl := func(a, b map[typeKey][]Type) map[typeKey][]Type {
		out := map[typeKey][]Type{}
		for k, v := range a {
			out[k] = v
		}
		for k, v := range b {
			out[k] = v
		}
		return out
	}
	m.directInterfaceImplementations = uimpl(l.directInterfaceImplementations, other.directInterfaceImplementations)
	ual := func(a, b map[itfImplKey]*FPredicateProxy) map[itfImplKey]*FPredicateProxy {
		out := map[itfImplKey]*FPredicateProxy{}
		for k, v := range a {
			out[k] = v
		}
		for k, v := range b {
			out[k] = v
		}
		return out
	}
	m.implementationProofPredicateAliases = ual(l.implementationProofPredicateAliases, other.implementationProofPredicateAliases)
	return m
}

// sortedSet is the union of SortedSets: elements that compare equal are one element, and the
// leftmost of them is kept, as `++` does. The arguments are not modified.
func sortedSet[E any](compare func(l, r E) int, sets ...[]E) []E {
	all := slices.Concat(sets...)
	slices.SortStableFunc(all, compare)
	return slices.CompactFunc(all, func(l, r E) bool { return compare(l, r) == 0 })
}

func compareMembers(l, r MemberProxy) int { return l.Compare(r) }

// mergeProxies mirrors `def mergeProxies(l, r)`: of several proxies with the same name, the first
// in the sorted set is kept.
func mergeProxies(left, right []MemberProxy) []MemberProxy {
	var out []MemberProxy
	seen := map[string]struct{}{}
	for _, x := range sortedSet(compareMembers, left, right) {
		if _, dup := seen[x.GetName()]; dup {
			// method redeclarations are currently rejected
			if _, isPred := x.(PredicateProxy); !isPred {
				util.Violation("Found re-declaration or override of " + x.String() + ", which is currently not supported")
			}
			continue // always take first in sorted set
		}
		seen[x.GetName()] = struct{}{}
		out = append(out, x)
	}
	return out
}

// computeTransitive mirrors `private lazy val (transitiveInterfaceImplementations, transitiveMemberProxies)`.
func (l *LookupTable) computeTransitive() {
    l.rejectScopedRaw("transitive source table not yet bound")
	if l.transitiveDone {
		return
	}
	res := map[typeKey][]Type{}
	resMemberProxies := map[typeKey][]MemberProxy{}
	for k, v := range l.directMemberProxies {
		resMemberProxies[k] = sortedSet(compareMembers, v)
	}
	for k, v := range l.directInterfaceImplementations {
		res[k] = sortedSet(CompareType, v)
	}
	direct := l.directImplementationKeys()
	order := slices.Clone(direct)
	for _, key := range direct {
		for _, t := range res[key] {
			if itf, ok := t.(*InterfaceT); ok {
				k := keyOfType(itf)
				if _, present := res[k]; !present {
					res[k] = []Type{}
					order = append(order, k)
				}
			}
		}
	}
	order = scalaMapOrder(order, improvedInterfaceKeyHash)

	// Scala: `val mapsTo = temp.compose[Type]{ case t: InterfaceT => t }` is built from the initial
	// value of temp. Reassigning temp does not affect it, so every round follows one direct edge.
	mapsTo := make(map[typeKey][]Type, len(res))
	for k, v := range res {
		mapsTo[k] = v
	}
	temp := mapsTo
	for change := true; change; {
		change = false
		next := make(map[typeKey][]Type, len(temp))
		for _, key := range order {
			var reached []Type
			for _, t := range temp[key] {
				itf, ok := t.(*InterfaceT)
				if !ok {
					continue
				}
				k := keyOfType(itf)
				set, ok := mapsTo[k]
				if !ok {
					continue
				}
				change = true
				res[key] = sortedSet(CompareType, res[key], set)
				resMemberProxies[k] = mergeProxies(resMemberProxies[k], resMemberProxies[key])
				reached = sortedSet(CompareType, reached, set)
			}
			next[key] = reached
		}
		temp = next
	}
	l.transitiveImpls = res
	l.transitiveImplOrder = order
	l.transitiveProxies = resMemberProxies
	l.transitiveDone = true
}
