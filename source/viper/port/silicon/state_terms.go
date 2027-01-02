// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/state/Terms.scala

package silicon

import (
	"fmt"
	"math/big"
	"reflect"
	"strings"
	"sync"
	"sync/atomic"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// Node: sealed trait Node { def toString: String }
type Node interface {
	Is_Node()
	String() string
}

// Symbol: sealed trait Symbol extends Node { def id: Identifier }
type Symbol interface {
	Node
	Is_Symbol()
	Id() Identifier
}

/*
 * Sorts
 */

// Sort: sealed trait Sort extends Symbol
type Sort interface {
	Symbol
	Is_Sort()
}

// sortBase holds the identifier shared by all sorts (Scala: val id / toString).
type sortBase struct {
 sourceSpecial *sourceSpecialSortOwner
 sourceAtomic *sourceAtomicSortOwner
 sourceComposite *sourceCompositeSortOwner
	id Identifier
}

func (*sortBase) Is_Node()         {}
func (*sortBase) Is_Symbol()       {}
func (*sortBase) Is_Sort()         {}
func (s *sortBase) Id() Identifier { if s.sourceSpecial!=nil{if s.sourceSpecial.base!=s{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source special Sort copied base"})};id,k:=sourceSpecialSortId(s.sourceSpecial.self);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source special Sort id"})};return id}; if s.sourceComposite!=nil&&(s.sourceComposite.base!=s||!sourceCompositeSortKnown(s.sourceComposite.self)){panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source composite Sort id"})}; if s.sourceAtomic!=nil&&(s.sourceAtomic.base!=s||!sourceAtomicSortKnown(s.sourceAtomic.self)){panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source atomic Sort id"})};return s.id }
func (s *sortBase) String() string { if s.sourceSpecial!=nil{if s.sourceSpecial.base!=s{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source special Sort copied base"})};v,k:=sourceSpecialSortString(s.sourceSpecial.self);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source special Sort String"})};return v}; if s.sourceComposite!=nil{if s.sourceComposite.base!=s{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source composite Sort copied base"})};v,k:=sourceCompositeSortString(s.sourceComposite.self);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source composite Sort string"})};return v}; if s.sourceAtomic!=nil{if s.sourceAtomic.base!=s{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source atomic Sort copied base"})};v,k:=sourceAtomicSortString(s.sourceAtomic.self);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source atomic Sort string"})};return v};return rt.Str(s.id) }

// SortsT: object sorts
type SortsT struct{ _ byte }

var Sorts = &SortsT{}

// SnapT: case object Snap extends Sort
type SnapT struct{ sortBase }

var Snap = &SnapT{sortBase{id:IdentifierObj.Apply("Snap")}}

func (*SnapT) ProductPrefix() string  { return "Snap" }
func (x *SnapT) ProductElements() []any { if x.sourceAtomic!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source atomic Sort native product held"})};return nil }

// IntT: case object Int extends Sort
type IntT struct{ sortBase }

var Int = &IntT{sortBase{id:IdentifierObj.Apply("Int")}}

func (*IntT) ProductPrefix() string  { return "Int" }
func (x *IntT) ProductElements() []any { if x.sourceAtomic!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source atomic Sort native product held"})};return nil }

// BoolT: case object Bool extends Sort
type BoolT struct{ sortBase }

var Bool = &BoolT{sortBase{id:IdentifierObj.Apply("Bool")}}

func (*BoolT) ProductPrefix() string  { return "Bool" }
func (x *BoolT) ProductElements() []any { if x.sourceAtomic!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source atomic Sort native product held"})};return nil }

// RefT: case object Ref extends Sort
type RefT struct{ sortBase }

var Ref = &RefT{sortBase{id:IdentifierObj.Apply("Ref")}}

func (*RefT) ProductPrefix() string  { return "Ref" }
func (x *RefT) ProductElements() []any { if x.sourceAtomic!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source atomic Sort native product held"})};return nil }

// PermT: case object Perm extends Sort
type PermT struct{ sortBase }

var Perm = &PermT{sortBase{id:IdentifierObj.Apply("Perm")}}

func (*PermT) ProductPrefix() string  { return "Perm" }
func (x *PermT) ProductElements() []any { if x.sourceAtomic!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source atomic Sort native product held"})};return nil }

// UnitT: case object Unit extends Sort
type UnitT struct{ sortBase }

var Unit = &UnitT{sortBase{id:IdentifierObj.Apply("()")}}

func (*UnitT) ProductPrefix() string  { return "Unit" }
func (x *UnitT) ProductElements() []any { if x.sourceAtomic!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source atomic Sort native product held"})};return nil }

// UnitObjT: case object Unit extends SnapshotTerm with Literal (terms.Unit; sorts.Unit is the sort above)
type UnitObjT struct {
	TermBase
 sourceUnit *sourceSnapshotUnitOwner
 sourceNativeUnit bool
	_ byte
}

var UnitObj = newUnitObj()

func newUnitObj() *UnitObjT {
	x := &UnitObjT{}
	x.InitSelf(x)
	return x
}

func (*UnitObjT) Is_Node()               {}
func (*UnitObjT) Is_Term()               {}
func (*UnitObjT) Is_SnapshotTerm()       {}
func (*UnitObjT) Is_Literal()            {}
func (x *UnitObjT) Sort() Sort {if x.sourceUnit!=nil{if !sourceSnapshotUnitKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source snapshot Unit owner held"})};return x.sourceUnit.sort};x.sourceNativeUnit=true;return Snap}
func (x *UnitObjT) String() string {if x.sourceUnit!=nil{s,k:=sourceSnapshotUnitString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source snapshot Unit String held"})};return s};x.sourceNativeUnit=true;return "_"}
func (x *UnitObjT) ProductPrefix() string {if x.sourceUnit==nil{x.sourceNativeUnit=true}else if !sourceSnapshotUnitKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source snapshot Unit product owner held"})};return "Unit"}
func (x *UnitObjT) ProductElements() []any {x.requireOrdinarySourceUnit();return nil}

// HeapSort: case class HeapSort(valueSort: Sort) extends Sort
// (extended-class form: HeapSort interface, HeapSortBase state, HeapSortImpl embeds HeapSortBase.)
type HeapSort interface {
	Sort
	Is_HeapSort()
	ValueSort() Sort
}

type HeapSortBase struct {
	sortBase
	valueSort Sort
}

func (*HeapSortBase) Is_HeapSort() {}

func (*HeapSortBase) ProductPrefix() string    { return "HeapSort" }
func (b *HeapSortBase) ProductElements() []any { b.requireOrdinaryHeapSort();return []any{b.valueSort} }

// Equals: the case-class equality, which object MaskSort inherits (MaskSort == HeapSort(Perm)).
func (b *HeapSortBase) Equals(other any) bool {
 if b.sourceComposite!=nil{v,k:=sourceHeapSortBaseEqual(b,other);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source HeapSort equality"})};return v};if x,k:=other.(Sort);k&&sourceSortMarked(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source HeapSort mixed equality held"})}
	that, ok := other.(HeapSort)
	return ok && rt.Equal(b.valueSort, that.ValueSort())
}

// HashCode: the case-class hash, which object MaskSort inherits.
func (b *HeapSortBase) HashCode() int32 { if b.sourceComposite!=nil{if !sourceHeapSortBaseKnown(b){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source HeapSort owner"})};h,k:=sourceSortHash(b.sourceComposite.self);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source HeapSort hash"})};return int32(h)};return rt.ProductHash(b) }

// ValueSort: case class accessor.
func (b *HeapSortBase) ValueSort() Sort { if b.sourceComposite!=nil&&!sourceHeapSortBaseKnown(b){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source HeapSort owner"})};return b.valueSort }

type HeapSortImpl struct {
	HeapSortBase
}

func NewHeapSort(valueSort Sort) HeapSort {
 if sourceSortMarked(valueSort){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source HeapSort native constructor held"})}
	x := &HeapSortImpl{}
	x.valueSort = valueSort
	x.id = IdentifierObj.Apply(fmt.Sprintf("Hp[%s]", rt.Str(valueSort)))
	return x
}

// MaskSortT: object MaskSort extends HeapSort(Perm)
type MaskSortT struct {
 sourceMaskWitness *sourceHeapSortEffects
	HeapSortBase
}

var MaskSort = newMaskSortT()

func newMaskSortT() *MaskSortT {
	x := &MaskSortT{}
	x.valueSort = Perm
	x.id = IdentifierObj.Apply(fmt.Sprintf("Hp[%s]", rt.Str(Perm)))
	return x
}

// SeqSort: case class Seq(elementsSort: Sort) extends Sort
type Seq struct {
	sortBase
	elementsSort Sort
}

func NewSeq(elementsSort Sort) *Seq {
 if sourceSortMarked(elementsSort){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Sort native constructor held"})}
	x := &Seq{elementsSort: elementsSort}
	x.id = IdentifierObj.Apply(fmt.Sprintf("Seq[%s]", rt.Str(elementsSort)))
	return x
}

// ElementsSort: case class accessor.
func (x *Seq) ElementsSort() Sort     { if x.sourceComposite!=nil&&!sourceCompositeSortKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source composite Sort primary getter"})}; return x.elementsSort }
func (*Seq) ProductPrefix() string    { return "Seq" }
func (x *Seq) ProductElements() []any { if x.sourceComposite!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source composite Sort native product held"})}; return []any{x.elementsSort} }

// Set: case class Set(elementsSort: Sort) extends Sort
type Set struct {
	sortBase
	elementsSort Sort
}

func NewSet(elementsSort Sort) *Set {
 if sourceSortMarked(elementsSort){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Sort native constructor held"})}
	x := &Set{elementsSort: elementsSort}
	x.id = IdentifierObj.Apply(fmt.Sprintf("Set[%s]", rt.Str(elementsSort)))
	return x
}

// ElementsSort: case class accessor.
func (x *Set) ElementsSort() Sort     { if x.sourceComposite!=nil&&!sourceCompositeSortKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source composite Sort primary getter"})}; return x.elementsSort }
func (*Set) ProductPrefix() string    { return "Set" }
func (x *Set) ProductElements() []any { if x.sourceComposite!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source composite Sort native product held"})}; return []any{x.elementsSort} }

// Multiset: case class Multiset(elementsSort: Sort) extends Sort
type Multiset struct {
	sortBase
	elementsSort Sort
}

func NewMultiset(elementsSort Sort) *Multiset {
 if sourceSortMarked(elementsSort){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Sort native constructor held"})}
	x := &Multiset{elementsSort: elementsSort}
	x.id = IdentifierObj.Apply(fmt.Sprintf("Multiset[%s]", rt.Str(elementsSort)))
	return x
}

// ElementsSort: case class accessor.
func (x *Multiset) ElementsSort() Sort     { if x.sourceComposite!=nil&&!sourceCompositeSortKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source composite Sort primary getter"})}; return x.elementsSort }
func (*Multiset) ProductPrefix() string    { return "Multiset" }
func (x *Multiset) ProductElements() []any { if x.sourceComposite!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source composite Sort native product held"})}; return []any{x.elementsSort} }

// Map: case class Map(keySort: Sort, valueSort: Sort) extends Sort
type Map struct {
	sortBase
	keySort   Sort
	valueSort Sort
}

func NewMap(keySort Sort, valueSort Sort) *Map {
 if sourceSortMarked(keySort)||sourceSortMarked(valueSort){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Sort native constructor held"})}
	x := &Map{keySort: keySort, valueSort: valueSort}
	x.id = IdentifierObj.Apply(fmt.Sprintf("Map[%s,%s]", rt.Str(keySort), rt.Str(valueSort)))
	return x
}

// KeySort: case class accessor.
func (x *Map) KeySort() Sort { if x.sourceComposite!=nil&&!sourceCompositeSortKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source composite Sort primary getter"})}; return x.keySort }

// ValueSort: case class accessor.
func (x *Map) ValueSort() Sort        { if x.sourceComposite!=nil&&!sourceCompositeSortKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source composite Sort primary getter"})}; return x.valueSort }
func (*Map) ProductPrefix() string    { return "Map" }
func (x *Map) ProductElements() []any { if x.sourceComposite!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source composite Sort native product held"})}; return []any{x.keySort, x.valueSort} }

// UserSort: case class UserSort(id: Identifier) extends Sort
type UserSort struct {
	sortBase
}

func NewUserSort(id Identifier) *UserSort {
 if sourceIdentifierMarked(id){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Sort native constructor held"})}
	x := &UserSort{}
	x.id = id
	return x
}

// SMTSort: case class SMTSort(id: Identifier) extends Sort
type SMTSort struct {
	sortBase
}

func NewSMTSort(id Identifier) *SMTSort {
 if sourceIdentifierMarked(id){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Sort native constructor held"})}
	x := &SMTSort{}
	x.id = id
	return x
}

// FieldValueFunction: case class FieldValueFunction(codomainSort: Sort, fieldName: String) extends Sort
type FieldValueFunction struct {
	sortBase
	codomainSort Sort
	fieldName    string
}

func NewFieldValueFunction(codomainSort Sort, fieldName string) *FieldValueFunction {
 if sourceSortMarked(codomainSort){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Sort native constructor held"})}
	x := &FieldValueFunction{codomainSort: codomainSort, fieldName: fieldName}
	x.id = IdentifierObj.Apply(fmt.Sprintf("FVF[%s]", fieldName))
	return x
}

// CodomainSort: case class accessor.
func (x *FieldValueFunction) CodomainSort() Sort { if x.sourceComposite!=nil&&!sourceCompositeSortKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source composite Sort primary getter"})}; return x.codomainSort }

// FieldName: case class accessor.
func (x *FieldValueFunction) FieldName() string      { if x.sourceComposite!=nil&&!sourceCompositeSortKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source composite Sort primary getter"})}; return x.fieldName }
func (*FieldValueFunction) ProductPrefix() string    { return "FieldValueFunction" }
func (x *FieldValueFunction) ProductElements() []any { if x.sourceComposite!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source composite Sort native product held"})}; return []any{x.codomainSort, x.fieldName} }

// PredicateSnapFunction: case class PredicateSnapFunction(codomainSort: Sort, predName: String) extends Sort
type PredicateSnapFunction struct {
	sortBase
	codomainSort Sort
	predName     string
}

func NewPredicateSnapFunction(codomainSort Sort, predName string) *PredicateSnapFunction {
 if sourceSortMarked(codomainSort){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source PSF native constructor held"})}
	x := &PredicateSnapFunction{codomainSort: codomainSort, predName: predName}
	x.id = IdentifierObj.Apply(fmt.Sprintf("PSF[%s]", predName))
	return x
}

// CodomainSort: case class accessor.
func (x *PredicateSnapFunction) CodomainSort() Sort { if x.sourceComposite!=nil&&!sourceCompositeSortKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source PSF owner"})};return x.codomainSort }

// PredName: case class accessor.
func (x *PredicateSnapFunction) PredName() string       { if x.sourceComposite!=nil&&!sourceCompositeSortKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source PSF owner"})};return x.predName }
func (*PredicateSnapFunction) ProductPrefix() string    { return "PredicateSnapFunction" }
func (x *PredicateSnapFunction) ProductElements() []any { if x.sourceComposite!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source PSF native product held"})};return []any{x.codomainSort, x.predName} }

// MagicWandSnapFunctionT: case object MagicWandSnapFunction extends Sort
type MagicWandSnapFunctionT struct{ sortBase }

var MagicWandSnapFunction = &MagicWandSnapFunctionT{sortBase{id:IdentifierObj.Apply("MWSF")}}

func (*MagicWandSnapFunctionT) ProductPrefix() string  { return "MagicWandSnapFunction" }
func(x *MagicWandSnapFunctionT) ProductElements() []any {if x.sourceSpecial!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source special Sort native product held"})};return nil}

// FieldPermFunction: case class FieldPermFunction() extends Sort
type FieldPermFunction struct{ sortBase }

func NewFieldPermFunction() *FieldPermFunction {
	return &FieldPermFunction{sortBase{id:IdentifierObj.Apply("FPM")}}
}

func (*FieldPermFunction) ProductPrefix() string  { return "FieldPermFunction" }
func(x *FieldPermFunction) ProductElements() []any {if x.sourceComposite!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source permission Sort native product held"})};return nil}

// PredicatePermFunction: case class PredicatePermFunction() extends Sort
type PredicatePermFunction struct{ sortBase }

func NewPredicatePermFunction() *PredicatePermFunction {
	return &PredicatePermFunction{sortBase{id:IdentifierObj.Apply("PPM")}}
}

func (*PredicatePermFunction) ProductPrefix() string  { return "PredicatePermFunction" }
func(x *PredicatePermFunction) ProductElements() []any {if x.sourceComposite!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source permission Sort native product held"})};return nil}

// WandHeapSortT: case object WandHeapSort extends Sort
type WandHeapSortT struct{ sortBase }

var WandHeapSort = &WandHeapSortT{sortBase{id:IdentifierObj.Apply("Hp[MWSF]")}}

func (*WandHeapSortT) ProductPrefix() string  { return "WandHeapSort" }
func(x *WandHeapSortT) ProductElements() []any {if x.sourceSpecial!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source special Sort native product held"})};return nil}

// PredHeapSortT: case object PredHeapSort extends Sort
type PredHeapSortT struct{ sortBase }

var PredHeapSort = &PredHeapSortT{sortBase{id:IdentifierObj.Apply("Hp[Pred]")}}

func (*PredHeapSortT) ProductPrefix() string  { return "PredHeapSort" }
func(x *PredHeapSortT) ProductElements() []any {if x.sourceSpecial!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source special Sort native product held"})};return nil}

// PredMaskSortT: case object PredMaskSort extends Sort
type PredMaskSortT struct{ sortBase }

var PredMaskSort = &PredMaskSortT{sortBase{id:IdentifierObj.Apply("Hp[PredMask]")}}

func (*PredMaskSortT) ProductPrefix() string  { return "PredMaskSort" }
func(x *PredMaskSortT) ProductElements() []any {if x.sourceSpecial!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source special Sort native product held"})};return nil}

func (*UserSort) ProductPrefix() string    { return "UserSort" }
func (x *UserSort) ProductElements() []any { if x.sourceComposite!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source composite Sort native product held"})}; return []any{x.id} }

func (*SMTSort) ProductPrefix() string    { return "SMTSort" }
func (x *SMTSort) ProductElements() []any { if x.sourceComposite!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source composite Sort native product held"})}; return []any{x.id} }

/*
 * Declarations
 */

// Decl: sealed trait Decl extends Node { def id: Identifier }
type Decl interface {
	Node
	Is_Decl()
	Id() Identifier
}

// ConditionalFlyweight: trait ConditionalFlyweight[T, V]
//
// A trait that defines equality and hashcode in such a way that:
// 1. if Verifier.config.useFlyweight is set, then both are computed using references
// 2. otherwise, both are computed based on equality of the equalityDefiningMembers value.
// See also trait StructuralEquality above.
// The motivation for this is to use the flyweight pattern when Z3 is used via its API, in which case it is
// advantageous to have only a single version of each Silicon term (since this enables check caching of their
// Z3 translations, and repeatedly translating the same Silicon term to a Z3 expression massively reduces performance
// for large files), but to avoid the overhead of the flyweight pattern otherwise (since it costs time to check
// for existing copies of a term, and there is no benefit to this when Z3 or some other SMT solver is used via
// StdIO.
//
// @tparam T the type of the constructor parameters of the class (i.e., a tuple or a single parameter type)
// @tparam V the type of the class implementing the trait
//
// Go form: the marker interface plus the equality members.
type ConditionalFlyweight interface {
	Is_ConditionalFlyweight()
	EqualityDefiningMembers() any
	Equals(other any) bool
	HashCode() int32
	String() string
}

// CondFlyweight holds the state of a ConditionalFlyweight[T, V] implementation.
// self is the concrete object (set by initCF); equalityDefiningMembers is the Scala val of the same name.
type CondFlyweight struct {
    sourceTermHashAuthority *sourceTermKeyEffects
	self                    any
	equalityDefiningMembers any
	hashCode                rt.Lazy[int32]
	toString                rt.Lazy[string]
}

// initCF: the constructor part of a ConditionalFlyweight class.
func (c *CondFlyweight) initCF(self any, equalityDefiningMembers any) {
	c.self = self
	c.equalityDefiningMembers = equalityDefiningMembers
}

func (*CondFlyweight) Is_Node()                       {}
func (*CondFlyweight) Is_ConditionalFlyweight()       {}
func (c *CondFlyweight) EqualityDefiningMembers() any { sourceTermNativeGuard(c.self); return c.equalityDefiningMembers }

// Equals: override def equals(other: Any): Boolean
func (c *CondFlyweight) Equals(other any) bool { sourceTermNativeGuard(c.self);sourceTermNativeGuard(other);
	if VerifierObj.Config().UseFlyweight() {
		return rt.Same(c.self, other)
	}
	if rt.Same(c.self, other) {
		return true
	}
	o, ok := other.(ConditionalFlyweight)
	if !ok || reflect.TypeOf(o) != reflect.TypeOf(c.self) {
		return false
	}
	return rt.Equal(c.equalityDefiningMembers, o.EqualityDefiningMembers())
}

// HashCode: override lazy val hashCode
//
// Hash the values as a tuple: separate arguments combine their hashes linearly,
// causing different orders of snapshot projections to collide.
func (c *CondFlyweight) HashCode() int32 { sourceTermNativeGuard(c.self);
	return c.hashCode.Get(func() int32 {
		if VerifierObj.Config().UseFlyweight() {
			return int32(reflect.ValueOf(c.self).Pointer())
		}
		return rt.Hash(rt.Tuple2[string, any]{F1: reflect.TypeOf(c.self).String(), F2: c.equalityDefiningMembers})
	})
}

// String: override lazy val toString
func (c *CondFlyweight) String() string { sourceTermNativeGuard(c.self);
	return c.toString.Get(func() string {
		argString := ""
		if p, ok := c.equalityDefiningMembers.(rt.Product); ok {
			argString = rt.MkString(p.ProductElements(), "", ", ", "")
		} else {
			argString = rt.Str(c.equalityDefiningMembers)
		}
		return reflect.TypeOf(c.self).Elem().Name() + "(" + argString + ")"
	})
}

// trieMap: scala.collection.concurrent.TrieMap, as far as the pools use it.
type trieMap[K, V any] struct {
	mu sync.Mutex
	m  *rt.MutMap[K, V]
}

func newTrieMap[K, V any]() *trieMap[K, V] { return &trieMap[K, V]{m: rt.NewMutMap[K, V]()} }

func (m *trieMap[K, V]) lookup(k K) (V, bool) {
	m.mu.Lock()
	defer m.mu.Unlock()
	return m.m.Lookup(k)
}

// getOrElseUpdate: TrieMap.getOrElseUpdate evaluates op outside of the map operation and then does putIfAbsent.
func (m *trieMap[K, V]) getOrElseUpdate(k K, op func() V) V {
	if v, ok := m.lookup(k); ok {
		return v
	}
	v := op()
	m.mu.Lock()
	defer m.mu.Unlock()
	return m.m.GetOrElseUpdate(k, func() V { return v })
}

// condFlyweightFactoryBase holds the state and the non-overridable members of trait GeneralCondFlyweightFactory.
type condFlyweightFactoryBase[T any, V interface{ EqualityDefiningMembers() any }] struct {
	pool *trieMap[T, V] // var pool = new TrieMap[T, V]()
}

func newCondFlyweightFactoryBase[T any, V interface{ EqualityDefiningMembers() any }]() condFlyweightFactoryBase[T, V] {
	return condFlyweightFactoryBase[T, V]{pool: newTrieMap[T, V]()}
}

// Unapply: def unapply(v: V): Option[T] = Some(v.equalityDefiningMembers)
func (*condFlyweightFactoryBase[T, V]) Unapply(v V) rt.Option[T] {
	return rt.Some(v.EqualityDefiningMembers().(T))
}

// cfCreate: GeneralCondFlyweightFactory.createIfNonExistent.
func cfCreate[T any, V any](pool *trieMap[T, V], args T, actualCreate func(T) V) V {
	if VerifierObj.Config().UseFlyweight() {
		return pool.getOrElseUpdate(args, func() V { return actualCreate(args) })
	}
	return actualCreate(args)
}

// simpleName: getClass.getSimpleName.stripSuffix("$") of a term class.
func simpleName(self any) string { return reflect.TypeOf(self).Elem().Name() }

// UnaryOp: trait UnaryOp[E]
type UnaryOp[E any] interface {
	Is_UnaryOp()
	Op() string
	P() E
	String() string
}

// UnaryOp_Op: def op: String = getClass.getSimpleName.stripSuffix("$") + ":"
// If UnaryOp is extended by a case-class then getSimpleName returns
// the class name suffixed with a dollar sign.
func UnaryOp_Op(self any) string { return simpleName(self) + ":" }

// UnaryOp_String: override lazy val toString = s"$op($p)"
func UnaryOp_String[E any](self UnaryOp[E]) string {
	return fmt.Sprintf("%s(%s)", self.Op(), rt.Str(self.P()))
}

// BinaryOp: trait BinaryOp[E]
type BinaryOp[E any] interface {
	Is_BinaryOp()
	Op() string
	P0() E
	P1() E
	String() string
}

// BinaryOp_Op: def op: String = getClass.getSimpleName.stripSuffix("$")
func BinaryOp_Op(self any) string { return simpleName(self) }

// BinaryOp_String: override lazy val toString = s"$p0 $op $p1"
func BinaryOp_String[E any](self BinaryOp[E]) string {
	return fmt.Sprintf("%s %s %s", rt.Str(self.P0()), self.Op(), rt.Str(self.P1()))
}

// StructuralEquality: trait StructuralEquality { self: AnyRef => val equalityDefiningMembers: Seq[Any] }
//
// Trait that implements equality and hashCode based on the equality of the equalityDefiningMembers value.
// Used to implement case class like behavior for ordinary classes.
// No longer used and superseded by the ConditionalFlyweight trait, but kept here for documentation purposes.
type StructuralEquality interface {
	Is_StructuralEquality()
	EqualityDefiningMembers() []any
	Equals(other any) bool
	HashCode() int32
}

// StructuralEquality_HashCode: override val hashCode = generateHashCode(equalityDefiningMembers)
func StructuralEquality_HashCode(self StructuralEquality) int32 {
	return silver.Common.GenerateHashCode(self.EqualityDefiningMembers())
}

// StructuralEquality_Equals: override def equals(other: Any)
func StructuralEquality_Equals(self StructuralEquality, other any) bool {
	if rt.Same(self, other) {
		return true
	}
	if se, ok := other.(StructuralEquality); ok && reflect.TypeOf(self) == reflect.TypeOf(se) {
		return rt.Equal(self.EqualityDefiningMembers(), se.EqualityDefiningMembers())
	}
	return false
}

// StructuralEqualityUnaryOp: trait StructuralEqualityUnaryOp[E] extends UnaryOp[E]
type StructuralEqualityUnaryOp[E any] interface {
	UnaryOp[E]
	Equals(other any) bool
	HashCode() int32
}

// StructuralEqualityUnaryOp_Equals: override def equals(other: Any)
func StructuralEqualityUnaryOp_Equals[E any](self StructuralEqualityUnaryOp[E], other any) bool {
	if rt.Same(self, other) {
		return true
	}
	if uop, ok := other.(UnaryOp[E]); ok && reflect.TypeOf(uop) == reflect.TypeOf(self) {
		return rt.Equal(self.P(), uop.P())
	}
	return false
}

// StructuralEqualityUnaryOp_HashCode: override def hashCode(): Int = p.hashCode
func StructuralEqualityUnaryOp_HashCode[E any](self StructuralEqualityUnaryOp[E]) int32 {
	return rt.Hash(self.P())
}

// StructuralEqualityBinaryOp: trait StructuralEqualityBinaryOp[E] extends BinaryOp[E]
type StructuralEqualityBinaryOp[E any] interface {
	BinaryOp[E]
	Equals(other any) bool
	HashCode() int32
}

// StructuralEqualityBinaryOp_Equals: override def equals(other: Any)
func StructuralEqualityBinaryOp_Equals[E any](self StructuralEqualityBinaryOp[E], other any) bool {
	if rt.Same(self, other) {
		return true
	}
	if bop, ok := other.(BinaryOp[E]); ok && reflect.TypeOf(bop) == reflect.TypeOf(self) {
		// getClass identity is checked in order to prohibit that different
		// subtypes of BinaryOp are considered equal.
		return rt.Equal(self.P0(), bop.P0()) && rt.Equal(self.P1(), bop.P1())
	}
	return false
}

// StructuralEqualityBinaryOp_HashCode: override def hashCode(): Int = p0.hashCode() * p1.hashCode()
func StructuralEqualityBinaryOp_HashCode[E any](self StructuralEqualityBinaryOp[E]) int32 {
	return rt.Hash(self.P0()) * rt.Hash(self.P1())
}

// ConditionalFlyweightBinaryOp: trait ConditionalFlyweightBinaryOp[T] extends ConditionalFlyweight[(Term, Term), T] with BinaryOp[Term] with Term
type ConditionalFlyweightBinaryOp interface {
	ConditionalFlyweight
	BinaryOp[Term]
	Term
}

// ConditionalFlyweightUnaryOp: trait ConditionalFlyweightUnaryOp[T] extends ConditionalFlyweight[Term, T] with UnaryOp[Term] with Term
type ConditionalFlyweightUnaryOp interface {
	ConditionalFlyweight
	UnaryOp[Term]
	Term
}

// CondFlyweightTermFactory: trait CondFlyweightTermFactory[T, V <: ConditionalFlyweight[T, V] with Term] extends CondFlyweightFactory[T, Term, V]
//
// Version of CondFlyweightFactory where the return type of apply is Term, i.e., the apply method may return
// arbitrary terms due to simplification.
// @tparam T constructor argument type of the class V (i.e., a tuple or the type of the only argument)
// @tparam V class we are creating instances of
type CondFlyweightTermFactory[T, V any] interface {
	CondFlyweightFactory[T, Term, V]
}

// PreciseCondFlyweightFactory: trait PreciseCondFlyweightFactory[T, V <: ConditionalFlyweight[T, V] with Term] extends CondFlyweightFactory[T, V, V]
//
// Version of CondFlyweightFactory where the return type of apply is V, i.e., the apply method always returns an
// instance of the class whose apply method is called.
// @tparam T constructor argument type of the class V (i.e., a tuple or the type of the only argument)
// @tparam V class we are creating instances of
type PreciseCondFlyweightFactory[T, V any] interface {
	CondFlyweightFactory[T, V, V]
}

// CondFlyweightFactory: trait CondFlyweightFactory[T, U, V <: U with ConditionalFlyweight[T, V]] extends GeneralCondFlyweightFactory[T, T, U, V]
//
// Default version of GeneralCondFlyweightFactory where the arguments of the apply method is the same as the
// constructor arguments of class V.
// @tparam T constructor argument type of the class V (i.e., a tuple or the type of the only argument)
// @tparam U return type of the apply method (i.e., either the class itself or something more general for simplifying
//
//	apply methods)
//
// @tparam V class we are creating instances of
type CondFlyweightFactory[T, U, V any] interface {
	GeneralCondFlyweightFactory[T, T, U, V]
}

// GeneralCondFlyweightFactory: trait GeneralCondFlyweightFactory[IF, T <: IF, U, V <: U with ConditionalFlyweight[T, V]] extends (IF => U)
//
// Most general trait to be implemented by companion objects to create instances of ConditionalFlyweight[T, V].
// @tparam IF parameter type of the apply method (can be different from the constructor args of the class)
// @tparam T constructor argument type of the class V (i.e., a tuple or the type of the only argument)
// @tparam U return type of the apply method (i.e., either the class itself or something more general for simplifying
//
//	apply methods)
//
// @tparam V class we are creating instances of
type GeneralCondFlyweightFactory[IF, T, U, V any] interface {
	Apply(v1 IF) U
	CreateIfNonExistent(args T) V
	Unapply(v V) rt.Option[T]
	ActualCreate(args T) V
}

// SortDecl: class SortDecl private[terms] (val sort: Sort) extends Decl with ConditionalFlyweight[Sort, SortDecl]
type SortDecl struct {
 sourceSortDecl *sourceSortDeclOwner
	CondFlyweight
	sort Sort
}

func NewSortDecl(sort Sort) *SortDecl {
 if sourceSortMarked(sort){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SortDecl native constructor held"})}
	x := &SortDecl{sort: sort}
	x.initCF(x, sort)
	return x
}

func (*SortDecl) Is_Decl()         {}
func (x *SortDecl) Id() Identifier { if x.sourceSortDecl!=nil{x.requireSourceSortDecl();return x.sourceSortDecl.id};return x.sort.Id() }
func (x *SortDecl) Sort() Sort     { if x.sourceSortDecl!=nil{x.requireSourceSortDecl()}; return x.sort }

// SortDeclObjT: object SortDecl extends CondFlyweightFactory[Sort, SortDecl, SortDecl]
type SortDeclObjT struct {
 sourceModule *sourceSelectedFactoryOwner
	condFlyweightFactoryBase[Sort, *SortDecl]
}

var SortDeclObj = &SortDeclObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[Sort, *SortDecl]()} 

func (o *SortDeclObjT) Apply(v1 Sort) *SortDecl {
 sourceSelectedFactoryNativeGuard(o.sourceModule);if sourceSortMarked(v1){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SortDecl native factory held"})};
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Sort): SortDecl
func (o *SortDeclObjT) ActualCreate(args Sort) *SortDecl { sourceSelectedFactoryNativeGuard(o.sourceModule); return NewSortDecl(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SortDeclObjT) CreateIfNonExistent(args Sort) *SortDecl {
 sourceSelectedFactoryNativeGuard(o.sourceModule);if sourceSortMarked(args){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SortDecl native factory held"})};
	return cfCreate(o.pool, args, o.ActualCreate)
}

func(o *SortDeclObjT) Unapply(v *SortDecl) rt.Option[Sort]{sourceSelectedFactoryNativeGuard(o.sourceModule);return o.condFlyweightFactoryBase.Unapply(v)}

// FunctionDecl: class FunctionDecl private[terms] (val func: Function) extends Decl with ConditionalFlyweight[Function, FunctionDecl]
type FunctionDecl struct {
 sourceFunctionDecl *sourceFunctionDeclOwner
	CondFlyweight
	func_ Function
}

func NewFunctionDecl(func_ Function) *FunctionDecl {
 if sourceFunInputMarked(func_){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source FunctionDecl native constructor held"})}
	x := &FunctionDecl{func_: func_}
	x.initCF(x, func_)
	return x
}

func (*FunctionDecl) Is_Decl()         {}
func (x *FunctionDecl) Id() Identifier { if x.sourceFunctionDecl!=nil{x.requireSourceFunctionDecl();return x.sourceFunctionDecl.id};return x.func_.Id() }
func (x *FunctionDecl) Func() Function { if x.sourceFunctionDecl!=nil{x.requireSourceFunctionDecl()}; return x.func_ }

// FunctionDeclObjT: object FunctionDecl extends CondFlyweightFactory[Function, FunctionDecl, FunctionDecl]
type FunctionDeclObjT struct {
 sourceModule *sourceSelectedFactoryOwner
	condFlyweightFactoryBase[Function, *FunctionDecl]
}

var FunctionDeclObj = &FunctionDeclObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[Function, *FunctionDecl]()} 

func (o *FunctionDeclObjT) Apply(v1 Function) *FunctionDecl {
 sourceSelectedFactoryNativeGuard(o.sourceModule);if sourceFunInputMarked(v1){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source FunctionDecl native factory held"})};
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Function): FunctionDecl
func (o *FunctionDeclObjT) ActualCreate(args Function) *FunctionDecl { sourceSelectedFactoryNativeGuard(o.sourceModule); return NewFunctionDecl(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *FunctionDeclObjT) CreateIfNonExistent(args Function) *FunctionDecl {
 sourceSelectedFactoryNativeGuard(o.sourceModule);if sourceFunInputMarked(args){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source FunctionDecl native factory held"})};
	return cfCreate(o.pool, args, o.ActualCreate)
}

func(o *FunctionDeclObjT) Unapply(v *FunctionDecl) rt.Option[Function]{sourceSelectedFactoryNativeGuard(o.sourceModule);return o.condFlyweightFactoryBase.Unapply(v)}

// SortWrapperDecl: class SortWrapperDecl private[terms] (val from: Sort, val to: Sort) extends Decl with ConditionalFlyweight[(Sort, Sort), SortWrapperDecl]
type SortWrapperDecl struct {
 sourceWrapper *sourceSortWrapperDeclOwner
	CondFlyweight
	from Sort
	to   Sort
}

func NewSortWrapperDecl(from Sort, to Sort) *SortWrapperDecl {
 sourceNativeWrapperSorts(from,to)
	x := &SortWrapperDecl{from: from, to: to}
	x.initCF(x, rt.Tuple2[Sort, Sort]{F1: from, F2: to})
	return x
}

func (*SortWrapperDecl) Is_Decl()         {}
func (x *SortWrapperDecl) Id() Identifier { if x.sourceWrapper!=nil{x.requireSourceWrapper();return x.sourceWrapper.id};return SortWrapperId.Apply(x.from, x.to) }
func (x *SortWrapperDecl) From() Sort     { if x.sourceWrapper!=nil{x.requireSourceWrapper()};return x.from }
func (x *SortWrapperDecl) To() Sort       { if x.sourceWrapper!=nil{x.requireSourceWrapper()};return x.to }

// SortWrapperDeclObjT: object SortWrapperDecl extends CondFlyweightFactory[(Sort, Sort), SortWrapperDecl, SortWrapperDecl]
type SortWrapperDeclObjT struct {
 sourceModule *sourceSortWrapperModuleOwner
	condFlyweightFactoryBase[rt.Tuple2[Sort, Sort], *SortWrapperDecl]
}

var SortWrapperDeclObj = &SortWrapperDeclObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[rt.Tuple2[Sort, Sort], *SortWrapperDecl]()} 

func (o *SortWrapperDeclObjT) Apply(v1 rt.Tuple2[Sort, Sort]) *SortWrapperDecl {
 o.requireOrdinarySortWrapperModule();sourceNativeWrapperSorts(v1.F1,v1.F2)
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Sort, Sort)): SortWrapperDecl
func (o *SortWrapperDeclObjT) ActualCreate(args rt.Tuple2[Sort, Sort]) *SortWrapperDecl {
 o.requireOrdinarySortWrapperModule()
	return NewSortWrapperDecl(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SortWrapperDeclObjT) CreateIfNonExistent(args rt.Tuple2[Sort, Sort]) *SortWrapperDecl {
 o.requireOrdinarySortWrapperModule();sourceNativeWrapperSorts(args.F1,args.F2)
	return cfCreate(o.pool, args, o.ActualCreate)
}

func(o *SortWrapperDeclObjT) Unapply(v *SortWrapperDecl) rt.Option[rt.Tuple2[Sort,Sort]]{o.requireOrdinarySortWrapperModule();return o.condFlyweightFactoryBase.Unapply(v)}

// MacroDecl: class MacroDecl private[terms] (val id: Identifier, val args: Seq[Var], val body: Term) extends Decl with ConditionalFlyweight[(Identifier, Seq[Var], Term), MacroDecl]
type MacroDecl struct {
	CondFlyweight
	id   Identifier
	args []*Var
	body Term
}

func NewMacroDecl(id Identifier, args []*Var, body Term) *MacroDecl {
	x := &MacroDecl{id: id, args: args, body: body}
	x.initCF(x, rt.Tuple3[Identifier, []*Var, Term]{F1: id, F2: args, F3: body})
	return x
}

func (*MacroDecl) Is_Decl()         {}
func (x *MacroDecl) Id() Identifier { return x.id }
func (x *MacroDecl) Args() []*Var   { return x.args }
func (x *MacroDecl) Body() Term     { return x.body }

// MacroDeclObjT: object MacroDecl extends CondFlyweightFactory[(Identifier, Seq[Var], Term), MacroDecl, MacroDecl]
type MacroDeclObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[Identifier, []*Var, Term], *MacroDecl]
}

var MacroDeclObj = &MacroDeclObjT{newCondFlyweightFactoryBase[rt.Tuple3[Identifier, []*Var, Term], *MacroDecl]()}

func (o *MacroDeclObjT) Apply(v1 rt.Tuple3[Identifier, []*Var, Term]) *MacroDecl {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Identifier, Seq[Var], Term)): MacroDecl
func (*MacroDeclObjT) ActualCreate(args rt.Tuple3[Identifier, []*Var, Term]) *MacroDecl {
	return NewMacroDecl(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MacroDeclObjT) CreateIfNonExistent(args rt.Tuple3[Identifier, []*Var, Term]) *MacroDecl {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// ConstDeclT: object ConstDecl extends (Var => Decl)
// TODO in the source: Inconsistent naming - Const vs Var
type ConstDeclT struct{ _ byte }

var ConstDecl = &ConstDeclT{}

// Apply: def apply(v: Var) = FunctionDecl(v)
func (*ConstDeclT) Apply(v *Var) Decl { return FunctionDeclObj.Apply(v) }

// SortWrapperIdT: object SortWrapperId extends ((Sort, Sort) => Identifier)
type SortWrapperIdT struct{ _ byte }

var SortWrapperId = &SortWrapperIdT{}

// Apply: def apply(from: Sort, to: Sort): Identifier = SortBasedIdentifier("$SortWrappers.%sTo%s", Seq(from, to))
func (*SortWrapperIdT) Apply(from Sort, to Sort) Identifier {
	return NewSortBasedIdentifier("$SortWrappers.%sTo%s", []Sort{from, to})
}

/*
 * Applicables and Applications
 */

// Applicable: sealed trait Applicable extends Symbol
type Applicable interface {
	Symbol
	Is_Applicable()
	ArgSorts() []Sort
	ResultSort() Sort
}

// Application: sealed trait Application[A <: Applicable] extends Term
type Application[A Applicable] interface {
	Term
	Is_Application()
	Applicable() A
	Args() []Term
}

// Function: sealed trait Function extends Applicable
type Function interface {
	Applicable
	Is_Function()
}

// FunctionObjT: object Function { def unapply(fun: Function): Some[(Identifier, Seq[Sort], Sort)] }
type FunctionObjT struct{ _ byte }

var FunctionObj = &FunctionObjT{}

func (*FunctionObjT) Unapply(fun Function) rt.Option[rt.Tuple3[Identifier, []Sort, Sort]] {
	return rt.Some(rt.Tuple3[Identifier, []Sort, Sort]{F1: fun.Id(), F2: fun.ArgSorts(), F3: fun.ResultSort()})
}

// GenericFunction: trait GenericFunction[F <: Function] extends Function
//
// RFC: [18-12-2015 Malte] An alternative to using different sub-classes of Function (e.g.
//
//	Fun, HeapDepFun, ...) would be to use a single Fun class that as an additional property
//	(i.e. field) that indicates the kind of
//
// Scala copy(...) with default arguments is the explicit Copy below (all args supplied at call sites).
type GenericFunction[F Function] interface {
	Function
	Is_GenericFunction()
	Copy(id Identifier, argSorts []Sort, resultSort Sort) F
}

// GenericFunctionCompanion: trait GenericFunctionCompanion[F <: Function]
// (numbered as in the companions, where Apply is CondFlyweightFactory.apply(v1: T).)
type GenericFunctionCompanion[F Function] interface {
	Apply2(id Identifier, argSorts []Sort, resultSort Sort) F
	Apply3(id Identifier, argSort Sort, resultSort Sort) F
}

// genericFunctionString: override lazy val toString of trait GenericFunction.
func genericFunctionString(id Identifier, argSorts []Sort, resultSort Sort) string {
	if len(argSorts) == 0 {
		return fmt.Sprintf("%s: %s", rt.Str(id), rt.Str(resultSort))
	}
	parts := []string{}
	for _, s := range argSorts {
		parts = append(parts, rt.Str(s))
	}
	return fmt.Sprintf("%s: %s -> %s", rt.Str(id), strings.Join(parts, " x "), rt.Str(resultSort))
}

// Fun: class Fun private[terms] (val id, val argSorts, val resultSort) extends ConditionalFlyweight[...] with GenericFunction[Fun]
type Fun struct {
 sourceFun *sourceFunOwner
	CondFlyweight
	id         Identifier
	argSorts   []Sort
	resultSort Sort
}

func NewFun(id Identifier, argSorts []Sort, resultSort Sort) *Fun {
 sourceFunNativeInputs(id,argSorts,resultSort)
	x := &Fun{id: id, argSorts: argSorts, resultSort: resultSort}
	x.initCF(x, rt.Tuple3[Identifier, []Sort, Sort]{F1: id, F2: argSorts, F3: resultSort})
	return x
}

func (*Fun) Is_Symbol()          {}
func (*Fun) Is_Applicable()      {}
func (*Fun) Is_Function()        {}
func (*Fun) Is_GenericFunction() {}
func (x *Fun) Id() Identifier    { if x.sourceFun!=nil{x.requireSourceFun()}; return x.id }
func (x *Fun) ArgSorts() []Sort  { x.requireOrdinaryFun(); return x.argSorts }
func (x *Fun) ResultSort() Sort  { if x.sourceFun!=nil{x.requireSourceFun()}; return x.resultSort }

func (x *Fun) String() string { if x.sourceFun!=nil{v,k:=sourceFunString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Fun String"})};return v};
	return x.toString.Get(func() string {
		return genericFunctionString(x.id, x.argSorts, x.resultSort)
	})
}

// Copy: def copy(id, argSorts, resultSort) = Fun(id, argSorts, resultSort)
func (x *Fun) Copy(id Identifier, argSorts []Sort, resultSort Sort) *Fun { x.requireOrdinaryFun();
	return FunObj.Apply2(id, argSorts, resultSort)
}

// FunObjT: object Fun extends CondFlyweightFactory[(Identifier, Seq[Sort], Sort), Fun, Fun] with GenericFunctionCompanion[Fun]
type FunObjT struct {
 sourceModule *sourceSelectedFactoryOwner
	condFlyweightFactoryBase[rt.Tuple3[Identifier, []Sort, Sort], *Fun]
}

var FunObj = &FunObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[rt.Tuple3[Identifier, []Sort, Sort], *Fun]()} 

func (o *FunObjT) Apply(v1 rt.Tuple3[Identifier, []Sort, Sort]) *Fun {
 sourceSelectedFactoryNativeGuard(o.sourceModule);sourceFunNativeInputs(v1.F1,v1.F2,v1.F3);
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// Apply2: def apply(id: Identifier, argSorts: Seq[Sort], resultSort: Sort) = createIfNonExistent((id, argSorts, resultSort))
func (o *FunObjT) Apply2(id Identifier, argSorts []Sort, resultSort Sort) *Fun {
 sourceSelectedFactoryNativeGuard(o.sourceModule);
	return o.Apply(rt.Tuple3[Identifier, []Sort, Sort]{F1: id, F2: argSorts, F3: resultSort})
}

// Apply3: GenericFunctionCompanion.apply(id, argSort: Sort, resultSort) = apply(id, Seq(argSort), resultSort)
func (o *FunObjT) Apply3(id Identifier, argSort Sort, resultSort Sort) *Fun {
 sourceSelectedFactoryNativeGuard(o.sourceModule);
	return o.Apply2(id, []Sort{argSort}, resultSort)
}

// ActualCreate: override def actualCreate(args: (Identifier, Seq[Sort], Sort)): Fun
func (o *FunObjT) ActualCreate(args rt.Tuple3[Identifier, []Sort, Sort]) *Fun { sourceSelectedFactoryNativeGuard(o.sourceModule);
	return NewFun(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *FunObjT) CreateIfNonExistent(args rt.Tuple3[Identifier, []Sort, Sort]) *Fun {
 sourceSelectedFactoryNativeGuard(o.sourceModule);sourceFunNativeInputs(args.F1,args.F2,args.F3);
	return cfCreate(o.pool, args, o.ActualCreate)
}

func(o *FunObjT) Unapply(v *Fun) rt.Option[rt.Tuple3[Identifier, []Sort, Sort]]{sourceSelectedFactoryNativeGuard(o.sourceModule);return o.condFlyweightFactoryBase.Unapply(v)}

// HeapDepFun: class HeapDepFun private[terms] (val id, val argSorts, val resultSort) extends ConditionalFlyweight[...] with GenericFunction[HeapDepFun]
//
// TODO: [18-12-2015 Malte] Since heap-dependent functions are represented by a separate class,
//
//	it might make sense to add methods isLimited/isStateless and transformers
//	toLimited/toStateless, and to remove the corresponding methods from the FunctionSupporter
//	object.
type HeapDepFun struct {
	CondFlyweight
 sourceOtherFun *sourceOtherFunOwner
	id         Identifier
	argSorts   []Sort
	resultSort Sort
}

func NewHeapDepFun(id Identifier, argSorts []Sort, resultSort Sort) *HeapDepFun {
 sourceFunNativeInputs(id,argSorts,resultSort)
	x := &HeapDepFun{id: id, argSorts: argSorts, resultSort: resultSort}
	x.initCF(x, rt.Tuple3[Identifier, []Sort, Sort]{F1: id, F2: argSorts, F3: resultSort})
	return x
}

func (*HeapDepFun) Is_Symbol()          {}
func (*HeapDepFun) Is_Applicable()      {}
func (*HeapDepFun) Is_Function()        {}
func (*HeapDepFun) Is_GenericFunction() {}
func (x *HeapDepFun) Id() Identifier    { if x.sourceOtherFun!=nil{x.requireSourceOtherFun()}; return x.id }
func (x *HeapDepFun) ArgSorts() []Sort  { x.requireOrdinaryOtherFun();return x.argSorts }
func (x *HeapDepFun) ResultSort() Sort  { if x.sourceOtherFun!=nil{x.requireSourceOtherFun()}; return x.resultSort }

func (x *HeapDepFun) String() string {
 if x.sourceOtherFun!=nil{v,k:=sourceOtherFunString(x,&x.toString,x.sourceOtherFun);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source HeapDepFun string unavailable"})};return v}
	return x.toString.Get(func() string {
		return genericFunctionString(x.id, x.argSorts, x.resultSort)
	})
}

// Copy: def copy(...) = HeapDepFun(id, argSorts, resultSort)
func (x *HeapDepFun) Copy(id Identifier, argSorts []Sort, resultSort Sort) *HeapDepFun {
 x.requireOrdinaryOtherFun()
	return HeapDepFunObj.Apply2(id, argSorts, resultSort)
}

// HeapDepFunObjT: object HeapDepFun extends CondFlyweightFactory[...] with GenericFunctionCompanion[HeapDepFun]
type HeapDepFunObjT struct {
 sourceModule *sourceSelectedFactoryOwner
	condFlyweightFactoryBase[rt.Tuple3[Identifier, []Sort, Sort], *HeapDepFun]
}

var HeapDepFunObj = &HeapDepFunObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[rt.Tuple3[Identifier, []Sort, Sort], *HeapDepFun]()}

func (o *HeapDepFunObjT) Apply(v1 rt.Tuple3[Identifier, []Sort, Sort]) *HeapDepFun {
 sourceSelectedFactoryNativeGuard(o.sourceModule);sourceFunNativeInputs(v1.F1,v1.F2,v1.F3)
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// Apply2: def apply(id, argSorts, resultSort) = createIfNonExistent((id, argSorts, resultSort))
func (o *HeapDepFunObjT) Apply2(id Identifier, argSorts []Sort, resultSort Sort) *HeapDepFun {
 sourceSelectedFactoryNativeGuard(o.sourceModule)
	return o.Apply(rt.Tuple3[Identifier, []Sort, Sort]{F1: id, F2: argSorts, F3: resultSort})
}

// Apply3: GenericFunctionCompanion.apply(id, argSort: Sort, resultSort)
func (o *HeapDepFunObjT) Apply3(id Identifier, argSort Sort, resultSort Sort) *HeapDepFun {
 sourceSelectedFactoryNativeGuard(o.sourceModule)
	return o.Apply2(id, []Sort{argSort}, resultSort)
}

// ActualCreate: override def actualCreate(args: (Identifier, Seq[Sort], Sort)): HeapDepFun
func (o *HeapDepFunObjT) ActualCreate(args rt.Tuple3[Identifier, []Sort, Sort]) *HeapDepFun {
 sourceSelectedFactoryNativeGuard(o.sourceModule)
	return NewHeapDepFun(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *HeapDepFunObjT) CreateIfNonExistent(args rt.Tuple3[Identifier, []Sort, Sort]) *HeapDepFun {
 sourceSelectedFactoryNativeGuard(o.sourceModule);sourceFunNativeInputs(args.F1,args.F2,args.F3)
	return cfCreate(o.pool, args, o.ActualCreate)
}
func(o *HeapDepFunObjT) Unapply(v *HeapDepFun) rt.Option[rt.Tuple3[Identifier, []Sort, Sort]]{sourceSelectedFactoryNativeGuard(o.sourceModule);return o.condFlyweightFactoryBase.Unapply(v)}


// DomainFun: class DomainFun private[terms] (val id, val argSorts, val resultSort) extends ConditionalFlyweight[...] with GenericFunction[DomainFun]
type DomainFun struct {
	CondFlyweight
 sourceOtherFun *sourceOtherFunOwner
	id         Identifier
	argSorts   []Sort
	resultSort Sort
}

func NewDomainFun(id Identifier, argSorts []Sort, resultSort Sort) *DomainFun {
 sourceFunNativeInputs(id,argSorts,resultSort)
	x := &DomainFun{id: id, argSorts: argSorts, resultSort: resultSort}
	x.initCF(x, rt.Tuple3[Identifier, []Sort, Sort]{F1: id, F2: argSorts, F3: resultSort})
	return x
}

func (*DomainFun) Is_Symbol()          {}
func (*DomainFun) Is_Applicable()      {}
func (*DomainFun) Is_Function()        {}
func (*DomainFun) Is_GenericFunction() {}
func (x *DomainFun) Id() Identifier    { if x.sourceOtherFun!=nil{x.requireSourceOtherFun()}; return x.id }
func (x *DomainFun) ArgSorts() []Sort  { x.requireOrdinaryOtherFun();return x.argSorts }
func (x *DomainFun) ResultSort() Sort  { if x.sourceOtherFun!=nil{x.requireSourceOtherFun()}; return x.resultSort }

func (x *DomainFun) String() string {
 if x.sourceOtherFun!=nil{v,k:=sourceOtherFunString(x,&x.toString,x.sourceOtherFun);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source DomainFun string unavailable"})};return v}
	return x.toString.Get(func() string {
		return genericFunctionString(x.id, x.argSorts, x.resultSort)
	})
}

// Copy: def copy(...) = DomainFun(id, argSorts, resultSort)
func (x *DomainFun) Copy(id Identifier, argSorts []Sort, resultSort Sort) *DomainFun {
 x.requireOrdinaryOtherFun()
	return DomainFunObj.Apply2(id, argSorts, resultSort)
}

// DomainFunObjT: object DomainFun extends CondFlyweightFactory[...] with GenericFunctionCompanion[DomainFun]
type DomainFunObjT struct {
 sourceModule *sourceSelectedFactoryOwner
	condFlyweightFactoryBase[rt.Tuple3[Identifier, []Sort, Sort], *DomainFun]
}

var DomainFunObj = &DomainFunObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[rt.Tuple3[Identifier, []Sort, Sort], *DomainFun]()}

func (o *DomainFunObjT) Apply(v1 rt.Tuple3[Identifier, []Sort, Sort]) *DomainFun {
 sourceSelectedFactoryNativeGuard(o.sourceModule);sourceFunNativeInputs(v1.F1,v1.F2,v1.F3)
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// Apply2: def apply(id, argSorts, resultSort) = createIfNonExistent((id, argSorts, resultSort))
func (o *DomainFunObjT) Apply2(id Identifier, argSorts []Sort, resultSort Sort) *DomainFun {
 sourceSelectedFactoryNativeGuard(o.sourceModule)
	return o.Apply(rt.Tuple3[Identifier, []Sort, Sort]{F1: id, F2: argSorts, F3: resultSort})
}

// Apply3: GenericFunctionCompanion.apply(id, argSort: Sort, resultSort)
func (o *DomainFunObjT) Apply3(id Identifier, argSort Sort, resultSort Sort) *DomainFun {
 sourceSelectedFactoryNativeGuard(o.sourceModule)
	return o.Apply2(id, []Sort{argSort}, resultSort)
}

// ActualCreate: override def actualCreate(args: (Identifier, Seq[Sort], Sort)): DomainFun
func (o *DomainFunObjT) ActualCreate(args rt.Tuple3[Identifier, []Sort, Sort]) *DomainFun {
 sourceSelectedFactoryNativeGuard(o.sourceModule)
	return NewDomainFun(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *DomainFunObjT) CreateIfNonExistent(args rt.Tuple3[Identifier, []Sort, Sort]) *DomainFun {
 sourceSelectedFactoryNativeGuard(o.sourceModule);sourceFunNativeInputs(args.F1,args.F2,args.F3)
	return cfCreate(o.pool, args, o.ActualCreate)
}
func(o *DomainFunObjT) Unapply(v *DomainFun) rt.Option[rt.Tuple3[Identifier, []Sort, Sort]]{sourceSelectedFactoryNativeGuard(o.sourceModule);return o.condFlyweightFactoryBase.Unapply(v)}


// SMTFun: class SMTFun private[terms] (val id, val argSorts, val resultSort) extends ConditionalFlyweight[...] with GenericFunction[SMTFun]
type SMTFun struct {
	CondFlyweight
 sourceOtherFun *sourceOtherFunOwner
	id         Identifier
	argSorts   []Sort
	resultSort Sort
}

func NewSMTFun(id Identifier, argSorts []Sort, resultSort Sort) *SMTFun {
 sourceFunNativeInputs(id,argSorts,resultSort)
	x := &SMTFun{id: id, argSorts: argSorts, resultSort: resultSort}
	x.initCF(x, rt.Tuple3[Identifier, []Sort, Sort]{F1: id, F2: argSorts, F3: resultSort})
	return x
}

func (*SMTFun) Is_Symbol()          {}
func (*SMTFun) Is_Applicable()      {}
func (*SMTFun) Is_Function()        {}
func (*SMTFun) Is_GenericFunction() {}
func (x *SMTFun) Id() Identifier    { if x.sourceOtherFun!=nil{x.requireSourceOtherFun()}; return x.id }
func (x *SMTFun) ArgSorts() []Sort  { x.requireOrdinaryOtherFun();return x.argSorts }
func (x *SMTFun) ResultSort() Sort  { if x.sourceOtherFun!=nil{x.requireSourceOtherFun()}; return x.resultSort }

func (x *SMTFun) String() string {
 if x.sourceOtherFun!=nil{v,k:=sourceOtherFunString(x,&x.toString,x.sourceOtherFun);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SMTFun string unavailable"})};return v}
	return x.toString.Get(func() string {
		return genericFunctionString(x.id, x.argSorts, x.resultSort)
	})
}

// Copy: def copy(...) = SMTFun(id, argSorts, resultSort)
func (x *SMTFun) Copy(id Identifier, argSorts []Sort, resultSort Sort) *SMTFun {
 x.requireOrdinaryOtherFun()
	return SMTFunObj.Apply2(id, argSorts, resultSort)
}

// SMTFunObjT: object SMTFun extends CondFlyweightFactory[...] with GenericFunctionCompanion[SMTFun]
type SMTFunObjT struct {
 sourceModule *sourceSelectedFactoryOwner
	condFlyweightFactoryBase[rt.Tuple3[Identifier, []Sort, Sort], *SMTFun]
}

var SMTFunObj = &SMTFunObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[rt.Tuple3[Identifier, []Sort, Sort], *SMTFun]()}

func (o *SMTFunObjT) Apply(v1 rt.Tuple3[Identifier, []Sort, Sort]) *SMTFun {
 sourceSelectedFactoryNativeGuard(o.sourceModule);sourceFunNativeInputs(v1.F1,v1.F2,v1.F3)
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// Apply2: def apply(id, argSorts, resultSort) = createIfNonExistent((id, argSorts, resultSort))
func (o *SMTFunObjT) Apply2(id Identifier, argSorts []Sort, resultSort Sort) *SMTFun {
 sourceSelectedFactoryNativeGuard(o.sourceModule)
	return o.Apply(rt.Tuple3[Identifier, []Sort, Sort]{F1: id, F2: argSorts, F3: resultSort})
}

// Apply3: GenericFunctionCompanion.apply(id, argSort: Sort, resultSort)
func (o *SMTFunObjT) Apply3(id Identifier, argSort Sort, resultSort Sort) *SMTFun {
 sourceSelectedFactoryNativeGuard(o.sourceModule)
	return o.Apply2(id, []Sort{argSort}, resultSort)
}

// ActualCreate: override def actualCreate(args: (Identifier, Seq[Sort], Sort)): SMTFun
func (o *SMTFunObjT) ActualCreate(args rt.Tuple3[Identifier, []Sort, Sort]) *SMTFun {
 sourceSelectedFactoryNativeGuard(o.sourceModule)
	return NewSMTFun(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SMTFunObjT) CreateIfNonExistent(args rt.Tuple3[Identifier, []Sort, Sort]) *SMTFun {
 sourceSelectedFactoryNativeGuard(o.sourceModule);sourceFunNativeInputs(args.F1,args.F2,args.F3)
	return cfCreate(o.pool, args, o.ActualCreate)
}
func(o *SMTFunObjT) Unapply(v *SMTFun) rt.Option[rt.Tuple3[Identifier, []Sort, Sort]]{sourceSelectedFactoryNativeGuard(o.sourceModule);return o.condFlyweightFactoryBase.Unapply(v)}


// Macro: class Macro private[terms] (val id, val argSorts, val resultSort) extends Applicable with ConditionalFlyweight[...]
type Macro struct {
	CondFlyweight
	id         Identifier
	argSorts   []Sort
	resultSort Sort
}

func NewMacro(id Identifier, argSorts []Sort, resultSort Sort) *Macro {
	x := &Macro{id: id, argSorts: argSorts, resultSort: resultSort}
	x.initCF(x, rt.Tuple3[Identifier, []Sort, Sort]{F1: id, F2: argSorts, F3: resultSort})
	return x
}

func (*Macro) Is_Symbol()         {}
func (*Macro) Is_Applicable()     {}
func (x *Macro) Id() Identifier   { return x.id }
func (x *Macro) ArgSorts() []Sort { return x.argSorts }
func (x *Macro) ResultSort() Sort { return x.resultSort }

// MacroObjT: object Macro extends CondFlyweightFactory[(Identifier, Seq[Sort], Sort), Macro, Macro]
type MacroObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[Identifier, []Sort, Sort], *Macro]
}

var MacroObj = &MacroObjT{newCondFlyweightFactoryBase[rt.Tuple3[Identifier, []Sort, Sort], *Macro]()}

func (o *MacroObjT) Apply(v1 rt.Tuple3[Identifier, []Sort, Sort]) *Macro {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Identifier, Stack[Sort], Sort)): Macro
func (*MacroObjT) ActualCreate(args rt.Tuple3[Identifier, []Sort, Sort]) *Macro {
	return NewMacro(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MacroObjT) CreateIfNonExistent(args rt.Tuple3[Identifier, []Sort, Sort]) *Macro {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// Var: class Var private[terms] (val id, val sort, val isWildcard) extends Function with Application[Var] with ConditionalFlyweight[...]
type Var struct {
 sourceVar *sourceVarOwner
	CondFlyweight
	TermBase
	id         Identifier
	sort       Sort
	isWildcard bool
}

func NewVar(id Identifier, sort Sort, isWildcard bool) *Var {
 sourceVarNativeArgs(id,sort)
	x := &Var{id: id, sort: sort, isWildcard: isWildcard}
	x.initCF(x, rt.Tuple3[Identifier, Sort, bool]{F1: id, F2: sort, F3: isWildcard})
	x.InitSelf(x)
	return x
}

func (*Var) Is_Symbol()         {}
func (*Var) Is_Function()       {}
func (*Var) Is_Applicable()     {}
func (*Var) Is_Application()    {}
func (x *Var) Id() Identifier   { if x.sourceVar!=nil{x.requireSourceVar()};return x.id }
func (x *Var) Sort() Sort       { if x.sourceVar!=nil{x.requireSourceVar()};return x.sort }
func (x *Var) IsWildcard() bool { if x.sourceVar!=nil{x.requireSourceVar()};return x.isWildcard }

// Applicable: val applicable: Var = this
func (x *Var) Applicable() *Var { if x.sourceVar!=nil{x.requireSourceVar()};return x }
func (x *Var) Args() []Term     { x.requireOrdinaryVar();return []Term{} }

// ArgSorts: val argSorts: Seq[Sort] = Seq(sorts.Unit)
func (x *Var) ArgSorts() []Sort { x.requireOrdinaryVar();return []Sort{Unit} }
func (x *Var) ResultSort() Sort { if x.sourceVar!=nil{x.requireSourceVar()};return x.sort }

func (x *Var) String() string {
 if x.sourceVar!=nil{v,k:=sourceVarString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Var String unavailable"})};return v}
	return x.toString.Get(func() string {
		return rt.Str(x.id)
	})
}

// Copy: def copy(id, sort, isWildcard) = Var(id, sort, isWildcard)
func (x *Var) Copy(id Identifier, sort Sort, isWildcard bool) *Var {
 x.requireOrdinaryVar();sourceVarNativeArgs(id,sort)
	return VarObj.Apply(rt.Tuple3[Identifier, Sort, bool]{F1: id, F2: sort, F3: isWildcard})
}

// VarObjT: object Var extends CondFlyweightFactory[(Identifier, Sort, Boolean), Var, Var]
type VarObjT struct {
 sourceVarFactory *sourceVarFactoryOwner
	condFlyweightFactoryBase[rt.Tuple3[Identifier, Sort, bool], *Var]
}

var VarObj = &VarObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[rt.Tuple3[Identifier, Sort, bool], *Var]()} 

func (o *VarObjT) Apply(v1 rt.Tuple3[Identifier, Sort, bool]) *Var {
 o.requireOrdinaryVarFactory()
 sourceVarNativeArgs(v1.F1,v1.F2)
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Identifier, Sort, Boolean)): Var
func (o *VarObjT) ActualCreate(args rt.Tuple3[Identifier, Sort, bool]) *Var {
 o.requireOrdinaryVarFactory()
	return NewVar(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *VarObjT) CreateIfNonExistent(args rt.Tuple3[Identifier, Sort, bool]) *Var {
 o.requireOrdinaryVarFactory()
 sourceVarNativeArgs(args.F1,args.F2)
	return cfCreate(o.pool, args, o.ActualCreate)
}

func(o *VarObjT) Unapply(v *Var) rt.Option[rt.Tuple3[Identifier,Sort,bool]]{o.requireOrdinaryVarFactory();return o.condFlyweightFactoryBase.Unapply(v)}

// App: class App private[terms] (val applicable: Applicable, val args: Seq[Term]) extends Application[Applicable] with ConditionalFlyweight[...]
type App struct {
	CondFlyweight
 sourceApp *sourceAppOwner
	TermBase
	applicable Applicable
	args       []Term
	sort       Sort
}

func NewApp(applicable Applicable, args []Term) *App {
 sourceAppNativeInputs(applicable,args)
	x := &App{applicable: applicable, args: args}
	// utils.assertExpectedSorts(applicable, args)
	Utils.AssertExpectedSorts(applicable, args)
	x.sort = applicable.ResultSort()
	x.initCF(x, rt.Tuple2[Applicable, []Term]{F1: applicable, F2: args})
	x.InitSelf(x)
	return x
}

func (x *App) Applicable() Applicable { if x.sourceApp!=nil{x.requireSourceApp()};return x.applicable }
func (x *App) Args() []Term           { x.requireOrdinaryApp();return x.args }
func (x *App) Sort() Sort             { if x.sourceApp!=nil{x.requireSourceApp()};return x.sort }
func (*App) Is_Application()          {}

// Copy: def copy(applicable = applicable, args = args) = App(applicable, args)
func (x *App) Copy(applicable Applicable, args []Term) *App {
 x.requireOrdinaryApp()
	return AppObj.Apply2(applicable, args)
}

func (x *App) String() string {
 if x.sourceApp!=nil{v,k:=sourceAppString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source App String unavailable"})};return v}
	return x.toString.Get(func() string {
		if len(x.args) == 0 {
			return rt.Str(x.applicable.Id())
		}
		parts := []string{}
		for _, a := range x.args {
			parts = append(parts, rt.Str(a))
		}
		return fmt.Sprintf("%s(%s)", rt.Str(x.applicable.Id()), strings.Join(parts, ", "))
	})
}

// AppObjT: object App extends CondFlyweightTermFactory[(Applicable, Seq[Term]), App]
type AppObjT struct {
 sourceModule *sourceSelectedFactoryOwner
	condFlyweightFactoryBase[rt.Tuple2[Applicable, []Term], *App]
}

var AppObj = &AppObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[rt.Tuple2[Applicable, []Term], *App]()}

// Apply: def apply(applicable, args) = createIfNonExistent((applicable, args))
func (o *AppObjT) Apply(v1 rt.Tuple2[Applicable, []Term]) *App {
 sourceSelectedFactoryNativeGuard(o.sourceModule);sourceAppNativeInputs(v1.F1,v1.F2)
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// Apply2: def apply(applicable: Applicable, args: Seq[Term]) = createIfNonExistent((applicable, args))
func (o *AppObjT) Apply2(applicable Applicable, args []Term) *App {
 sourceSelectedFactoryNativeGuard(o.sourceModule)
	return o.Apply(rt.Tuple2[Applicable, []Term]{F1: applicable, F2: args})
}

// Apply3: def apply(applicable: Applicable, arg: Term) = createIfNonExistent((applicable, Seq(arg)))
func (o *AppObjT) Apply3(applicable Applicable, arg Term) *App {
 sourceSelectedFactoryNativeGuard(o.sourceModule)
	return o.Apply(rt.Tuple2[Applicable, []Term]{F1: applicable, F2: []Term{arg}})
}

// ActualCreate: override def actualCreate(args: (Applicable, Seq[Term])): App
func (o *AppObjT) ActualCreate(args rt.Tuple2[Applicable, []Term]) *App {
 sourceSelectedFactoryNativeGuard(o.sourceModule)
	return NewApp(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *AppObjT) CreateIfNonExistent(args rt.Tuple2[Applicable, []Term]) *App {
 sourceSelectedFactoryNativeGuard(o.sourceModule);sourceAppNativeInputs(args.F1,args.F2)
	return cfCreate(o.pool, args, o.ActualCreate)
}

// AppHint: case class AppHint(applicable: Applicable) extends Term
// Applicable only to be used as a hint for quantified chunks.
type AppHint struct {
	TermBase
	applicable Applicable
}

func NewAppHint(applicable Applicable) *AppHint {
	x := &AppHint{applicable: applicable}
	x.InitSelf(x)
	return x
}

func (x *AppHint) Applicable() Applicable { return x.applicable }
func (x *AppHint) Sort() Sort             { return x.applicable.ResultSort() }
func (*AppHint) Is_Term()                 {}
func (*AppHint) Is_Node()                 {}
func (*AppHint) ProductPrefix() string    { return "AppHint" }
func (x *AppHint) ProductElements() []any { return []any{x.applicable} }
func (x *AppHint) String() string         { return fmt.Sprintf("AppHint(%s)", rt.Str(x.applicable)) }

/*
 * Terms
 */

// Term: sealed trait Term extends Node
//
// Why not have a Term[S <: Sort]?
// Then we cannot have optimising extractor objects anymore, because these
// don't take type parameters. However, defining a DSL seems to only be
// possible when Term can be parameterised ...
// Hm, reusing e.g. Times for Ints and Perm seems to be problematic w.r.t.
// to optimising extractor objects because the optimisations depend on the
// sort, e.g. IntLiteral(a) * IntLiteral(b) ~~> IntLiteral(a * b),
//
//	Perm(t) * FullPerm() ~~> Perm(t)
//
// It would be better if we could specify dsl.Operand for different
// Term[Sorts], along with the optimisations. Maybe some type level
// programming can be used to have an implicit that applies the
// optimisations, as done in the work on the type safe builder pattern.
//
// Scala concrete members of the trait are the TermBase methods below; the interface lists all members.
type Term interface {
	Node
	Is_Term()
	Sort() Sort
	EqEqEq(t Term) Term
	BangEqEq(t Term) Term
	Convert(to Sort) Term
	Subterms() []Term
	Visit(f rt.PF[Term, any])
	VisitOpt(f func(Term) bool)
	ExistsDefined(f rt.PF[Term, any]) bool
	HasSubterm(subterm Term) bool
	Transform(pre rt.PF[Term, Term], recursive func(Term) bool, post rt.PF[Term, Term]) Term
	Replace(original Term, replacement Term) Term
	Replace3(replacements rt.Map[Term, Term]) Term
	Contains(t Term) bool
	FreeVariables() *InsertionOrderedSet[*Var]
	TopLevelConjuncts() []Term
}

// TermBase carries the concrete members of trait Term; the chain root embeds rt.SelfHolder.
type TermBase struct {
    sourceSubterms *sourceSelectedSubtermsOwner
    sourceTopLevel *sourceTermTopLevelOwner
	rt.SelfHolder
	subterms          rt.Lazy[[]Term]
	freeVariables     rt.Lazy[*InsertionOrderedSet[*Var]]
	topLevelConjuncts rt.Lazy[[]Term]
}

// term returns the concrete object (Scala this).
func (b *TermBase) term() Term { sourceTermNativeGuard(b.Self());return b.Self().(Term) }

func (*TermBase) Is_Term() {}

// EqEqEq: def ===(t: Term): Term = Equals(this, t)
func (b *TermBase) EqEqEq(t Term) Term { return EqualsObj.Apply(b.term(), t) }

// BangEqEq: def !==(t: Term): Term = Not(Equals(this, t))
func (b *TermBase) BangEqEq(t Term) Term { return NotObj.Apply(EqualsObj.Apply(b.term(), t)) }

// Convert: def convert(to: Sort): Term = SortWrapper(this, to)
func (b *TermBase) Convert(to Sort) Term {
	return SortWrapperObj.Apply(rt.Tuple2[Term, Sort]{F1: b.term(), F2: to})
}

// Subterms: lazy val subterms: Seq[Term] = state.utils.subterms(this)
func (b *TermBase) Subterms() []Term { sourceTermNativeGuard(b.Self());
	return b.subterms.Get(func() []Term { return UtilsPkgObj.Subterms(b.term()) })
}

// Visit: see ast.utility.Visitor.visit
func (b *TermBase) Visit(f rt.PF[Term, any]) {
	silver.Visitor.Visit(b.term(), UtilsPkgObj.Subterms, f)
}

// VisitOpt: see ast.utility.Visitor.visitOpt
func (b *TermBase) VisitOpt(f func(Term) bool) {
	silver.Visitor.VisitOpt(b.term(), UtilsPkgObj.Subterms, f)
}

// ExistsDefined: see ast.utility.Visitor.existsDefined
func (b *TermBase) ExistsDefined(f rt.PF[Term, any]) bool {
	return silver.Visitor.ExistsDefined(b.term(), UtilsPkgObj.Subterms, f)
}

// HasSubterm: see ast.utility.Visitor.hasSubnode
func (b *TermBase) HasSubterm(subterm Term) bool {
	return silver.Visitor.HasSubnode(b.term(), subterm, UtilsPkgObj.Subterms)
}

// Transform: def transform(pre, recursive, post): this.type = state.utils.transform(this, pre)(recursive, post)
// (Scala default arguments are passed explicitly at each call site.)
func (b *TermBase) Transform(pre rt.PF[Term, Term], recursive func(Term) bool, post rt.PF[Term, Term]) Term {
	return UtilsPkgObj.Transform(b.term(), pre, recursive, post)
}

// Replace: def replace(original: Term, replacement: Term): Term
func (b *TermBase) Replace(original Term, replacement Term) Term { sourceTermNativeGuard(b.Self());
	if rt.Equal(original, replacement) {
		return b.term()
	}
	pre := func(t Term) (Term, bool) {
		if rt.Equal(original, t) {
			return replacement, true
		}
		return nil, false
	}
	recursive := func(t Term) bool { _, ok := pre(t); return !ok }
	return b.term().Transform(pre, recursive, rt.EmptyPF[Term, Term]())
}

// Replace3: def replace[T <: Term : ClassTag](replacements: Map[T, Term]): Term
// (method-level type parameter erased to its upper bound Term.)
func (b *TermBase) Replace3(replacements rt.Map[Term, Term]) Term { sourceTermNativeGuard(b.Self());
	if replacements.IsEmpty() {
		return b.term()
	}
	pre := func(t Term) (Term, bool) {
		if v := replacements.Get(t); v.IsDefined() {
			return v.Get(), true
		}
		return nil, false
	}
	recursive := func(t Term) bool { _, ok := pre(t); return !ok }
	return b.term().Transform(pre, recursive, rt.EmptyPF[Term, Term]())
}

// Contains: def contains(t: Term): Boolean = this.existsDefined{case `t` =>}
func (b *TermBase) Contains(t Term) bool {
	return b.term().ExistsDefined(func(x Term) (any, bool) {
		if rt.Equal(x, t) {
			return nil, true
		}
		return nil, false
	})
}

// FreeVariables: lazy val freeVariables: InsertionOrderedSet[Var]
func (b *TermBase) FreeVariables() *InsertionOrderedSet[*Var] { sourceTermNativeGuard(b.Self());
	return b.freeVariables.Get(func() *InsertionOrderedSet[*Var] {
		return Term_ReduceTree(b.term(), func(t Term, freeVarsChildren []*InsertionOrderedSet[*Var]) *InsertionOrderedSet[*Var] {
			freeVars := InsertionOrderedSetObj_Apply4(flattenIOS(freeVarsChildren))
			switch x := t.(type) {
			case *Quantification:
				return InsertionOrderedSetObj_Apply4(rt.FilterNot(freeVars.Iterator(), func(y *Var) bool { return rt.Contains(x.Vars(), y) }))
			case *Let:
				lvars := x.Bindings().KeySet()
				return InsertionOrderedSetObj_Apply4(rt.FilterNot(freeVars.Iterator(), lvars.Contains))
			case *Var:
				return freeVars.Incl(x)
			default:
				return freeVars
			}
		})
	})
}

// flattenIOS: freeVarsChildren.flatten (helper private to state_terms.go).
func flattenIOS(xs []*InsertionOrderedSet[*Var]) []*Var {
	out := []*Var{}
	for _, s := range xs {
		out = append(out, s.Iterator()...)
	}
	return out
}

// TopLevelConjuncts: lazy val topLevelConjuncts: Seq[Term]
func (b *TermBase) TopLevelConjuncts() []Term { sourceTermNativeGuard(b.Self());
	return b.topLevelConjuncts.Get(func() []Term {
		if and, ok := b.term().(*And); ok {
			out := []Term{}
			for _, s := range and.Subterms() {
				out = append(out, s.TopLevelConjuncts()...)
			}
			return out
		}
		return []Term{b.term()}
	})
}

// Term_ReduceTree: see ast.utility.Visitor.reduceTree
func Term_ReduceTree[R any](self Term, f func(Term, []R) R) R {
	return silver.Visitor.ReduceTree(self, UtilsPkgObj.Subterms, f)
}

// Term_DeepCollect: see ast.utility.Visitor.deepCollect
func Term_DeepCollect[R any](self Term, f rt.PF[Term, R]) []R {
	return silver.Visitor.DeepCollect([]Term{self}, UtilsPkgObj.Subterms, f)
}

// Term_ShallowCollect: see ast.utility.Visitor.shallowCollect
func Term_ShallowCollect[R any](self Term, f rt.PF[Term, R]) []R {
	return silver.Visitor.ShallowCollect([]Term{self}, UtilsPkgObj.Subterms, f)
}

// Term_Find: see ast.utility.Visitor.find
func Term_Find[R any](self Term, f rt.PF[Term, R]) rt.Option[R] {
	return silver.Visitor.Find(self, UtilsPkgObj.Subterms, f)
}

// Term_Replace2: def replace(originals: Seq[Term], replacements: Seq[Term]): Term
func Term_Replace2(self Term, originals []Term, replacements []Term) Term {
	if len(originals) == 0 {
		return self
	}
	return self.Replace3(rt.MapOf(rt.Zip(originals, replacements)...))
}

/*
 * Literals
 */

// Literal: sealed trait Literal extends Term
type Literal interface {
	Term
	Is_Literal()
}

// IntLiteral: class IntLiteral private[terms] (val n: BigInt) extends ArithmeticTerm with Literal with ConditionalFlyweight[BigInt, IntLiteral]
type IntLiteral struct {
	CondFlyweight
 sourceIntLiteral *sourceIntLiteralOwner
	TermBase
	n *big.Int
}

func NewIntLiteral(n *big.Int) *IntLiteral {
	x := &IntLiteral{n: n}
	x.initCF(x, n)
	x.InitSelf(x)
	return x
}

func (*IntLiteral) Is_ArithmeticTerm() {}
func (*IntLiteral) Is_Term()           {}
func (*IntLiteral) Is_Literal()        {}
func (x *IntLiteral) N() *big.Int      { x.requireOrdinaryIntLiteral();return x.n }
func (x *IntLiteral) Sort() Sort         { if x.sourceIntLiteral!=nil{x.requireSourceIntLiteral();return x.sourceIntLiteral.sort};return Int }

// Plus: def +(m: Int) = IntLiteral(n + m)
func (x *IntLiteral) Plus(m int) *IntLiteral {
 x.requireOrdinaryIntLiteral()
	return IntLiteralObj.Apply(new(big.Int).Add(x.n, big.NewInt(int64(m))))
}

// Minus: def -(m: Int) = IntLiteral(n - m)
func (x *IntLiteral) Minus(m int) *IntLiteral {
 x.requireOrdinaryIntLiteral()
	return IntLiteralObj.Apply(new(big.Int).Sub(x.n, big.NewInt(int64(m))))
}

// Times: def *(m: Int) = IntLiteral(n * m)
func (x *IntLiteral) Times(m int) *IntLiteral {
 x.requireOrdinaryIntLiteral()
	return IntLiteralObj.Apply(new(big.Int).Mul(x.n, big.NewInt(int64(m))))
}

// Div: def /(m: Int) = Div(this, IntLiteral(m))
func (x *IntLiteral) Div(m int) Term {
 x.requireOrdinaryIntLiteral()
	return DivObj.Apply(rt.Tuple2[Term, Term]{F1: x, F2: IntLiteralObj.Apply(big.NewInt(int64(m)))})
}

// String: override lazy val toString = n.toString()
func (x *IntLiteral) String() string {
 if x.sourceIntLiteral!=nil{v,k:=sourceIntLiteralString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source IntLiteral String unavailable"})};return v}
	return x.toString.Get(func() string {
		return x.n.String()
	})
}

// IntLiteralObjT: object IntLiteral extends CondFlyweightFactory[BigInt, IntLiteral, IntLiteral]
type IntLiteralObjT struct {
 sourceModule *sourceSelectedFactoryOwner
	condFlyweightFactoryBase[*big.Int, *IntLiteral]
}

var IntLiteralObj = &IntLiteralObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[*big.Int, *IntLiteral]()}

func (o *IntLiteralObjT) Apply(v1 *big.Int) *IntLiteral {
 sourceSelectedFactoryNativeGuard(o.sourceModule)
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: BigInt): IntLiteral = new IntLiteral(args)
func (o *IntLiteralObjT) ActualCreate(args *big.Int) *IntLiteral { sourceSelectedFactoryNativeGuard(o.sourceModule);return NewIntLiteral(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *IntLiteralObjT) CreateIfNonExistent(args *big.Int) *IntLiteral {
 sourceSelectedFactoryNativeGuard(o.sourceModule)
	return cfCreate(o.pool, args, o.ActualCreate)
}

// NullObjT: case object Null extends Term with Literal
type NullObjT struct {
	TermBase
	_ byte
}

var NullObj = newNullObj()

func newNullObj() *NullObjT {
	x := &NullObjT{}
	x.InitSelf(x)
	return x
}

func (*NullObjT) Is_Node()               {}
func (*NullObjT) Is_Literal()            {}
func (*NullObjT) Sort() Sort             { return Ref }
func (*NullObjT) String() string         { return "Null" }
func (*NullObjT) ProductPrefix() string  { return "Null" }
func (*NullObjT) ProductElements() []any { return nil }

// ZeroMaskT: case object ZeroMask extends Term with Literal
type ZeroMaskT struct {
	TermBase
	_ byte
}

var ZeroMask = newZeroMask()

func newZeroMask() *ZeroMaskT {
	x := &ZeroMaskT{}
	x.InitSelf(x)
	return x
}

func (*ZeroMaskT) Is_Node()               {}
func (*ZeroMaskT) Is_Literal()            {}
func (*ZeroMaskT) Sort() Sort             { return MaskSort }
func (*ZeroMaskT) String() string         { return "ZeroMask" }
func (*ZeroMaskT) ProductPrefix() string  { return "ZeroMask" }
func (*ZeroMaskT) ProductElements() []any { return nil }

// PredZeroMaskT: case object PredZeroMask extends Term with Literal
type PredZeroMaskT struct {
	TermBase
	_ byte
}

var PredZeroMask = newPredZeroMask()

func newPredZeroMask() *PredZeroMaskT {
	x := &PredZeroMaskT{}
	x.InitSelf(x)
	return x
}

func (*PredZeroMaskT) Is_Node()               {}
func (*PredZeroMaskT) Is_Literal()            {}
func (*PredZeroMaskT) Sort() Sort             { return PredMaskSort }
func (*PredZeroMaskT) String() string         { return "PredZeroMask" }
func (*PredZeroMaskT) ProductPrefix() string  { return "PredZeroMask" }
func (*PredZeroMaskT) ProductElements() []any { return nil }

// BooleanTerm: sealed trait BooleanTerm extends Term { override val sort = sorts.Bool }
type BooleanTerm interface {
	Term
	Is_BooleanTerm()
}

// ArithmeticTerm: sealed abstract class ArithmeticTerm extends Term { val sort = sorts.Int }
type ArithmeticTerm interface {
	Term
	Is_ArithmeticTerm()
}

// ComparisonTerm: sealed trait ComparisonTerm extends BooleanTerm
type ComparisonTerm interface {
	BooleanTerm
	Is_ComparisonTerm()
}

// BooleanLiteral: sealed trait BooleanLiteral extends BooleanTerm with Literal
type BooleanLiteral interface {
	BooleanTerm
	Literal
	Is_BooleanLiteral()
	Value() bool
}

// BooleanLiteralObjT: object BooleanLiteral extends (Boolean => BooleanLiteral)
type BooleanLiteralObjT struct{ _ byte }

var BooleanLiteralObj = &BooleanLiteralObjT{}

// Apply: def apply(b: Boolean): BooleanLiteral = if (b) True else False
func (*BooleanLiteralObjT) Apply(b bool) BooleanLiteral {
	if b {
        sourceTermNativeGuard(TrueObj)
		return TrueObj
	}
    sourceTermNativeGuard(FalseObj)
	return FalseObj
}

// TrueObjT: case object True extends BooleanLiteral
type TrueObjT struct {
    sourceBoolean *sourceBooleanLiteralOwner
    sourceNativeBoolean bool
	TermBase
	_ byte
}

var TrueObj = newTrue()

func newTrue() *TrueObjT {
	x := &TrueObjT{}
	x.InitSelf(x)
	return x
}

func (*TrueObjT) Is_Node()               {}
func (*TrueObjT) Is_BooleanTerm()        {}
func (*TrueObjT) Is_Literal()            {}
func (*TrueObjT) Is_BooleanLiteral()     {}
func (x *TrueObjT) Sort() Sort {if x.sourceBoolean!=nil{x.requireSourceBooleanLiteral();return x.sourceBoolean.sort};x.sourceNativeBoolean=true;return Bool}
func (x *TrueObjT) Value() bool {if x.sourceBoolean!=nil{x.requireSourceBooleanLiteral()}else{x.sourceNativeBoolean=true};return true}
func (x *TrueObjT) String() string {if x.sourceBoolean!=nil{v,k:=sourceBooleanLiteralString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source BooleanLiteral String"})};return v};x.sourceNativeBoolean=true;return "True"}
func (x *TrueObjT) ProductPrefix() string {if x.sourceBoolean==nil{x.sourceNativeBoolean=true};return "True"}
func (x *TrueObjT) ProductElements() []any {if x.sourceBoolean!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source BooleanLiteral native product held"})};x.sourceNativeBoolean=true;return nil}

// FalseObjT: case object False extends BooleanLiteral
type FalseObjT struct {
    sourceBoolean *sourceBooleanLiteralOwner
    sourceNativeBoolean bool
	TermBase
	_ byte
}

var FalseObj = newFalse()

func newFalse() *FalseObjT {
	x := &FalseObjT{}
	x.InitSelf(x)
	return x
}

func (*FalseObjT) Is_Node()               {}
func (*FalseObjT) Is_BooleanTerm()        {}
func (*FalseObjT) Is_Literal()            {}
func (*FalseObjT) Is_BooleanLiteral()     {}
func (x *FalseObjT) Sort() Sort {if x.sourceBoolean!=nil{x.requireSourceBooleanLiteral();return x.sourceBoolean.sort};x.sourceNativeBoolean=true;return Bool}
func (x *FalseObjT) Value() bool {if x.sourceBoolean!=nil{x.requireSourceBooleanLiteral()}else{x.sourceNativeBoolean=true};return false}
func (x *FalseObjT) String() string {if x.sourceBoolean!=nil{v,k:=sourceBooleanLiteralString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source BooleanLiteral String"})};return v};x.sourceNativeBoolean=true;return "False"}
func (x *FalseObjT) ProductPrefix() string {if x.sourceBoolean==nil{x.sourceNativeBoolean=true};return "False"}
func (x *FalseObjT) ProductElements() []any {if x.sourceBoolean!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source BooleanLiteral native product held"})};x.sourceNativeBoolean=true;return nil}

/*
 * Quantifiers
 */

// Quantifier: sealed trait Quantifier
type Quantifier interface {
	Is_Quantifier()
}

// ForallT: case object Forall extends Quantifier
type ForallT struct {
    sourceForall *sourceForallModuleOwner
    sourceForallNativeAccessed bool
	_ byte
}

var Forall = &ForallT{}

// Is_Quantifier: marker of trait Quantifier.
func (*ForallT) Is_Quantifier() {}

// qidCounter: private val qidCounter = new AtomicInteger()
var forallQidCounter atomic.Int64

// DefaultName: def defaultName = s"quant-u-${qidCounter.getAndIncrement()}"
func (f *ForallT) DefaultName() string {
    f.requireOrdinarySourceForall()
	return fmt.Sprintf("quant-u-%d", forallQidCounter.Add(1)-1)
}

// Apply: def apply(qvar: Var, tBody: Term, trigger: Trigger): Quantification
func (f *ForallT) Apply(qvar *Var, tBody Term, trigger *Trigger) *Quantification {
    f.requireOrdinarySourceForall()
    sourceQuantificationNativeInputs(f,[]*Var{qvar},tBody,[]*Trigger{trigger})
	return f.Apply2(qvar, tBody, trigger, f.DefaultName())
}

// Apply2: def apply(qvar: Var, tBody: Term, trigger: Trigger, name: String)
func (f *ForallT) Apply2(qvar *Var, tBody Term, trigger *Trigger, name string) *Quantification {
    f.requireOrdinarySourceForall()
    sourceQuantificationNativeInputs(f,[]*Var{qvar},tBody,[]*Trigger{trigger})
	return QuantificationObj.Apply3(Forall, []*Var{qvar}, tBody, []*Trigger{trigger}, name)
}

// Apply3: def apply(qvar: Var, tBody: Term, trigger: Trigger, name: String, isGlobal: Boolean)
func (f *ForallT) Apply3(qvar *Var, tBody Term, trigger *Trigger, name string, isGlobal bool) *Quantification {
    f.requireOrdinarySourceForall()
    sourceQuantificationNativeInputs(f,[]*Var{qvar},tBody,[]*Trigger{trigger})
	return QuantificationObj.Apply5(Forall, []*Var{qvar}, tBody, []*Trigger{trigger}, name, isGlobal)
}

// Apply4: def apply(qvar: Var, tBody: Term, triggers: Seq[Trigger]): Quantification
func (f *ForallT) Apply4(qvar *Var, tBody Term, triggers []*Trigger) *Quantification {
    f.requireOrdinarySourceForall()
    sourceQuantificationNativeInputs(f,[]*Var{qvar},tBody,triggers)
	return f.Apply5(qvar, tBody, triggers, f.DefaultName())
}

// Apply5: def apply(qvar: Var, tBody: Term, triggers: Seq[Trigger], name: String)
func (f *ForallT) Apply5(qvar *Var, tBody Term, triggers []*Trigger, name string) *Quantification {
    f.requireOrdinarySourceForall()
    sourceQuantificationNativeInputs(f,[]*Var{qvar},tBody,triggers)
	return QuantificationObj.Apply3(Forall, []*Var{qvar}, tBody, triggers, name)
}

// Apply6: def apply(qvar: Var, tBody: Term, triggers: Seq[Trigger], name: String, isGlobal: Boolean)
func (f *ForallT) Apply6(qvar *Var, tBody Term, triggers []*Trigger, name string, isGlobal bool) *Quantification {
    f.requireOrdinarySourceForall()
    sourceQuantificationNativeInputs(f,[]*Var{qvar},tBody,triggers)
	return QuantificationObj.Apply5(Forall, []*Var{qvar}, tBody, triggers, name, isGlobal)
}

// Apply7: def apply(qvars: Seq[Var], tBody: Term, trigger: Trigger): Quantification
func (f *ForallT) Apply7(qvars []*Var, tBody Term, trigger *Trigger) *Quantification {
    f.requireOrdinarySourceForall()
    sourceQuantificationNativeInputs(f,qvars,tBody,[]*Trigger{trigger})
	return f.Apply8(qvars, tBody, trigger, f.DefaultName())
}

// Apply8: def apply(qvars: Seq[Var], tBody: Term, trigger: Trigger, name: String)
func (f *ForallT) Apply8(qvars []*Var, tBody Term, trigger *Trigger, name string) *Quantification {
    f.requireOrdinarySourceForall()
    sourceQuantificationNativeInputs(f,qvars,tBody,[]*Trigger{trigger})
	return QuantificationObj.Apply3(Forall, qvars, tBody, []*Trigger{trigger}, name)
}

// Apply9: def apply(qvars: Seq[Var], tBody: Term, trigger: Trigger, name: String, isGlobal: Boolean)
func (f *ForallT) Apply9(qvars []*Var, tBody Term, trigger *Trigger, name string, isGlobal bool) *Quantification {
    f.requireOrdinarySourceForall()
    sourceQuantificationNativeInputs(f,qvars,tBody,[]*Trigger{trigger})
	return QuantificationObj.Apply5(Forall, qvars, tBody, []*Trigger{trigger}, name, isGlobal)
}

// Apply10: def apply(qvars: Seq[Var], tBody: Term, triggers: Seq[Trigger]): Quantification
func (f *ForallT) Apply10(qvars []*Var, tBody Term, triggers []*Trigger) *Quantification {
    f.requireOrdinarySourceForall()
    sourceQuantificationNativeInputs(f,qvars,tBody,triggers)
	return f.Apply11(qvars, tBody, triggers, f.DefaultName())
}

// Apply11: def apply(qvars: Seq[Var], tBody: Term, triggers: Seq[Trigger], name: String)
func (f *ForallT) Apply11(qvars []*Var, tBody Term, triggers []*Trigger, name string) *Quantification {
    f.requireOrdinarySourceForall()
    sourceQuantificationNativeInputs(f,qvars,tBody,triggers)
	return QuantificationObj.Apply3(Forall, qvars, tBody, triggers, name)
}

// Apply12: def apply(qvars: Seq[Var], tBody: Term, triggers: Seq[Trigger], name: String, isGlobal: Boolean)
func (f *ForallT) Apply12(qvars []*Var, tBody Term, triggers []*Trigger, name string, isGlobal bool) *Quantification {
    f.requireOrdinarySourceForall()
    sourceQuantificationNativeInputs(f,qvars,tBody,triggers)
	return QuantificationObj.Apply5(Forall, qvars, tBody, triggers, name, isGlobal)
}

// Unapply: def unapply(q: Quantification): Some[(Seq[Var], Term, Seq[Trigger], String, Boolean)]
func (f *ForallT) Unapply(q *Quantification) rt.Option[rt.Tuple5[[]*Var, Term, []*Trigger, string, bool]] {
    f.requireOrdinarySourceForall();sourceTermNativeGuard(q)
	return rt.Some(rt.Tuple5[[]*Var, Term, []*Trigger, string, bool]{F1: q.vars, F2: q.body, F3: q.triggers, F4: q.name, F5: q.isGlobal})
}

// String: override lazy val toString = "QA"
func (f *ForallT) String() string { if f.sourceForall!=nil{v,k:=sourceForallString(f);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Forall String held"})};return v};f.requireOrdinarySourceForall();return "QA" }
func (*ForallT) ProductPrefix() string  { return "Forall" }
func (f *ForallT) ProductElements() []any { f.requireOrdinarySourceForall();return nil }

// SimplifyingForallT: object SimplifyingForall
type SimplifyingForallT struct{ _ byte }

var SimplifyingForall = &SimplifyingForallT{}

// Apply: def apply(qvars: Seq[Var], tBody: Term, triggers: Seq[Trigger]): Term
func (*SimplifyingForallT) Apply(qvars []*Var, tBody Term, triggers []*Trigger) Term {
    sourceQuantificationNativeInputs(Forall,qvars,tBody,triggers)
	switch {
	case tBody == Term(TrueObj):
		return TrueObj
	case tBody == Term(FalseObj) && len(qvars) > 0:
		// This assumes that every sort is non-empty, which should be a safe assumption, since otherwise, declaring a
		// variable of that sort would also already be unsound.
		return FalseObj
	default:
		if len(qvars) == 0 {
			return tBody
		}
		return Forall.Apply10(qvars, tBody, triggers)
	}
}

// ExistsT: case object Exists extends Quantifier
type ExistsT struct {
	_ byte
}

var Exists = &ExistsT{}

// Is_Quantifier: marker of trait Quantifier.
func (*ExistsT) Is_Quantifier() {}

// Apply: def apply(qvar: Var, tBody: Term, triggers: Seq[Trigger])
func (e *ExistsT) Apply(qvar *Var, tBody Term, triggers []*Trigger) *Quantification {
	return e.Apply2(stateTermsOneVar(qvar), tBody, triggers)
}

// Apply2: def apply(qvars: Seq[Var], tBody: Term, triggers: Seq[Trigger])
func (*ExistsT) Apply2(qvars []*Var, tBody Term, triggers []*Trigger) *Quantification {
	return QuantificationObj.Apply2(Exists, qvars, tBody, triggers)
}

// Apply3: def apply(qvars: Iterable[Var], tBody: Term, triggers: Seq[Trigger]) = Quantification(Exists, qvars.toSeq, ...)
func (e *ExistsT) Apply3(qvars []*Var, tBody Term, triggers []*Trigger) *Quantification {
	return e.Apply2(qvars, tBody, triggers)
}

// String: override lazy val toString = "QE"
func (*ExistsT) String() string         { return "QE" }
func (*ExistsT) ProductPrefix() string  { return "Exists" }
func (*ExistsT) ProductElements() []any { return nil }

// stateTermsOneVar wraps one variable as a sequence (Scala qvar :: Nil).
func stateTermsOneVar(v *Var) []*Var { return []*Var{v} }

// Quantification: class Quantification private[terms] (...) with 7 params (binding: StateFields pattern).
type QuantificationFields struct {
	q        Quantifier
	vars     []*Var
	body     Term
	triggers []*Trigger
	name     string
	isGlobal bool
	weight   rt.Option[int]
}

type Quantification struct {
    sourceQuantification *sourceQuantificationOwner
	CondFlyweight
	TermBase
	QuantificationFields
	stringRepresentation             rt.Lazy[string]
	stringRepresentationWithTriggers rt.Lazy[string]
}

// NewQuantification: constructor of class Quantification.
func NewQuantification(q Quantifier, vars []*Var, body Term, triggers []*Trigger, name string, isGlobal bool, weight rt.Option[int]) *Quantification {
	return newQuantificationFrom(QuantificationFields{q: q, vars: vars, body: body, triggers: triggers, name: name, isGlobal: isGlobal, weight: weight})
}

// newQuantificationFrom: runs the class body (no derived vals here) and sets the flyweight members.
func newQuantificationFrom(f QuantificationFields) *Quantification {
    sourceQuantificationNativeInputs(f.q,f.vars,f.body,f.triggers)
	x := &Quantification{QuantificationFields: f}
	x.initCF(x, quantificationMembers{q: f.q, vars: f.vars, body: f.body, triggers: f.triggers, name: f.name, isGlobal: f.isGlobal, weight: f.weight})
	x.InitSelf(x)
	return x
}

// Copy: def copy(q, vars, body, triggers, name, isGlobal, weight) = Quantification(q, vars, body, triggers, name, isGlobal, weight),
// i.e. the companion's apply, which rewrites the triggers and uses the pool.
func (q *Quantification) Copy(set func(c *QuantificationFields)) *Quantification {
    q.requireOrdinarySourceQuantification()
	c := q.QuantificationFields
	set(&c)
	return QuantificationObj.Apply6(c.q, c.vars, c.body, c.triggers, c.name, c.isGlobal, c.weight)
}

// quantificationMembers: the 7-tuple equalityDefiningMembers.
type quantificationMembers struct {
	q        Quantifier
	vars     []*Var
	body     Term
	triggers []*Trigger
	name     string
	isGlobal bool
	weight   rt.Option[int]
}

func (quantificationMembers) ProductPrefix() string { return "Tuple7" }
func (m quantificationMembers) ProductElements() []any {
	return []any{m.q, m.vars, m.body, m.triggers, m.name, m.isGlobal, m.weight}
}

func (*Quantification) Is_Term()                 {}
func (*Quantification) Is_BooleanTerm()          {}
func (x *Quantification) Q() Quantifier { if x.sourceQuantification!=nil{x.requireSourceQuantification()};return x.q }
func (x *Quantification) Vars() []*Var { x.requireOrdinarySourceQuantification();return x.vars }
func (x *Quantification) Body() Term { if x.sourceQuantification!=nil{x.requireSourceQuantification()};return x.body }
func (x *Quantification) Triggers() []*Trigger { x.requireOrdinarySourceQuantification();return x.triggers }
func (x *Quantification) Name() string { if x.sourceQuantification!=nil{x.requireSourceQuantification()};return x.name }
func (x *Quantification) IsGlobal() bool { if x.sourceQuantification!=nil{x.requireSourceQuantification()};return x.isGlobal }
func (x *Quantification) Weight() rt.Option[int] { x.requireOrdinarySourceQuantification();return x.weight }

// Sort: BooleanTerm: sorts.Bool
func (x *Quantification) Sort() Sort { if x.sourceQuantification!=nil{x.requireSourceQuantification();return x.sourceQuantification.sort};return Bool }

// StringRepresentation: lazy val stringRepresentation = s"$q ${vars.mkString(",")} :: $body"
func (x *Quantification) StringRepresentation() string {
    x.requireOrdinarySourceQuantification()
	return x.stringRepresentation.Get(func() string {
		return fmt.Sprintf("%s %s :: %s", rt.Str(x.q), joinVars(x.vars), rt.Str(x.body))
	})
}

// StringRepresentationWithTriggers: lazy val stringRepresentationWithTriggers
func (x *Quantification) StringRepresentationWithTriggers() string {
    x.requireOrdinarySourceQuantification()
	return x.stringRepresentationWithTriggers.Get(func() string {
		return fmt.Sprintf("%s %s :: %s %s", rt.Str(x.q), joinVars(x.vars), joinTriggers(x.triggers), rt.Str(x.body))
	})
}

// String: override lazy val toString = stringRepresentation
func (x *Quantification) String() string {
    x.requireOrdinarySourceQuantification()
	return x.toString.Get(func() string {
		return x.StringRepresentation()
	})
}

// String2: def toString(withTriggers: Boolean = false)
func (x *Quantification) String2(withTriggers bool) string {
    x.requireOrdinarySourceQuantification()
	if withTriggers {
		return x.StringRepresentationWithTriggers()
	}
	return x.StringRepresentation()
}

func joinVars(vs []*Var) string {
	parts := []string{}
	for _, v := range vs {
		parts = append(parts, rt.Str(v))
	}
	return strings.Join(parts, ",")
}

func joinTriggers(ts []*Trigger) string {
	parts := []string{}
	for _, t := range ts {
		parts = append(parts, rt.Str(t))
	}
	return strings.Join(parts, ",")
}

// Instantiate: def instantiate(terms: Seq[Term]): Term
func (x *Quantification) Instantiate(terms []Term) Term {
    x.requireOrdinarySourceQuantification()
	rt.Assert(len(terms) == len(x.vars), func() string {
		return fmt.Sprintf("Cannot instantiate a quantifier binding %d variables with %d terms", len(x.vars), len(terms))
	})
	vs := []Term{}
	for _, v := range x.vars {
		vs = append(vs, v)
	}
	return Term_Replace2(x.body, vs, terms)
}

// QuantificationObjT: object Quantification extends CondFlyweightTermFactory[(Quantifier, Seq[Var], Term, Seq[Trigger], String, Boolean, Option[Int]), Quantification]
type QuantificationObjT struct {
    sourceModule *sourceSelectedFactoryOwner
    sourceQuantificationModule *sourceQuantificationModuleOwner
    sourceQuantificationNativeAccessed bool
	condFlyweightFactoryBase[quantificationMembers, *Quantification]
}

var QuantificationObj = &QuantificationObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[quantificationMembers, *Quantification]()}

// qidCounter: private val qidCounter = new AtomicInteger()
var quantificationQidCounter atomic.Int64

// triggerGenerator: private val triggerGenerator = new TriggerGenerator()
var quantificationTriggerGenerator = NewTriggerGenerator()

// TransformSeqTerms: def transformSeqTerms(t: Trigger): Seq[Trigger]
func (o *QuantificationObjT) TransformSeqTerms(t *Trigger) []*Trigger {
    o.requireOrdinaryQuantificationModule();t.requireOrdinaryTrigger()
	pre := func(x Term) (Term, bool) {
		if s, ok := x.(*SeqIn); ok {
			return SeqInTriggerObj.Apply(rt.Tuple2[Term, Term]{F1: s.P0(), F2: s.P1()}), true
		}
		return nil, false
	}
	recursive := func(x Term) bool { _, ok := pre(x); return !ok }
	mapped := []Term{}
	for _, p := range t.P() {
		mapped = append(mapped, p.Transform(pre, recursive, rt.EmptyPF[Term, Term]()))
	}
	transformed := TriggerObj.Apply(mapped)
	if !rt.Equal(transformed, t) {
		return []*Trigger{t, transformed}
	}
	return []*Trigger{t}
}

// Apply: CondFlyweightTermFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *QuantificationObjT) Apply(v1 quantificationMembers) *Quantification {
    o.requireOrdinaryQuantificationModule()
    sourceQuantificationNativeInputs(v1.q,v1.vars,v1.body,v1.triggers)
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// Apply2: def apply(q, vars, tBody, triggers) = apply(q, vars, tBody, triggers, s"quant-${qidCounter}")
func (o *QuantificationObjT) Apply2(q Quantifier, vars []*Var, tBody Term, triggers []*Trigger) *Quantification {
    o.requireOrdinaryQuantificationModule()
    sourceQuantificationNativeInputs(q,vars,tBody,triggers)
	return o.Apply3(q, vars, tBody, triggers, fmt.Sprintf("quant-%d", quantificationQidCounter.Add(1)-1))
}

// Apply3: def apply(q, vars, tBody, triggers, name: String) = apply(q, vars, tBody, triggers, name, false)
func (o *QuantificationObjT) Apply3(q Quantifier, vars []*Var, tBody Term, triggers []*Trigger, name string) *Quantification {
    o.requireOrdinaryQuantificationModule()
    sourceQuantificationNativeInputs(q,vars,tBody,triggers)
	return o.Apply5(q, vars, tBody, triggers, name, false)
}

// Apply4: def apply(q, vars, tBody, triggers, name: String, weight: Option[Int]) = apply(..., name, false, weight)
func (o *QuantificationObjT) Apply4(q Quantifier, vars []*Var, tBody Term, triggers []*Trigger, name string, weight rt.Option[int]) *Quantification {
    o.requireOrdinaryQuantificationModule()
    sourceQuantificationNativeInputs(q,vars,tBody,triggers)
	return o.Apply6(q, vars, tBody, triggers, name, false, weight)
}

// Apply5: def apply(q, vars, tBody, triggers, name: String, isGlobal: Boolean) = apply(..., name, isGlobal, None)
func (o *QuantificationObjT) Apply5(q Quantifier, vars []*Var, tBody Term, triggers []*Trigger, name string, isGlobal bool) *Quantification {
    o.requireOrdinaryQuantificationModule()
    sourceQuantificationNativeInputs(q,vars,tBody,triggers)
	return o.Apply6(q, vars, tBody, triggers, name, isGlobal, rt.None[int]())
}

// Apply6: def apply(q, vars, tBody, triggers, name: String, isGlobal: Boolean, weight: Option[Int])
func (o *QuantificationObjT) Apply6(q Quantifier, vars []*Var, tBody Term, triggers []*Trigger, name string, isGlobal bool, weight rt.Option[int]) *Quantification {
    o.requireOrdinaryQuantificationModule()
    sourceQuantificationNativeInputs(q,vars,tBody,triggers)
	var rewrittenTriggers []*Trigger
	if VerifierObj.Config().UseOldAxiomatization().Apply() {
		rewrittenTriggers = triggers
	} else {
		transformed := []*Trigger{}
		for _, t := range triggers {
			transformed = append(transformed, o.TransformSeqTerms(t)...)
		}
		// Only filter out invalid trigger sets in maskHeapMode (where e.g. lookups on
		// interpreted heap terms can appear as candidate triggers); standard Silicon
		// must keep all triggers verbatim.
		if VerifierObj.Config().MaskHeapMode().Apply() {
			filtered := []*Trigger{}
			for _, t := range transformed {
				keep := true
				for _, p := range t.P() {
					if !quantificationTriggerGenerator.IsPossibleTrigger(p) {
						keep = false
						break
					}
				}
				if keep {
					filtered = append(filtered, t)
				}
			}
			rewrittenTriggers = filtered
		} else {
			rewrittenTriggers = transformed
		}
	}
	// assert(vars.nonEmpty, s"Cannot construct quantifier $q with no quantified variable")
	// assert(vars.distinct.length == vars.length, s"Found duplicate vars: $vars")
	// assert(triggers.distinct.length == triggers.length, s"Found duplicate triggers: $triggers")

	// TODO in the source: If we optimise away a quantifier, we cannot, for example, access
	// autoTrigger on the returned object.
	return cfCreate(o.pool, quantificationMembers{q: q, vars: vars, body: tBody, triggers: rewrittenTriggers, name: name, isGlobal: isGlobal, weight: weight}, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args): Quantification
func (o *QuantificationObjT) ActualCreate(args quantificationMembers) *Quantification {
    o.requireOrdinaryQuantificationModule()
    sourceQuantificationNativeInputs(args.q,args.vars,args.body,args.triggers)
	return NewQuantification(args.q, args.vars, args.body, args.triggers, args.name, args.isGlobal, args.weight)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *QuantificationObjT) CreateIfNonExistent(args quantificationMembers) *Quantification {
    o.requireOrdinaryQuantificationModule()
    sourceQuantificationNativeInputs(args.q,args.vars,args.body,args.triggers)
	return cfCreate(o.pool, args, o.ActualCreate)
}

/* Arithmetic expression terms */

// binaryOpString: BinaryOp.toString = s"$p0 $op $p1"
func binaryOpString(p0 Term, op string, p1 Term) string {
	return fmt.Sprintf("%s %s %s", rt.Str(p0), op, rt.Str(p1))
}

// Plus: class Plus(val p0: Term, val p1: Term) extends ArithmeticTerm with ConditionalFlyweightBinaryOp[Plus]
type Plus struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewPlus(p0 Term, p1 Term) *Plus {
	x := &Plus{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*Plus) Is_Term()           {}
func (*Plus) Is_ArithmeticTerm() {}
func (*Plus) Is_BinaryOp()       {}
func (*Plus) Sort() Sort         { return Int }
func (x *Plus) P0() Term         { return x.p0 }
func (x *Plus) P1() Term         { return x.p1 }
func (x *Plus) Op() string       { return "+" }

func (x *Plus) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "+", x.p1)
	})
}

// PlusObjT: object Plus extends CondFlyweightTermFactory[(Term, Term), Plus]
type PlusObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *Plus]
}

var PlusObj = &PlusObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *Plus]()}

// Apply: override def apply(v0: (Term, Term))
func (o *PlusObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	switch {
	case rt.Equal(v0.F2, Predef.Zero()):
		return v0.F1
	case rt.Equal(v0.F1, Predef.Zero()):
		return v0.F2
	}
	if n0, ok := v0.F1.(*IntLiteral); ok {
		if n1, ok := v0.F2.(*IntLiteral); ok {
			return IntLiteralObj.Apply(new(big.Int).Add(n0.N(), n1.N()))
		}
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): Plus
func (*PlusObjT) ActualCreate(args rt.Tuple2[Term, Term]) *Plus { return NewPlus(args.F1, args.F2) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *PlusObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *Plus {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// Minus: class Minus(val p0: Term, val p1: Term) extends ArithmeticTerm with ConditionalFlyweightBinaryOp[Minus]
type Minus struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewMinus(p0 Term, p1 Term) *Minus {
	x := &Minus{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*Minus) Is_Term()           {}
func (*Minus) Is_ArithmeticTerm() {}
func (*Minus) Is_BinaryOp()       {}
func (*Minus) Sort() Sort         { return Int }
func (x *Minus) P0() Term         { return x.p0 }
func (x *Minus) P1() Term         { return x.p1 }
func (x *Minus) Op() string       { return "-" }

func (x *Minus) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "-", x.p1)
	})
}

// MinusObjT: object Minus extends CondFlyweightTermFactory[(Term, Term), Minus]
type MinusObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *Minus]
}

var MinusObj = &MinusObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *Minus]()}

// Apply: override def apply(v1: (Term, Term))
func (o *MinusObjT) Apply(v1 rt.Tuple2[Term, Term]) Term {
	if rt.Equal(v1.F2, Predef.Zero()) {
		return v1.F1
	}
	if n0, ok := v1.F1.(*IntLiteral); ok {
		if n1, ok := v1.F2.(*IntLiteral); ok {
			return IntLiteralObj.Apply(new(big.Int).Sub(n0.N(), n1.N()))
		}
	}
	if rt.Equal(v1.F1, v1.F2) {
		return Predef.Zero()
	}
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): Minus
func (*MinusObjT) ActualCreate(args rt.Tuple2[Term, Term]) *Minus { return NewMinus(args.F1, args.F2) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MinusObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *Minus {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// Times: class Times(val p0: Term, val p1: Term) extends ArithmeticTerm with ConditionalFlyweightBinaryOp[Times]
type Times struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewTimes(p0 Term, p1 Term) *Times {
	x := &Times{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*Times) Is_Term()           {}
func (*Times) Is_ArithmeticTerm() {}
func (*Times) Is_BinaryOp()       {}
func (*Times) Sort() Sort         { return Int }
func (x *Times) P0() Term         { return x.p0 }
func (x *Times) P1() Term         { return x.p1 }
func (x *Times) Op() string       { return "*" }

func (x *Times) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "*", x.p1)
	})
}

// TimesObjT: object Times extends CondFlyweightTermFactory[(Term, Term), Times]
type TimesObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *Times]
}

var TimesObj = &TimesObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *Times]()}

// Apply: override def apply(v0: (Term, Term))
func (o *TimesObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	switch {
	case rt.Equal(v0.F2, Predef.Zero()):
		return Predef.Zero()
	case rt.Equal(v0.F1, Predef.Zero()):
		return Predef.Zero()
	case rt.Equal(v0.F2, Predef.One()):
		return v0.F1
	case rt.Equal(v0.F1, Predef.One()):
		return v0.F2
	}
	if n0, ok := v0.F1.(*IntLiteral); ok {
		if n1, ok := v0.F2.(*IntLiteral); ok {
			return IntLiteralObj.Apply(new(big.Int).Mul(n0.N(), n1.N()))
		}
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): Times
func (*TimesObjT) ActualCreate(args rt.Tuple2[Term, Term]) *Times { return NewTimes(args.F1, args.F2) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *TimesObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *Times {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// Div: class Div(val p0: Term, val p1: Term) extends ArithmeticTerm with ConditionalFlyweightBinaryOp[Div]
type Div struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewDiv(p0 Term, p1 Term) *Div {
	x := &Div{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*Div) Is_Term()           {}
func (*Div) Is_ArithmeticTerm() {}
func (*Div) Is_BinaryOp()       {}
func (*Div) Sort() Sort         { return Int }
func (x *Div) P0() Term         { return x.p0 }
func (x *Div) P1() Term         { return x.p1 }
func (x *Div) Op() string       { return "/" }

func (x *Div) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "/", x.p1)
	})
}

// DivObjT: object Div extends CondFlyweightFactory[(Term, Term), Div, Div]
type DivObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *Div]
}

var DivObj = &DivObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *Div]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *DivObjT) Apply(v1 rt.Tuple2[Term, Term]) *Div { return cfCreate(o.pool, v1, o.ActualCreate) }

// ActualCreate: override def actualCreate(args: (Term, Term)): Div
func (*DivObjT) ActualCreate(args rt.Tuple2[Term, Term]) *Div { return NewDiv(args.F1, args.F2) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *DivObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *Div {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// Mod: class Mod(val p0: Term, val p1: Term) extends ArithmeticTerm with ConditionalFlyweightBinaryOp[Mod]
type Mod struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewMod(p0 Term, p1 Term) *Mod {
	x := &Mod{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*Mod) Is_Term()           {}
func (*Mod) Is_ArithmeticTerm() {}
func (*Mod) Is_BinaryOp()       {}
func (*Mod) Sort() Sort         { return Int }
func (x *Mod) P0() Term         { return x.p0 }
func (x *Mod) P1() Term         { return x.p1 }
func (x *Mod) Op() string       { return "%" }

func (x *Mod) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "%", x.p1)
	})
}

// ModObjT: object Mod extends CondFlyweightFactory[(Term, Term), Mod, Mod]
type ModObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *Mod]
}

var ModObj = &ModObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *Mod]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *ModObjT) Apply(v1 rt.Tuple2[Term, Term]) *Mod { return cfCreate(o.pool, v1, o.ActualCreate) }

// ActualCreate: override def actualCreate(args: (Term, Term)): Mod
func (*ModObjT) ActualCreate(args rt.Tuple2[Term, Term]) *Mod { return NewMod(args.F1, args.F2) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *ModObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *Mod {
	return cfCreate(o.pool, args, o.ActualCreate)
}

/* Boolean expression terms */

// Not: class Not(val p: Term) extends BooleanTerm with ConditionalFlyweightUnaryOp[Not]
type Not struct {
	CondFlyweight
	TermBase
	p Term
}

func NewNot(p Term) *Not {
	rt.Assert(rt.Equal(p.Sort(), Bool), nil)
	x := &Not{p: p}
	x.initCF(x, p)
	x.InitSelf(x)
	return x
}

func (*Not) Is_Term()        {}
func (*Not) Is_BooleanTerm() {}
func (*Not) Is_UnaryOp()     {}
func (*Not) Sort() Sort      { return Bool }
func (x *Not) P() Term       { return x.p }
func (x *Not) Op() string    { return "!" }

// String: override lazy val toString
func (x *Not) String() string {
	return x.toString.Get(func() string {
		if eq, ok := x.p.(*BuiltinEquals); ok {
			return fmt.Sprintf("%s != %s", rt.Str(eq.P0()), rt.Str(eq.P1()))
		}
		return fmt.Sprintf("!(%s)", rt.Str(x.p))
	})
}

// NotObjT: object Not extends CondFlyweightTermFactory[Term, Not]
type NotObjT struct {
	condFlyweightFactoryBase[Term, *Not]
}

var NotObj = &NotObjT{newCondFlyweightFactoryBase[Term, *Not]()}

// Apply: override def apply(e0: Term)
func (o *NotObjT) Apply(e0 Term) Term {
	switch x := e0.(type) {
	case *Not:
		return x.P()
	}
	if e0 == Term(TrueObj) {
		return FalseObj
	}
	if e0 == Term(FalseObj) {
		return TrueObj
	}
	return cfCreate(o.pool, e0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Term): Not
func (*NotObjT) ActualCreate(args Term) *Not { return NewNot(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *NotObjT) CreateIfNonExistent(args Term) *Not {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// Or: class Or private[terms] (val ts: Seq[Term]) extends BooleanTerm with ConditionalFlyweight[Seq[Term], Or]
type Or struct {
	CondFlyweight
	TermBase
	ts []Term
}

func NewOr(ts []Term) *Or {
	rt.Assert(len(ts) > 0, func() string { return "Expected at least one term, but found none" })
	x := &Or{ts: ts}
	x.initCF(x, ts)
	x.InitSelf(x)
	return x
}

func (*Or) Is_Term()        {}
func (*Or) Is_BooleanTerm() {}
func (*Or) Sort() Sort      { return Bool }
func (x *Or) Ts() []Term    { return x.ts }

// String: override lazy val toString = ts.mkString(" || ")
func (x *Or) String() string {
	return x.toString.Get(func() string {
		return joinTerms(x.ts, " || ")
	})
}

// joinTerms: mkString(sep) over terms.
func joinTerms(ts []Term, sep string) string {
	parts := []string{}
	for _, t := range ts {
		parts = append(parts, rt.Str(t))
	}
	return strings.Join(parts, sep)
}

// OrObjT: object Or extends GeneralCondFlyweightFactory[Iterable[Term], Seq[Term], Term, Or]
//
// Note: Or (also And) should be Term* => BooleanTerm, but that would require
//
//	a Boolean(t: Term) wrapper, because e0/e1 may just be a Var.
//	It would be sooooo handy to be able to work with Term[Sort], but
//	that conflicts with using extractor objects to simplify terms,
//	since extractor objects can't be type-parametrised.
type OrObjT struct {
	condFlyweightFactoryBase[[]Term, *Or]
}

var OrObj = &OrObjT{newCondFlyweightFactoryBase[[]Term, *Or]()}

// Apply: def apply(ts: Term*): Term = createOr(ts)
func (o *OrObjT) Apply(ts ...Term) Term { return o.CreateOr(ts) }

// Apply2: def apply(ts: Iterable[Term]): Term = createOr(ts.toSeq)
func (o *OrObjT) Apply2(ts []Term) Term { return o.CreateOr(ts) }

// CreateOr: @inline def createOr(ts: Seq[Term]): Term
func (o *OrObjT) CreateOr(ts []Term) Term {
	flattened := []Term{}
	for _, t := range ts {
		if or, ok := t.(*Or); ok {
			flattened = append(flattened, or.Ts()...)
		} else {
			flattened = append(flattened, t)
		}
	}
	disjuncts := distinctTerms(filterNotTerm(flattened, FalseObj))
	switch {
	case len(disjuncts) == 0:
		return FalseObj
	case len(disjuncts) == 1:
		return disjuncts[0]
	case containsTerm(disjuncts, TrueObj):
		return TrueObj
	default:
		return cfCreate(o.pool, disjuncts, o.ActualCreate)
	}
}

// ActualCreate: override def actualCreate(args: Seq[Term]): Or
func (*OrObjT) ActualCreate(args []Term) *Or { return NewOr(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *OrObjT) CreateIfNonExistent(args []Term) *Or {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// filterNotTerm: ts.filterNot(_ == x) (helper of state_terms.go).
func filterNotTerm(ts []Term, x Term) []Term {
	out := []Term{}
	for _, t := range ts {
		if t != x {
			out = append(out, t)
		}
	}
	return out
}

// containsTerm: ts.contains(x) with Scala equality (helper of state_terms.go).
func containsTerm(ts []Term, x Term) bool {
	for _, t := range ts {
		if rt.Equal(t, x) {
			return true
		}
	}
	return false
}

// distinctTerms: ts.distinct with Scala equality (helper of state_terms.go).
func distinctTerms(ts []Term) []Term { return rt.Distinct(ts) }

// And: class And private[terms](val ts: Seq[Term]) extends BooleanTerm with ConditionalFlyweight[Seq[Term], And]
type And struct {
 sourceAnd *sourceAndOwner
	CondFlyweight
	TermBase
	ts []Term
}

// Note: conjuncts are not asserted to be of sort Bool, because And is also used to group
// arbitrary terms into a single root for trigger search (e.g. `And(invertibles)` in
// QuantifiedChunkSupport.getFreshInverseFunctions). Such terms should never be sent to the prover.
func NewAnd(ts []Term) *And {
    for _,t:=range ts{sourceTermNativeGuard(t)}
	rt.Assert(len(ts) > 0, func() string { return "Expected at least one term, but found none" })
	x := &And{ts: ts}
	x.initCF(x, ts)
	x.InitSelf(x)
	return x
}

func (*And) Is_Term()        {}
func (*And) Is_BooleanTerm() {}
func (x *And) Sort() Sort {if x.sourceAnd!=nil{x.requireSourceAnd();return x.sourceAnd.sort};return Bool}
func (x *And) Ts() []Term {if x.sourceAnd!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source And raw Seq held"})};return x.ts}

// String: override lazy val toString = ts.mkString(" && ")
func (x *And) String() string {
 if x.sourceAnd!=nil{s,k:=sourceAndString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source And String held"})};return s}
	return x.toString.Get(func() string {
		return joinTerms(x.ts, " && ")
	})
}

// AndObjT: object And extends GeneralCondFlyweightFactory[Iterable[Term], Seq[Term], Term, And]
type AndObjT struct {
    sourceModule *sourceSelectedFactoryOwner
	condFlyweightFactoryBase[[]Term, *And]
}

var AndObj = &AndObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[[]Term,*And]()}

// Apply: def apply(ts: Term*): Term = createAnd(ts)
func (o *AndObjT) Apply(ts ...Term) Term { return o.CreateAnd(ts) }

// Apply2: def apply(ts: Iterable[Term]): Term = createAnd(ts.toSeq)
func (o *AndObjT) Apply2(ts []Term) Term { return o.CreateAnd(ts) }

// CreateAnd: @inline def createAnd(ts: Seq[Term]): Term
func (o *AndObjT) CreateAnd(ts []Term) Term {
    sourceSelectedFactoryNativeGuard(o.sourceModule);for _,t:=range ts{sourceTermNativeGuard(t)}
	flattened := []Term{}
	for _, t := range ts {
		if and, ok := t.(*And); ok {
			flattened = append(flattened, and.Ts()...)
		} else {
			flattened = append(flattened, t)
		}
	}
	conjuncts := distinctTerms(filterNotTerm(flattened, TrueObj))
	switch {
	case len(conjuncts) == 0:
		return TrueObj
	case len(conjuncts) == 1:
		return conjuncts[0]
	case containsTerm(conjuncts, FalseObj):
		return FalseObj
	default:
		return cfCreate(o.pool, conjuncts, o.ActualCreate)
	}
}

// ActualCreate: override def actualCreate(args: Seq[Term]): And
func (o *AndObjT) ActualCreate(args []Term) *And {sourceSelectedFactoryNativeGuard(o.sourceModule);for _,t:=range args{sourceTermNativeGuard(t)};return NewAnd(args)}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *AndObjT) CreateIfNonExistent(args []Term) *And {
    sourceSelectedFactoryNativeGuard(o.sourceModule);for _,t:=range args{sourceTermNativeGuard(t)}
	return cfCreate(o.pool, args, o.ActualCreate)
}

// Implies: class Implies(val p0: Term, val p1: Term) extends BooleanTerm with ConditionalFlyweightBinaryOp[Implies]
type Implies struct {
 sourceImplies *sourceImpliesOwner
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewImplies(p0 Term, p1 Term) *Implies {
 sourceTermNativeGuard(p0);sourceTermNativeGuard(p1)
	x := &Implies{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*Implies) Is_Term()        {}
func (*Implies) Is_BooleanTerm() {}
func (*Implies) Is_BinaryOp()    {}
func (x *Implies) Sort() Sort {if x.sourceImplies!=nil{x.requireSourceImplies();return x.sourceImplies.sort};return Bool}
func (x *Implies) P0() Term      { if x.sourceImplies!=nil{x.requireSourceImplies()};return x.p0 }
func (x *Implies) P1() Term      { if x.sourceImplies!=nil{x.requireSourceImplies()};return x.p1 }
func (x *Implies) Op() string    { if x.sourceImplies!=nil{x.requireSourceImplies();return x.sourceImplies.op};return "==>" }

func (x *Implies) String() string {
 if x.sourceImplies!=nil{s,k:=sourceImpliesString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Implies String held"})};return s}
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "==>", x.p1)
	})
}

// ImpliesObjT: object Implies extends CondFlyweightTermFactory[(Term, Term), Implies]
type ImpliesObjT struct {
 sourceModule *sourceSelectedFactoryOwner
 sourceNativeImplies bool
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *Implies]
}

var ImpliesObj = &ImpliesObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *Implies]()}

// Apply: @tailrec override def apply(v0: (Term, Term)): Term
func (o *ImpliesObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
 o.requireOrdinaryImpliesFactory();sourceTermNativeGuard(v0.F1);sourceTermNativeGuard(v0.F2)
	for {
		if v0.F1 == Term(TrueObj) {
			return v0.F2
		}
		if v0.F1 == Term(FalseObj) {
			return TrueObj
		}
		if v0.F2 == Term(TrueObj) {
			return TrueObj
		}
		if imp, ok := v0.F2.(*Implies); ok {
			// Implies(And(e0, e10), e11)
			v0 = rt.Tuple2[Term, Term]{F1: AndObj.Apply(v0.F1, imp.P0()), F2: imp.P1()}
			continue
		}
		if rt.Equal(v0.F1, v0.F2) {
			return TrueObj
		}
		return cfCreate(o.pool, v0, o.ActualCreate)
	}
}

// ActualCreate: override def actualCreate(args: (Term, Term)): Implies
func (o *ImpliesObjT) ActualCreate(args rt.Tuple2[Term, Term]) *Implies {
 o.requireOrdinaryImpliesFactory()
	return NewImplies(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *ImpliesObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *Implies {
 o.requireOrdinaryImpliesFactory();sourceTermNativeGuard(args.F1);sourceTermNativeGuard(args.F2)
	return cfCreate(o.pool, args, o.ActualCreate)
}

// Iff: class Iff(val p0: Term, val p1: Term) extends BooleanTerm with ConditionalFlyweightBinaryOp[Iff]
type Iff struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewIff(p0 Term, p1 Term) *Iff {
	x := &Iff{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*Iff) Is_Term()        {}
func (*Iff) Is_BooleanTerm() {}
func (*Iff) Is_BinaryOp()    {}
func (*Iff) Sort() Sort      { return Bool }
func (x *Iff) P0() Term      { return x.p0 }
func (x *Iff) P1() Term      { return x.p1 }
func (x *Iff) Op() string    { return "<==>" }

func (x *Iff) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "<==>", x.p1)
	})
}

// IffObjT: object Iff extends CondFlyweightTermFactory[(Term, Term), Iff]
type IffObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *Iff]
}

var IffObj = &IffObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *Iff]()}

// Apply: override def apply(v0: (Term, Term))
func (o *IffObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	switch {
	case v0.F1 == Term(TrueObj):
		return v0.F2
	case v0.F2 == Term(TrueObj):
		return v0.F1
	case rt.Equal(v0.F1, v0.F2):
		return TrueObj
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): Iff
func (*IffObjT) ActualCreate(args rt.Tuple2[Term, Term]) *Iff { return NewIff(args.F1, args.F2) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *IffObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *Iff {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// Ite: class Ite private[terms] (val t0, val t1, val t2) extends Term with ConditionalFlyweight[(Term, Term, Term), Ite]
type Ite struct {
	CondFlyweight
	TermBase
	t0   Term
	t1   Term
	t2   Term
	sort Sort
}

func NewIte(t0 Term, t1 Term, t2 Term) *Ite {
	rt.Assert(rt.Equal(t0.Sort(), Bool) && rt.Equal(t1.Sort(), t2.Sort()), func() string {
		return fmt.Sprintf("Ite term Ite(%s, %s, %s) is not well-sorted: %s, %s, %s", rt.Str(t0), rt.Str(t1), rt.Str(t2), rt.Str(t0.Sort()), rt.Str(t1.Sort()), rt.Str(t2.Sort()))
	})
	x := &Ite{t0: t0, t1: t1, t2: t2, sort: t1.Sort()}
	x.initCF(x, rt.Tuple3[Term, Term, Term]{F1: t0, F2: t1, F3: t2})
	x.InitSelf(x)
	return x
}

func (*Ite) Is_Term()     {}
func (x *Ite) Sort() Sort { return x.sort }
func (x *Ite) T0() Term   { return x.t0 }
func (x *Ite) T1() Term   { return x.t1 }
func (x *Ite) T2() Term   { return x.t2 }

// String: override lazy val toString = s"($t0 ? $t1 : $t2)"
func (x *Ite) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("(%s ? %s : %s)", rt.Str(x.t0), rt.Str(x.t1), rt.Str(x.t2))
	})
}

// IteObjT: object Ite extends CondFlyweightTermFactory[(Term, Term, Term), Ite]
type IteObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[Term, Term, Term], *Ite]
}

var IteObj = &IteObjT{newCondFlyweightFactoryBase[rt.Tuple3[Term, Term, Term], *Ite]()}

// Apply: override def apply(v0: (Term, Term, Term))
func (o *IteObjT) Apply(v0 rt.Tuple3[Term, Term, Term]) Term {
	e1, e2 := v0.F2, v0.F3
	switch {
	case rt.Equal(e1, e2):
		return e1
	case v0.F1 == Term(TrueObj):
		return e1
	case v0.F1 == Term(FalseObj):
		return e2
	case v0.F2 == Term(TrueObj) && v0.F3 == Term(FalseObj):
		return v0.F1
	case v0.F2 == Term(FalseObj) && v0.F3 == Term(TrueObj):
		return NotObj.Apply(v0.F1)
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term, Term)): Ite
func (*IteObjT) ActualCreate(args rt.Tuple3[Term, Term, Term]) *Ite {
	return NewIte(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *IteObjT) CreateIfNonExistent(args rt.Tuple3[Term, Term, Term]) *Ite {
	return cfCreate(o.pool, args, o.ActualCreate)
}

/* Comparison expression terms */

// Equals: sealed trait Equals extends ComparisonTerm with BinaryOp[Term] { override val op = "==" }
type Equals interface {
	ComparisonTerm
	Is_Equals()
	P0() Term
	P1() Term
	Op() string
}

// EqualsObjT: object Equals extends ((Term, Term) => BooleanTerm)
type EqualsObjT struct{ _ byte }

var EqualsObj = &EqualsObjT{}

// Apply: def apply(e0: Term, e1: Term)
func (*EqualsObjT) Apply(e0 Term, e1 Term) Term {
    sourceTermNativeGuard(e0);sourceTermNativeGuard(e1)
	rt.Assert(rt.Equal(e0.Sort(), e1.Sort()), func() string {
		return fmt.Sprintf("Expected both operands to be of the same sort, but found %s (%s) and %s (%s).",
			rt.Str(e0.Sort()), rt.Str(e0), rt.Str(e1.Sort()), rt.Str(e1))
	})
	// Note that the syntactic simplifications (first two cases) can interfere with triggering
	// if they eliminate potential trigger terms.
	switch {
	case rt.Equal(e0, e0) && rt.Equal(e1, e0):
		return TrueObj
	}
	if l1, ok := e0.(Literal); ok {
		if l2, ok := e1.(Literal); ok {
			return BooleanLiteralObj.Apply(rt.Equal(l1, l2))
		}
	}
	switch e0.Sort().(type) {
	case *SnapT:
		if sw1, ok := e0.(*SortWrapper); ok {
			if sw2, ok := e1.(*SortWrapper); ok && !rt.Equal(sw1.T().Sort(), sw2.T().Sort()) {
				rt.Assert(false, func() string {
					return fmt.Sprintf("Equality '(Snap) %s == (Snap) %s' is not allowed", rt.Str(e0), rt.Str(e1))
				})
			}
		}
		// The next few cases are nonsensical and might indicate a bug in Silicon.
		// However, they can also arise on infeasible paths (and preventing them
		// would require potentially expensive prover calls), so treating
		// them as errors is unfortunately not an option.
		// case (_: Combine, _: SortWrapper) =>
		//   assert(false, s"Equality '$e0 == (Snap) $e1' is not allowed")
		// case (_: SortWrapper, _: Combine) =>
		//   assert(false, s"Equality '(Snap) $e0 == $e1' is not allowed")
		// case (Unit, _: Combine) | (_: Combine, Unit) =>
		//   assert(false, s"Equality '$e0 == $e1' is not allowed")
		return BuiltinEqualsObj.Apply(rt.Tuple2[Term, Term]{F1: e0, F2: e1})
	case *Seq, *Set, *Multiset, *Map:
		return CustomEqualsObj.Apply(rt.Tuple2[Term, Term]{F1: e0, F2: e1})
	default:
		return BuiltinEqualsObj.Apply(rt.Tuple2[Term, Term]{F1: e0, F2: e1})
	}
}

// Unapply: def unapply(e: Equals) = Some((e.p0, e.p1))
func (*EqualsObjT) Unapply(e Equals) rt.Option[rt.Tuple2[Term, Term]] {
    sourceTermNativeGuard(e)
	return rt.Some(rt.Tuple2[Term, Term]{F1: e.P0(), F2: e.P1()})
}

// BuiltinEquals: class BuiltinEquals private[terms] (val p0: Term, val p1: Term) extends ConditionalFlyweightBinaryOp[BuiltinEquals] with Equals
// Represents built-in equality, e.g., '=' in SMT-LIB.
type BuiltinEquals struct {
    sourceBuiltinEquals *sourceBuiltinEqualsOwner
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewBuiltinEquals(p0 Term, p1 Term) *BuiltinEquals {
    sourceTermNativeGuard(p0);sourceTermNativeGuard(p1)
	x := &BuiltinEquals{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*BuiltinEquals) Is_Term()           {}
func (*BuiltinEquals) Is_BooleanTerm()    {}
func (*BuiltinEquals) Is_ComparisonTerm() {}
func (*BuiltinEquals) Is_Equals()         {}
func (*BuiltinEquals) Is_BinaryOp()       {}
func (x *BuiltinEquals) Sort() Sort { if x.sourceBuiltinEquals!=nil{x.requireSourceBuiltinEquals();return x.sourceBuiltinEquals.sort};return Bool }
func (x *BuiltinEquals) P0() Term { if x.sourceBuiltinEquals!=nil{x.requireSourceBuiltinEquals()};return x.p0 }
func (x *BuiltinEquals) P1() Term { if x.sourceBuiltinEquals!=nil{x.requireSourceBuiltinEquals()};return x.p1 }
func (x *BuiltinEquals) Op() string       { return "==" }

func (x *BuiltinEquals) String() string {
    if x.sourceBuiltinEquals!=nil{s,k:=sourceBuiltinEqualsString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source BuiltinEquals String held"})};return s}
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "==", x.p1)
	})
}

// BuiltinEqualsObjT: object BuiltinEquals extends CondFlyweightFactory[(Term, Term), BooleanTerm, BuiltinEquals]
type BuiltinEqualsObjT struct {
    sourceModule *sourceSelectedFactoryOwner
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *BuiltinEquals]
}

var BuiltinEqualsObj = &BuiltinEqualsObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *BuiltinEquals]()}

// Apply: override def apply(v0: (Term, Term))
func (o *BuiltinEqualsObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
    sourceSelectedFactoryNativeGuard(o.sourceModule);sourceTermNativeGuard(v0.F1);sourceTermNativeGuard(v0.F2)
	if v1, ok := v0.F1.(*Var); ok {
		if v2, ok := v0.F2.(*Var); ok && rt.Equal(v1, v2) {
			return TrueObj
		}
	}
	if p0, ok := v0.F1.(PermLiteral); ok {
		if p1, ok := v0.F2.(PermLiteral); ok {
			// NOTE: The != case is only justified because permission literals are stored in a normal form
			// such that two literals are semantically equivalent iff they are syntactically equivalent.
			return BooleanLiteralObj.Apply(rt.Equal(p0.Literal(), p1.Literal()))
		}
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): BuiltinEquals
func (o *BuiltinEqualsObjT) ActualCreate(args rt.Tuple2[Term, Term]) *BuiltinEquals {
    sourceSelectedFactoryNativeGuard(o.sourceModule)
	return NewBuiltinEquals(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *BuiltinEqualsObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *BuiltinEquals {
    sourceSelectedFactoryNativeGuard(o.sourceModule);sourceTermNativeGuard(args.F1);sourceTermNativeGuard(args.F2)
	return cfCreate(o.pool, args, o.ActualCreate)
}

// CustomEquals: class CustomEquals private[terms] (val p0: Term, val p1: Term) extends ConditionalFlyweightBinaryOp[CustomEquals] with Equals
// Custom equality that (potentially) needs to be axiomatised.
type CustomEquals struct {
    sourceCustomEquals *sourceCustomEqualsOwner
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewCustomEquals(p0 Term, p1 Term) *CustomEquals {
    sourceTermNativeGuard(p0);sourceTermNativeGuard(p1)
	x := &CustomEquals{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*CustomEquals) Is_Term()           {}
func (*CustomEquals) Is_BooleanTerm()    {}
func (*CustomEquals) Is_ComparisonTerm() {}
func (*CustomEquals) Is_Equals()         {}
func (*CustomEquals) Is_BinaryOp()       {}
func (x *CustomEquals) Sort() Sort {if x.sourceCustomEquals!=nil{x.requireSourceCustomEquals();return x.sourceCustomEquals.sort};return Bool}
func (x *CustomEquals) P0() Term {if x.sourceCustomEquals!=nil{x.requireSourceCustomEquals()};return x.p0}
func (x *CustomEquals) P1() Term {if x.sourceCustomEquals!=nil{x.requireSourceCustomEquals()};return x.p1}
func (x *CustomEquals) Op() string       { return "===" }

func (x *CustomEquals) String() string {
    if x.sourceCustomEquals!=nil{s,k:=sourceCustomEqualsString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source CustomEquals String held"})};return s}
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "===", x.p1)
	})
}

// CustomEqualsObjT: object CustomEquals extends CondFlyweightFactory[(Term, Term), BooleanTerm, CustomEquals]
type CustomEqualsObjT struct {
    sourceModule *sourceSelectedFactoryOwner
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *CustomEquals]
}

var CustomEqualsObj = &CustomEqualsObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *CustomEquals]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *CustomEqualsObjT) Apply(v1 rt.Tuple2[Term, Term]) Term {
    sourceSelectedFactoryNativeGuard(o.sourceModule);sourceTermNativeGuard(v1.F1);sourceTermNativeGuard(v1.F2)
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): CustomEquals
func (o *CustomEqualsObjT) ActualCreate(args rt.Tuple2[Term, Term]) *CustomEquals {
    sourceSelectedFactoryNativeGuard(o.sourceModule)
	return NewCustomEquals(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *CustomEqualsObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *CustomEquals {
    sourceSelectedFactoryNativeGuard(o.sourceModule);sourceTermNativeGuard(args.F1);sourceTermNativeGuard(args.F2)
	return cfCreate(o.pool, args, o.ActualCreate)
}

// Less: class Less private[terms] (val p0: Term, val p1: Term) extends ComparisonTerm with ConditionalFlyweightBinaryOp[Less]
type Less struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewLess(p0 Term, p1 Term) *Less {
	rt.Assert(rt.Equal(p0.Sort(), p1.Sort()), func() string {
		return fmt.Sprintf("Expected both operands to be of the same sort, but found %s (%s) and %s (%s).",
			rt.Str(p0.Sort()), rt.Str(p0), rt.Str(p1.Sort()), rt.Str(p1))
	})
	x := &Less{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*Less) Is_Term()           {}
func (*Less) Is_BooleanTerm()    {}
func (*Less) Is_ComparisonTerm() {}
func (*Less) Is_BinaryOp()       {}
func (*Less) Sort() Sort         { return Bool }
func (x *Less) P0() Term         { return x.p0 }
func (x *Less) P1() Term         { return x.p1 }
func (x *Less) Op() string       { return "<" }

func (x *Less) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "<", x.p1)
	})
}

// LessObjT: object Less extends CondFlyweightTermFactory[(Term, Term), Less]
type LessObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *Less]
}

var LessObj = &LessObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *Less]()}

// Apply: override def apply(v0: (Term, Term))
func (o *LessObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	if n0, ok := v0.F1.(*IntLiteral); ok {
		if n1, ok := v0.F2.(*IntLiteral); ok {
			return BooleanLiteralObj.Apply(n0.N().Cmp(n1.N()) < 0)
		}
	}
	if pl0, ok := v0.F1.(PermLiteral); ok {
		if pl1, ok := v0.F2.(PermLiteral); ok {
			return BooleanLiteralObj.Apply(pl0.Literal().Lt(pl1.Literal()))
		}
	}
	if rt.Equal(v0.F1, v0.F2) {
		return FalseObj
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): Less
func (*LessObjT) ActualCreate(args rt.Tuple2[Term, Term]) *Less { return NewLess(args.F1, args.F2) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *LessObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *Less {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// AtMost: class AtMost private[terms] (val p0: Term, val p1: Term) extends ComparisonTerm with ConditionalFlyweightBinaryOp[AtMost]
type AtMost struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewAtMost(p0 Term, p1 Term) *AtMost {
	rt.Assert(rt.Equal(p0.Sort(), p1.Sort()), func() string {
		return fmt.Sprintf("Expected both operands to be of the same sort, but found %s (%s) and %s (%s).",
			rt.Str(p0.Sort()), rt.Str(p0), rt.Str(p1.Sort()), rt.Str(p1))
	})
	x := &AtMost{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*AtMost) Is_Term()           {}
func (*AtMost) Is_BooleanTerm()    {}
func (*AtMost) Is_ComparisonTerm() {}
func (*AtMost) Is_BinaryOp()       {}
func (*AtMost) Sort() Sort         { return Bool }
func (x *AtMost) P0() Term         { return x.p0 }
func (x *AtMost) P1() Term         { return x.p1 }
func (x *AtMost) Op() string       { return "<=" }

func (x *AtMost) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "<=", x.p1)
	})
}

// AtMostObjT: object AtMost extends CondFlyweightTermFactory[(Term, Term), AtMost]
type AtMostObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *AtMost]
}

var AtMostObj = &AtMostObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *AtMost]()}

// Apply: override def apply(v0: (Term, Term))
func (o *AtMostObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	if n0, ok := v0.F1.(*IntLiteral); ok {
		if n1, ok := v0.F2.(*IntLiteral); ok {
			return BooleanLiteralObj.Apply(n0.N().Cmp(n1.N()) <= 0)
		}
	}
	if pl0, ok := v0.F1.(PermLiteral); ok {
		if pl1, ok := v0.F2.(PermLiteral); ok {
			return BooleanLiteralObj.Apply(pl0.Literal().Le(pl1.Literal()))
		}
	}
	if rt.Equal(v0.F1, v0.F2) {
		return TrueObj
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): AtMost
func (*AtMostObjT) ActualCreate(args rt.Tuple2[Term, Term]) *AtMost {
	return NewAtMost(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *AtMostObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *AtMost {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// Greater: class Greater private[terms] (val p0: Term, val p1: Term) extends ComparisonTerm with ConditionalFlyweightBinaryOp[Greater]
type Greater struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewGreater(p0 Term, p1 Term) *Greater {
	rt.Assert(rt.Equal(p0.Sort(), p1.Sort()), func() string {
		return fmt.Sprintf("Expected both operands to be of the same sort, but found %s (%s) and %s (%s).",
			rt.Str(p0.Sort()), rt.Str(p0), rt.Str(p1.Sort()), rt.Str(p1))
	})
	x := &Greater{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*Greater) Is_Term()           {}
func (*Greater) Is_BooleanTerm()    {}
func (*Greater) Is_ComparisonTerm() {}
func (*Greater) Is_BinaryOp()       {}
func (*Greater) Sort() Sort         { return Bool }
func (x *Greater) P0() Term         { return x.p0 }
func (x *Greater) P1() Term         { return x.p1 }
func (x *Greater) Op() string       { return ">" }

func (x *Greater) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, ">", x.p1)
	})
}

// GreaterObjT: object Greater extends CondFlyweightTermFactory[(Term, Term), Greater]
type GreaterObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *Greater]
}

var GreaterObj = &GreaterObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *Greater]()}

// Apply: override def apply(v0: (Term, Term))
func (o *GreaterObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	if n0, ok := v0.F1.(*IntLiteral); ok {
		if n1, ok := v0.F2.(*IntLiteral); ok {
			return BooleanLiteralObj.Apply(n0.N().Cmp(n1.N()) > 0)
		}
	}
	if pl0, ok := v0.F1.(PermLiteral); ok {
		if pl1, ok := v0.F2.(PermLiteral); ok {
			return BooleanLiteralObj.Apply(pl0.Literal().Gt(pl1.Literal()))
		}
	}
	if rt.Equal(v0.F1, v0.F2) {
		return FalseObj
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): Greater
func (*GreaterObjT) ActualCreate(args rt.Tuple2[Term, Term]) *Greater {
	return NewGreater(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *GreaterObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *Greater {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// AtLeast: class AtLeast private[terms] (val p0: Term, val p1: Term) extends ComparisonTerm with ConditionalFlyweightBinaryOp[AtLeast]
type AtLeast struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewAtLeast(p0 Term, p1 Term) *AtLeast {
	rt.Assert(rt.Equal(p0.Sort(), p1.Sort()), func() string {
		return fmt.Sprintf("Expected both operands to be of the same sort, but found %s (%s) and %s (%s).",
			rt.Str(p0.Sort()), rt.Str(p0), rt.Str(p1.Sort()), rt.Str(p1))
	})
	x := &AtLeast{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*AtLeast) Is_Term()           {}
func (*AtLeast) Is_BooleanTerm()    {}
func (*AtLeast) Is_ComparisonTerm() {}
func (*AtLeast) Is_BinaryOp()       {}
func (*AtLeast) Sort() Sort         { return Bool }
func (x *AtLeast) P0() Term         { return x.p0 }
func (x *AtLeast) P1() Term         { return x.p1 }
func (x *AtLeast) Op() string       { return ">=" }

func (x *AtLeast) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, ">=", x.p1)
	})
}

// AtLeastObjT: object AtLeast extends CondFlyweightTermFactory[(Term, Term), AtLeast]
type AtLeastObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *AtLeast]
}

var AtLeastObj = &AtLeastObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *AtLeast]()}

// Apply: override def apply(v0: (Term, Term))
func (o *AtLeastObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	if n0, ok := v0.F1.(*IntLiteral); ok {
		if n1, ok := v0.F2.(*IntLiteral); ok {
			return BooleanLiteralObj.Apply(n0.N().Cmp(n1.N()) >= 0)
		}
	}
	if pl0, ok := v0.F1.(PermLiteral); ok {
		if pl1, ok := v0.F2.(PermLiteral); ok {
			return BooleanLiteralObj.Apply(pl0.Literal().Ge(pl1.Literal()))
		}
	}
	if rt.Equal(v0.F1, v0.F2) {
		return TrueObj
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): AtLeast
func (*AtLeastObjT) ActualCreate(args rt.Tuple2[Term, Term]) *AtLeast {
	return NewAtLeast(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *AtLeastObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *AtLeast {
	return cfCreate(o.pool, args, o.ActualCreate)
}

/*
 * Permissions
 */

// Permissions: sealed trait Permissions extends Term { val sort = sorts.Perm }
type Permissions interface {
	Term
	Is_Permissions()
}

// PermLiteral: sealed abstract class PermLiteral(val literal: Rational) extends Permissions
type PermLiteral interface {
	Permissions
	Is_PermLiteral()
	Literal() *silver.Common_Rational
}

// permLiteralBase holds the constructor parameter of PermLiteral.
type permLiteralBase struct {
	literal *silver.Common_Rational
 sourcePerm *sourcePermissionLiteralOwner
 sourceNativePerm bool
}

func (*permLiteralBase) Is_PermLiteral()                    {}
func (b *permLiteralBase) Literal() *silver.Common_Rational {if b.sourcePerm!=nil{if b.sourcePerm.base!=b||!sourcePermissionLiteralKnown(b.sourcePerm.self){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source permission Literal owner"})};return b.sourcePerm.literal};b.sourceNativePerm=true;return b.literal}

// NoPermT: case object NoPerm extends PermLiteral(Rational.zero)
type NoPermT struct {
	TermBase
	permLiteralBase
}

var NoPerm = newNoPerm()

func newNoPerm() *NoPermT {
	x := &NoPermT{permLiteralBase: permLiteralBase{literal:silver.Common_RationalObj.Zero()}}
	x.InitSelf(x)
	return x
}

func (*NoPermT) Is_Node()               {}
func (*NoPermT) Is_Term()               {}
func (*NoPermT) Is_Permissions()        {}
func (x *NoPermT) Sort() Sort {if x.sourcePerm!=nil{if !sourcePermissionLiteralKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source permission sort owner"})};return x.sourcePerm.sort};x.sourceNativePerm=true;return Perm}
func (x *NoPermT) String() string {if x.sourcePerm!=nil{s,k:=sourcePermissionLiteralString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source permission String owner"})};return s};x.sourceNativePerm=true;return "Z"}
func (*NoPermT) ProductPrefix() string  { return "NoPerm" }
func (x *NoPermT) ProductElements() []any {sourcePermissionLiteralNativeGuard(&x.permLiteralBase);return nil}

// FullPermT: case object FullPerm extends PermLiteral(Rational.one)
type FullPermT struct {
	TermBase
	permLiteralBase
}

var FullPerm = newFullPerm()

func newFullPerm() *FullPermT {
	x := &FullPermT{permLiteralBase: permLiteralBase{literal:silver.Common_RationalObj.One()}}
	x.InitSelf(x)
	return x
}

func (*FullPermT) Is_Node()               {}
func (*FullPermT) Is_Term()               {}
func (*FullPermT) Is_Permissions()        {}
func (x *FullPermT) Sort() Sort {if x.sourcePerm!=nil{if !sourcePermissionLiteralKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source permission sort owner"})};return x.sourcePerm.sort};x.sourceNativePerm=true;return Perm}
func (x *FullPermT) String() string {if x.sourcePerm!=nil{s,k:=sourcePermissionLiteralString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source permission String owner"})};return s};x.sourceNativePerm=true;return "W"}
func (*FullPermT) ProductPrefix() string  { return "FullPerm" }
func (x *FullPermT) ProductElements() []any {sourcePermissionLiteralNativeGuard(&x.permLiteralBase);return nil}

// FractionPermLiteral: class FractionPermLiteral private[terms] (r: Rational) extends PermLiteral(r) with ConditionalFlyweight[Rational, FractionPermLiteral]
type FractionPermLiteral struct {
	CondFlyweight
	TermBase
	permLiteralBase
}

func NewFractionPermLiteral(r *silver.Common_Rational) *FractionPermLiteral {
 if silver.ScopedSourceRationalMarked(r){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Rational native FractionPermLiteral held"})}
	x := &FractionPermLiteral{permLiteralBase: permLiteralBase{literal:r}}
	x.initCF(x, r)
	x.InitSelf(x)
	return x
}

func (*FractionPermLiteral) Is_Term()        {}
func (*FractionPermLiteral) Is_Permissions() {}
func (*FractionPermLiteral) Sort() Sort      { return Perm }

// String: override lazy val toString = literal.toString
func (x *FractionPermLiteral) String() string {
	return x.toString.Get(func() string {
		return rt.Str(x.literal)
	})
}

// FractionPermLiteralObjT: object FractionPermLiteral extends CondFlyweightFactory[Rational, Permissions, FractionPermLiteral]
type FractionPermLiteralObjT struct {
	condFlyweightFactoryBase[*silver.Common_Rational, *FractionPermLiteral]
}

var FractionPermLiteralObj = &FractionPermLiteralObjT{newCondFlyweightFactoryBase[*silver.Common_Rational, *FractionPermLiteral]()}

// Apply: override def apply(r: Rational) = r match {...}
func (o *FractionPermLiteralObjT) Apply(r *silver.Common_Rational) Permissions {
 if silver.ScopedSourceRationalMarked(r){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Rational native FractionPermLiteral held"})}
	if r.Numerator().Sign() == 0 {
 sourceTermNativeGuard(NoPerm);return NoPerm
	}
	if r.Numerator().Cmp(r.Denominator()) == 0 {
 sourceTermNativeGuard(FullPerm);return FullPerm
	}
	return cfCreate(o.pool, r, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Rational): FractionPermLiteral
func (*FractionPermLiteralObjT) ActualCreate(args *silver.Common_Rational) *FractionPermLiteral {
	return NewFractionPermLiteral(args)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *FractionPermLiteralObjT) CreateIfNonExistent(args *silver.Common_Rational) *FractionPermLiteral {
 if silver.ScopedSourceRationalMarked(args){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Rational native FractionPermLiteral held"})}
	return cfCreate(o.pool, args, o.ActualCreate)
}

// FractionPerm: class FractionPerm private[terms] (val n: Term, val d: Term) extends Permissions with ConditionalFlyweight[(Term, Term), FractionPerm]
type FractionPerm struct {
	CondFlyweight
	TermBase
	n Term
	d Term
}

func NewFractionPerm(n Term, d Term) *FractionPerm {
	x := &FractionPerm{n: n, d: d}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: n, F2: d})
	x.InitSelf(x)
	return x
}

func (*FractionPerm) Is_Term()        {}
func (*FractionPerm) Is_Permissions() {}
func (*FractionPerm) Sort() Sort      { return Perm }
func (x *FractionPerm) N() Term       { return x.n }
func (x *FractionPerm) D() Term       { return x.d }

// String: override lazy val toString = s"$n/$d"
func (x *FractionPerm) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("%s/%s", rt.Str(x.n), rt.Str(x.d))
	})
}

// FractionPermObjT: object FractionPerm extends CondFlyweightFactory[(Term, Term), Permissions, FractionPerm]
type FractionPermObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *FractionPerm]
}

var FractionPermObj = &FractionPermObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *FractionPerm]()}

// Apply: override def apply(v: (Term, Term))
func (o *FractionPermObjT) Apply(v rt.Tuple2[Term, Term]) Permissions {
	if i1, ok := v.F1.(*IntLiteral); ok {
		if i2, ok := v.F2.(*IntLiteral); ok && i2.N().Sign() != 0 {
			return FractionPermLiteralObj.Apply(silver.Common_RationalObj.Apply(i1.N(), i2.N()))
		}
	}
	return cfCreate(o.pool, v, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): FractionPerm
func (*FractionPermObjT) ActualCreate(args rt.Tuple2[Term, Term]) *FractionPerm {
	return NewFractionPerm(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *FractionPermObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *FractionPerm {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// IsValidPermVal: class IsValidPermVal private[terms] (val t: Term) extends BooleanTerm with ConditionalFlyweight[Term, IsValidPermVal]
type IsValidPermVal struct {
	CondFlyweight
	TermBase
	t Term
}

func NewIsValidPermVal(t Term) *IsValidPermVal {
	x := &IsValidPermVal{t: t}
	x.initCF(x, t)
	x.InitSelf(x)
	return x
}

func (*IsValidPermVal) Is_Term()        {}
func (*IsValidPermVal) Is_BooleanTerm() {}
func (*IsValidPermVal) Sort() Sort      { return Bool }
func (x *IsValidPermVal) T() Term       { return x.t }

// String: override lazy val toString = s"PVal($t)"
func (x *IsValidPermVal) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("PVal(%s)", rt.Str(x.t))
	})
}

// IsValidPermValObjT: object IsValidPermVal extends CondFlyweightTermFactory[Term, IsValidPermVal]
type IsValidPermValObjT struct {
	condFlyweightFactoryBase[Term, *IsValidPermVal]
}

var IsValidPermValObj = &IsValidPermValObjT{newCondFlyweightFactoryBase[Term, *IsValidPermVal]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *IsValidPermValObjT) Apply(v1 Term) *IsValidPermVal {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Term): IsValidPermVal
func (*IsValidPermValObjT) ActualCreate(args Term) *IsValidPermVal { return NewIsValidPermVal(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *IsValidPermValObjT) CreateIfNonExistent(args Term) *IsValidPermVal {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// IsReadPermVar: class IsReadPermVar private[terms] (val v: Var) extends BooleanTerm with ConditionalFlyweight[Var, IsReadPermVar]
type IsReadPermVar struct {
	CondFlyweight
	TermBase
	v *Var
}

func NewIsReadPermVar(v *Var) *IsReadPermVar {
	x := &IsReadPermVar{v: v}
	x.initCF(x, v)
	x.InitSelf(x)
	return x
}

func (*IsReadPermVar) Is_Term()        {}
func (*IsReadPermVar) Is_BooleanTerm() {}
func (*IsReadPermVar) Sort() Sort      { return Bool }
func (x *IsReadPermVar) V() *Var       { return x.v }

// String: override lazy val toString = s"RdVar($v)"
func (x *IsReadPermVar) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("RdVar(%s)", rt.Str(x.v))
	})
}

// IsReadPermVarObjT: object IsReadPermVar extends CondFlyweightTermFactory[Var, IsReadPermVar]
type IsReadPermVarObjT struct {
	condFlyweightFactoryBase[*Var, *IsReadPermVar]
}

var IsReadPermVarObj = &IsReadPermVarObjT{newCondFlyweightFactoryBase[*Var, *IsReadPermVar]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *IsReadPermVarObjT) Apply(v1 *Var) *IsReadPermVar {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Var): IsReadPermVar
func (*IsReadPermVarObjT) ActualCreate(args *Var) *IsReadPermVar { return NewIsReadPermVar(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *IsReadPermVarObjT) CreateIfNonExistent(args *Var) *IsReadPermVar {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// PermTimes: class PermTimes private[terms] (val p0: Term, val p1: Term) extends Permissions with ConditionalFlyweightBinaryOp[PermTimes]
type PermTimes struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewPermTimes(p0 Term, p1 Term) *PermTimes {
	x := &PermTimes{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*PermTimes) Is_Term()        {}
func (*PermTimes) Is_Permissions() {}
func (*PermTimes) Is_BinaryOp()    {}
func (*PermTimes) Sort() Sort      { return Perm }
func (x *PermTimes) P0() Term      { return x.p0 }
func (x *PermTimes) P1() Term      { return x.p1 }
func (x *PermTimes) Op() string    { return "*" }

func (x *PermTimes) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "*", x.p1)
	})
}

// WildcardSimplifyingPermTimes: object WildcardSimplifyingPermTimes extends ((Term, Term) => Term)
type WildcardSimplifyingPermTimesT struct{ _ byte }

var WildcardSimplifyingPermTimes = &WildcardSimplifyingPermTimesT{}

// Apply: override def apply(t0: Term, t1: Term): Term
func (w *WildcardSimplifyingPermTimesT) Apply(t0 Term, t1 Term) Term {
	if v1, ok := t0.(*Var); ok {
		if v2, ok := t1.(*Var); ok && v1.IsWildcard() && v2.IsWildcard() {
			if v1.Id().Name() > v2.Id().Name() {
				return v1
			}
			return v2
		}
	}
	if v1, ok := t0.(*Var); ok {
		if pl, ok := t1.(PermLiteral); ok && v1.IsWildcard() && pl.Literal().Gt(silver.Common_RationalObj.Zero()) {
			return v1
		}
	}
	if pl, ok := t0.(PermLiteral); ok {
		if v2, ok := t1.(*Var); ok && v2.IsWildcard() && pl.Literal().Gt(silver.Common_RationalObj.Zero()) {
			return v2
		}
	}
	if ite, ok := t0.(*Ite); ok {
		return IteObj.Apply(rt.Tuple3[Term, Term, Term]{F1: ite.t0, F2: w.Apply(ite.t1, t1), F3: w.Apply(ite.t2, t1)})
	}
	if pp, ok := t0.(*PermPlus); ok {
		return PermPlusObj.Apply(rt.T2[Term, Term](w.Apply(pp.P0(), t1), w.Apply(pp.P1(), t1)))
	}
	if pp, ok := t1.(*PermPlus); ok {
		return PermPlusObj.Apply(rt.T2[Term, Term](w.Apply(t0, pp.P0()), w.Apply(t0, pp.P1())))
	}
	if pm, ok := t0.(*PermMinus); ok {
		return PermMinusObj.Apply(rt.T2[Term, Term](w.Apply(pm.P0(), t1), w.Apply(pm.P1(), t1)))
	}
	if pm, ok := t1.(*PermMinus); ok {
		return PermMinusObj.Apply(rt.T2[Term, Term](w.Apply(t0, pm.P0()), w.Apply(t0, pm.P1())))
	}
	if ite, ok := t1.(*Ite); ok {
		return IteObj.Apply(rt.Tuple3[Term, Term, Term]{F1: ite.t0, F2: w.Apply(t0, ite.t1), F3: w.Apply(t0, ite.t2)})
	}
	return PermTimesObj.Apply2(t0, t1)
}

// PermTimesObjT: object PermTimes extends CondFlyweightTermFactory[(Term, Term), PermTimes]
type PermTimesObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *PermTimes]
}

var PermTimesObj = &PermTimesObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *PermTimes]()}

// Apply: override def apply(v0: (Term, Term))
func (o *PermTimesObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	t0, t1 := v0.F1, v0.F2
	if t0 == Term(FullPerm) {
		return t1
	}
	if t1 == Term(FullPerm) {
		return t0
	}
	if t0 == Term(NoPerm) {
		return NoPerm
	}
	if t1 == Term(NoPerm) {
		return NoPerm
	}
	if p0, ok := t0.(PermLiteral); ok {
		if p1, ok := t1.(PermLiteral); ok {
			return FractionPermLiteralObj.Apply(p0.Literal().Times(p1.Literal()))
		}
	}
	if ite, ok := t0.(*Ite); ok {
		return IteObj.Apply(rt.Tuple3[Term, Term, Term]{F1: ite.t0, F2: PermTimesObj.Apply2(ite.t1, t1), F3: PermTimesObj.Apply2(ite.t2, t1)})
	}
	if pp, ok := t0.(*PermPlus); ok {
		return PermPlusObj.Apply(rt.T2[Term, Term](PermTimesObj.Apply2(pp.P0(), t1), PermTimesObj.Apply2(pp.P1(), t1)))
	}
	if pp, ok := t1.(*PermPlus); ok {
		return PermPlusObj.Apply(rt.T2[Term, Term](PermTimesObj.Apply2(t0, pp.P0()), PermTimesObj.Apply2(t0, pp.P1())))
	}
	if pm, ok := t0.(*PermMinus); ok {
		return PermMinusObj.Apply(rt.T2[Term, Term](PermTimesObj.Apply2(pm.P0(), t1), PermTimesObj.Apply2(pm.P1(), t1)))
	}
	if pm, ok := t1.(*PermMinus); ok {
		return PermMinusObj.Apply(rt.T2[Term, Term](PermTimesObj.Apply2(t0, pm.P0()), PermTimesObj.Apply2(t0, pm.P1())))
	}
	if ite, ok := t1.(*Ite); ok {
		return IteObj.Apply(rt.Tuple3[Term, Term, Term]{F1: ite.t0, F2: PermTimesObj.Apply2(t0, ite.t1), F3: PermTimesObj.Apply2(t0, ite.t2)})
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): PermTimes
func (*PermTimesObjT) ActualCreate(args rt.Tuple2[Term, Term]) *PermTimes {
	return NewPermTimes(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *PermTimesObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *PermTimes {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// Apply2: PermTimes(t0, t1) as used inside the Scala cases (same object apply).
func (o *PermTimesObjT) Apply2(t0 Term, t1 Term) Term {
	return o.Apply(rt.Tuple2[Term, Term]{F1: t0, F2: t1})
}

// IntPermTimes: class IntPermTimes private[terms] (val p0: Term, val p1: Term) extends ConditionalFlyweightBinaryOp[IntPermTimes] with Permissions with BinaryOp[Term]
type IntPermTimes struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewIntPermTimes(p0 Term, p1 Term) *IntPermTimes {
	x := &IntPermTimes{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*IntPermTimes) Is_Term()        {}
func (*IntPermTimes) Is_Permissions() {}
func (*IntPermTimes) Is_BinaryOp()    {}
func (*IntPermTimes) Sort() Sort      { return Perm }
func (x *IntPermTimes) P0() Term      { return x.p0 }
func (x *IntPermTimes) P1() Term      { return x.p1 }
func (x *IntPermTimes) Op() string    { return "*" }

func (x *IntPermTimes) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "*", x.p1)
	})
}

// IntPermTimesObjT: object IntPermTimes extends CondFlyweightTermFactory[(Term, Term), IntPermTimes]
type IntPermTimesObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *IntPermTimes]
}

var IntPermTimesObj = &IntPermTimesObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *IntPermTimes]()}

// Apply: override def apply(v0: (Term, Term))
func (o *IntPermTimesObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	if rt.Equal(v0.F1, Predef.Zero()) {
		return NoPerm
	}
	if rt.Equal(v0.F1, Predef.One()) {
		return v0.F2
	}
	if v0.F2 == Term(NoPerm) {
		return NoPerm
	}
	if i, ok := v0.F1.(*IntLiteral); ok {
		if p, ok := v0.F2.(PermLiteral); ok {
			return FractionPermLiteralObj.Apply(silver.Common_RationalObj.Apply(i.N(), big.NewInt(1)).Times(p.Literal()))
		}
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): IntPermTimes
func (*IntPermTimesObjT) ActualCreate(args rt.Tuple2[Term, Term]) *IntPermTimes {
	return NewIntPermTimes(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *IntPermTimesObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *IntPermTimes {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// PermIntDiv: class PermIntDiv private[terms] (val p0: Term, val p1: Term) extends ConditionalFlyweightBinaryOp[PermIntDiv] with Permissions with BinaryOp[Term]
type PermIntDiv struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewPermIntDiv(p0 Term, p1 Term) *PermIntDiv {
	x := &PermIntDiv{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	Utils.AssertSort(p1, func() string { return "Second term" }, Int)
	x.InitSelf(x)
	return x
}

func (*PermIntDiv) Is_Term()        {}
func (*PermIntDiv) Is_Permissions() {}
func (*PermIntDiv) Is_BinaryOp()    {}
func (*PermIntDiv) Sort() Sort      { return Perm }
func (x *PermIntDiv) P0() Term      { return x.p0 }
func (x *PermIntDiv) P1() Term      { return x.p1 }
func (x *PermIntDiv) Op() string    { return "/" }

func (x *PermIntDiv) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "/", x.p1)
	})
}

// PermIntDivObjT: object PermIntDiv extends CondFlyweightTermFactory[(Term, Term), PermIntDiv]
type PermIntDivObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *PermIntDiv]
}

var PermIntDivObj = &PermIntDivObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *PermIntDiv]()}

// Apply: override def apply(v0: (Term, Term))
func (o *PermIntDivObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	if rt.Equal(v0.F2, Predef.One()) {
		return v0.F1
	}
	if p, ok := v0.F1.(PermLiteral); ok {
		if i, ok := v0.F2.(*IntLiteral); ok && i.N().Sign() != 0 {
			return FractionPermLiteralObj.Apply(p.Literal().Div(silver.Common_RationalObj.Apply(i.N(), big.NewInt(1))))
		}
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): PermIntDiv
func (*PermIntDivObjT) ActualCreate(args rt.Tuple2[Term, Term]) *PermIntDiv {
	return NewPermIntDiv(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *PermIntDivObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *PermIntDiv {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// PermPermDiv: class PermPermDiv private[terms] (val p0: Term, val p1: Term) extends ConditionalFlyweightBinaryOp[PermPermDiv] with Permissions with BinaryOp[Term]
type PermPermDiv struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewPermPermDiv(p0 Term, p1 Term) *PermPermDiv {
	x := &PermPermDiv{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	Utils.AssertSort(p1, func() string { return "Second term" }, Perm)
	x.InitSelf(x)
	return x
}

func (*PermPermDiv) Is_Term()        {}
func (*PermPermDiv) Is_Permissions() {}
func (*PermPermDiv) Is_BinaryOp()    {}
func (*PermPermDiv) Sort() Sort      { return Perm }
func (x *PermPermDiv) P0() Term      { return x.p0 }
func (x *PermPermDiv) P1() Term      { return x.p1 }
func (x *PermPermDiv) Op() string    { return "/" }

func (x *PermPermDiv) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "/", x.p1)
	})
}

// PermPermDivObjT: object PermPermDiv extends CondFlyweightTermFactory[(Term, Term), PermPermDiv]
type PermPermDivObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *PermPermDiv]
}

var PermPermDivObj = &PermPermDivObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *PermPermDiv]()}

// Apply: CondFlyweightTermFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *PermPermDivObjT) Apply(v1 rt.Tuple2[Term, Term]) Term {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): PermPermDiv
func (*PermPermDivObjT) ActualCreate(args rt.Tuple2[Term, Term]) *PermPermDiv {
	return NewPermPermDiv(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *PermPermDivObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *PermPermDiv {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// PermDivT: object PermDiv extends ((Term, Term) => Term)
type PermDivT struct{ _ byte }

var PermDiv = &PermDivT{}

// Apply: def apply(t0: Term, t1: Term) = PermTimes(t0, FractionPerm(One, t1))
func (*PermDivT) Apply(t0 Term, t1 Term) Term {
	return PermTimesObj.Apply(rt.Tuple2[Term, Term]{F1: t0, F2: FractionPermObj.Apply(rt.Tuple2[Term, Term]{F1: Predef.One(), F2: t1})})
}

// PermPlus: class PermPlus private[terms] (val p0: Term, val p1: Term) extends ConditionalFlyweightBinaryOp[PermPlus] with Permissions with BinaryOp[Term]
type PermPlus struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewPermPlus(p0 Term, p1 Term) *PermPlus {
	x := &PermPlus{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*PermPlus) Is_Term()        {}
func (*PermPlus) Is_Permissions() {}
func (*PermPlus) Is_BinaryOp()    {}
func (*PermPlus) Sort() Sort      { return Perm }
func (x *PermPlus) P0() Term      { return x.p0 }
func (x *PermPlus) P1() Term      { return x.p1 }
func (x *PermPlus) Op() string    { return "+" }

func (x *PermPlus) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "+", x.p1)
	})
}

// PermPlusObjT: object PermPlus extends CondFlyweightTermFactory[(Term, Term), PermPlus]
type PermPlusObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *PermPlus]
}

var PermPlusObj = &PermPlusObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *PermPlus]()}

// Apply: override def apply(v0: (Term, Term)): Term
func (o *PermPlusObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	return o.apply(v0.F1, v0.F2)
}

// PermPlusObj.Apply2: PermPlus(t0, t1) as used inside the Scala cases (same object apply).
func (o *PermPlusObjT) Apply2(t0 Term, t1 Term) Term {
	return o.apply(t0, t1)
}

// apply: the body of the Scala override, case by case in source order.
func (o *PermPlusObjT) apply(t0 Term, t1 Term) Term {
	if t0 == Term(NoPerm) {
		return t1
	}
	if t1 == Term(NoPerm) {
		return t0
	}
	if p0, ok := t0.(PermLiteral); ok {
		if p1, ok := t1.(PermLiteral); ok {
			return FractionPermLiteralObj.Apply(p0.Literal().Plus(p1.Literal()))
		}
	}
	if f1, ok := t0.(*FractionPerm); ok {
		if f2, ok := t1.(*FractionPerm); ok && rt.Equal(f1.D(), f2.D()) {
			return FractionPermObj.Apply(rt.Tuple2[Term, Term]{F1: PlusObj.Apply(rt.Tuple2[Term, Term]{F1: f1.N(), F2: f2.N()}), F2: f1.D()})
		}
	}
	if pm, ok := t0.(*PermMinus); ok && rt.Equal(pm.P1(), t1) {
		return pm.P0()
	}
	if pm, ok := t1.(*PermMinus); ok && rt.Equal(pm.P1(), t0) {
		return pm.P0()
	}
	if pn, ok := t0.(*PermNegation); ok {
		return PermMinusObj.Apply(rt.Tuple2[Term, Term]{F1: t1, F2: pn.P()})
	}
	if pn, ok := t1.(*PermNegation); ok {
		return PermMinusObj.Apply(rt.Tuple2[Term, Term]{F1: t0, F2: pn.P()})
	}
	return cfCreate(o.pool, rt.Tuple2[Term, Term]{F1: t0, F2: t1}, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): PermPlus
func (*PermPlusObjT) ActualCreate(args rt.Tuple2[Term, Term]) *PermPlus {
	return NewPermPlus(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *PermPlusObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *PermPlus {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// PermMinus: class PermMinus private[terms] (val p0: Term, val p1: Term) extends Permissions with BinaryOp[Term] with ConditionalFlyweightBinaryOp[PermMinus]
type PermMinus struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewPermMinus(p0 Term, p1 Term) *PermMinus {
	x := &PermMinus{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*PermMinus) Is_Term()        {}
func (*PermMinus) Is_Permissions() {}
func (*PermMinus) Is_BinaryOp()    {}
func (*PermMinus) Sort() Sort      { return Perm }
func (x *PermMinus) P0() Term      { return x.p0 }
func (x *PermMinus) P1() Term      { return x.p1 }
func (x *PermMinus) Op() string    { return "-" }

// String: override lazy val toString
func (x *PermMinus) String() string {
	return x.toString.Get(func() string {
		if _, ok := x.p1.(BinaryOp[Term]); ok {
			return fmt.Sprintf("%s %s (%s)", rt.Str(x.p0), x.Op(), rt.Str(x.p1))
		}
		return fmt.Sprintf("%s %s %s", rt.Str(x.p0), x.Op(), rt.Str(x.p1))
	})
}

// PermMinusObjT: object PermMinus extends CondFlyweightTermFactory[(Term, Term), PermMinus]
type PermMinusObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *PermMinus]
}

var PermMinusObj = &PermMinusObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *PermMinus]()}

// Apply: override def apply(v0: (Term, Term)): Term
func (o *PermMinusObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	t0, p1 := v0.F1, v0.F2
	if p1 == Term(NoPerm) {
		return t0
	}
	if rt.Equal(t0, p1) {
		return NoPerm
	}
	if p0, ok := t0.(PermLiteral); ok {
		if p1l, ok := p1.(PermLiteral); ok {
			return FractionPermLiteralObj.Apply(p0.Literal().Minus(p1l.Literal()))
		}
	}
	if pm, ok := p1.(*PermMinus); ok && rt.Equal(t0, pm.P0()) {
		return pm.P1()
	}
	if pp, ok := t0.(*PermPlus); ok && rt.Equal(pp.P0(), p1) {
		return pp.P1()
	}
	if pp, ok := t0.(*PermPlus); ok && rt.Equal(pp.P1(), p1) {
		return pp.P0()
	}
	if pn, ok := p1.(*PermNegation); ok {
		return PermPlusObj.Apply(rt.Tuple2[Term, Term]{F1: t0, F2: pn.P()})
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): PermMinus
func (*PermMinusObjT) ActualCreate(args rt.Tuple2[Term, Term]) *PermMinus {
	return NewPermMinus(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *PermMinusObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *PermMinus {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// PermNegation: class PermNegation(val p: Term) extends Permissions with ConditionalFlyweightUnaryOp[PermNegation]
type PermNegation struct {
	CondFlyweight
	TermBase
	p Term
}

func NewPermNegation(p Term) *PermNegation {
	x := &PermNegation{p: p}
	x.initCF(x, p)
	x.InitSelf(x)
	return x
}

func (*PermNegation) Is_Term()        {}
func (*PermNegation) Is_Permissions() {}
func (*PermNegation) Is_UnaryOp()     {}
func (*PermNegation) Sort() Sort      { return Perm }
func (x *PermNegation) P() Term       { return x.p }
func (x *PermNegation) Op() string    { return "-" }

// String: UnaryOp.toString = s"$op($p)"
func (x *PermNegation) String() string {
	return x.toString.Get(func() string { return UnaryOp_String[Term](x) })
}

// PermNegationObjT: object PermNegation extends CondFlyweightTermFactory[Term, PermNegation]
type PermNegationObjT struct {
	condFlyweightFactoryBase[Term, *PermNegation]
}

var PermNegationObj = &PermNegationObjT{newCondFlyweightFactoryBase[Term, *PermNegation]()}

// Apply: override def apply(p: Term)
func (o *PermNegationObjT) Apply(p Term) Term {
	if pn, ok := p.(*PermNegation); ok {
		return pn.P()
	}
	if p == Term(NoPerm) {
		return p
	}
	return cfCreate(o.pool, p, o.ActualCreate)
}

// ActualCreate: override def actualCreate(arg: Term): PermNegation
func (*PermNegationObjT) ActualCreate(arg Term) *PermNegation { return NewPermNegation(arg) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *PermNegationObjT) CreateIfNonExistent(args Term) *PermNegation {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// PermLess: class PermLess private[terms] (val p0: Term, val p1: Term) extends BooleanTerm with BinaryOp[Term] with ConditionalFlyweightBinaryOp[PermLess]
type PermLess struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewPermLess(p0 Term, p1 Term) *PermLess {
	x := &PermLess{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*PermLess) Is_Term()        {}
func (*PermLess) Is_BooleanTerm() {}
func (*PermLess) Is_BinaryOp()    {}
func (*PermLess) Sort() Sort      { return Bool }
func (x *PermLess) P0() Term      { return x.p0 }
func (x *PermLess) P1() Term      { return x.p1 }
func (x *PermLess) Op() string    { return "<" }

// String: override lazy val toString = s"($p0) < ($p1)"
func (x *PermLess) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("(%s) < (%s)", rt.Str(x.p0), rt.Str(x.p1))
	})
}

// PermLessObjT: object PermLess extends CondFlyweightTermFactory[(Term, Term), PermLess]
type PermLessObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *PermLess]
}

var PermLessObj = &PermLessObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *PermLess]()}

// Apply: override def apply(v0: (Term, Term)): Term
func (o *PermLessObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	if rt.Equal(v0.F1, v0.F2) {
		return FalseObj
	}
	if p0, ok := v0.F1.(PermLiteral); ok {
		if p1, ok := v0.F2.(PermLiteral); ok {
			return BooleanLiteralObj.Apply(p0.Literal().Lt(p1.Literal()))
		}
	}
	// The pattern p0 < b ? p1 : p2 arises very often in the context of quantified permissions.
	// Pushing the comparisons into the ite allows further simplifications.
	if ite, ok := v0.F2.(*Ite); ok {
		return IteObj.Apply(rt.Tuple3[Term, Term, Term]{F1: ite.t0,
			F2: PermLessObj.Apply(rt.Tuple2[Term, Term]{F1: v0.F1, F2: ite.t1}),
			F3: PermLessObj.Apply(rt.Tuple2[Term, Term]{F1: v0.F1, F2: ite.t2})})
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): PermLess
func (*PermLessObjT) ActualCreate(args rt.Tuple2[Term, Term]) *PermLess {
	return NewPermLess(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *PermLessObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *PermLess {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// PermAtMost: class PermAtMost private[terms] (val p0: Term, val p1: Term) extends ComparisonTerm with ConditionalFlyweightBinaryOp[PermAtMost]
type PermAtMost struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewPermAtMost(p0 Term, p1 Term) *PermAtMost {
	x := &PermAtMost{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*PermAtMost) Is_Term()           {}
func (*PermAtMost) Is_BooleanTerm()    {}
func (*PermAtMost) Is_ComparisonTerm() {}
func (*PermAtMost) Is_BinaryOp()       {}
func (*PermAtMost) Sort() Sort         { return Bool }
func (x *PermAtMost) P0() Term         { return x.p0 }
func (x *PermAtMost) P1() Term         { return x.p1 }
func (x *PermAtMost) Op() string       { return "<=" }

func (x *PermAtMost) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "<=", x.p1)
	})
}

// PermAtMostObjT: object PermAtMost extends CondFlyweightTermFactory[(Term, Term), PermAtMost]
type PermAtMostObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *PermAtMost]
}

var PermAtMostObj = &PermAtMostObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *PermAtMost]()}

// Apply: override def apply(v0: (Term, Term))
func (o *PermAtMostObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	if p0, ok := v0.F1.(PermLiteral); ok {
		if p1, ok := v0.F2.(PermLiteral); ok {
			return BooleanLiteralObj.Apply(p0.Literal().Le(p1.Literal()))
		}
	}
	if rt.Equal(v0.F1, v0.F2) {
		return TrueObj
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): PermAtMost
func (*PermAtMostObjT) ActualCreate(args rt.Tuple2[Term, Term]) *PermAtMost {
	return NewPermAtMost(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *PermAtMostObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *PermAtMost {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// PermMin: class PermMin private[terms] (val p0: Term, val p1: Term) extends Permissions with BinaryOp[Term] with ConditionalFlyweightBinaryOp[PermMin]
type PermMin struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewPermMin(p0 Term, p1 Term) *PermMin {
	x := &PermMin{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	Utils.AssertSort(p0, func() string { return "Permission 1st" }, Perm)
	Utils.AssertSort(p1, func() string { return "Permission 2nd" }, Perm)
	x.InitSelf(x)
	return x
}

func (*PermMin) Is_Term()        {}
func (*PermMin) Is_Permissions() {}
func (*PermMin) Is_BinaryOp()    {}
func (x *PermMin) Op() string    { return BinaryOp_Op(x) }
func (*PermMin) Sort() Sort      { return Perm }
func (x *PermMin) P0() Term      { return x.p0 }
func (x *PermMin) P1() Term      { return x.p1 }

// String: override lazy val toString = s"min ($p0, $p1)"
func (x *PermMin) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("min (%s, %s)", rt.Str(x.p0), rt.Str(x.p1))
	})
}

// PermMinObjT: object PermMin extends CondFlyweightTermFactory[(Term, Term), PermMin]
type PermMinObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *PermMin]
}

var PermMinObj = &PermMinObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *PermMin]()}

// Apply: override def apply(v0: (Term, Term))
func (o *PermMinObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	if rt.Equal(v0.F1, v0.F2) {
		return v0.F1
	}
	if p0, ok := v0.F1.(PermLiteral); ok {
		if p1, ok := v0.F2.(PermLiteral); ok {
			if p0.Literal().Gt(p1.Literal()) {
				return v0.F2
			}
			return v0.F1
		}
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): PermMin
func (*PermMinObjT) ActualCreate(args rt.Tuple2[Term, Term]) *PermMin {
	return NewPermMin(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *PermMinObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *PermMin {
	return cfCreate(o.pool, args, o.ActualCreate)
}

/* Sequences */

// SeqTerm: sealed trait SeqTerm extends Term { val elementsSort: Sort; val sort: sorts.Seq }
type SeqTerm interface {
	Term
	Is_SeqTerm()
	ElementsSort() Sort
}

// SeqRanged: class SeqRanged private[terms] (val p0: Term, val p1: Term) extends SeqTerm with ConditionalFlyweight[(Term, Term), SeqRanged]
type SeqRanged struct {
	CondFlyweight
	TermBase
	p0           Term
	p1           Term
	elementsSort Sort
	sort         *Seq
}

func NewSeqRanged(p0 Term, p1 Term) *SeqRanged {
	Utils.AssertSort(p0, func() string { return "first operand" }, Int)
	Utils.AssertSort(p1, func() string { return "second operand" }, Int)
	x := &SeqRanged{p0: p0, p1: p1, elementsSort: Int, sort: NewSeq(Int)}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*SeqRanged) Is_Term()             {}
func (*SeqRanged) Is_SeqTerm()          {}
func (x *SeqRanged) P0() Term           { return x.p0 }
func (x *SeqRanged) P1() Term           { return x.p1 }
func (x *SeqRanged) ElementsSort() Sort { return x.elementsSort }
func (x *SeqRanged) Sort() Sort         { return x.sort }

// String: override lazy val toString = s"[$p0..$p1]"
func (x *SeqRanged) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("[%s..%s]", rt.Str(x.p0), rt.Str(x.p1))
	})
}

// SeqRangedObjT: object SeqRanged extends CondFlyweightTermFactory[(Term, Term), SeqRanged]
type SeqRangedObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *SeqRanged]
}

var SeqRangedObj = &SeqRangedObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *SeqRanged]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *SeqRangedObjT) Apply(v1 rt.Tuple2[Term, Term]) Term {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): SeqRanged
func (*SeqRangedObjT) ActualCreate(args rt.Tuple2[Term, Term]) *SeqRanged {
	return NewSeqRanged(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SeqRangedObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *SeqRanged {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SeqNil: class SeqNil private[terms] (val elementsSort: Sort) extends SeqTerm with Literal with ConditionalFlyweight[Sort, SeqNil]
type SeqNil struct {
	CondFlyweight
	TermBase
	elementsSort Sort
	sort         *Seq
}

func NewSeqNil(elementsSort Sort) *SeqNil {
	x := &SeqNil{elementsSort: elementsSort, sort: NewSeq(elementsSort)}
	x.initCF(x, elementsSort)
	x.InitSelf(x)
	return x
}

func (*SeqNil) Is_Term()             {}
func (*SeqNil) Is_SeqTerm()          {}
func (*SeqNil) Is_Literal()          {}
func (x *SeqNil) ElementsSort() Sort { return x.elementsSort }
func (x *SeqNil) Sort() Sort         { return x.sort }
func (*SeqNil) String() string       { return "Nil" }

// SeqNilObjT: object SeqNil extends CondFlyweightTermFactory[Sort, SeqNil]
type SeqNilObjT struct {
	condFlyweightFactoryBase[Sort, *SeqNil]
}

var SeqNilObj = &SeqNilObjT{newCondFlyweightFactoryBase[Sort, *SeqNil]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *SeqNilObjT) Apply(v1 Sort) Term { return cfCreate(o.pool, v1, o.ActualCreate) }

// ActualCreate: override def actualCreate(args: Sort): SeqNil
func (*SeqNilObjT) ActualCreate(args Sort) *SeqNil { return NewSeqNil(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SeqNilObjT) CreateIfNonExistent(args Sort) *SeqNil {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SeqSingleton: class SeqSingleton private[terms] (val p: Term) extends SeqTerm with ConditionalFlyweight[Term, SeqSingleton]
type SeqSingleton struct {
	CondFlyweight
	TermBase
	p            Term
	elementsSort Sort
	sort         *Seq
}

func NewSeqSingleton(p Term) *SeqSingleton {
	es := p.Sort()
	x := &SeqSingleton{p: p, elementsSort: es, sort: NewSeq(es)}
	x.initCF(x, p)
	x.InitSelf(x)
	return x
}

func (*SeqSingleton) Is_Term()             {}
func (*SeqSingleton) Is_SeqTerm()          {}
func (x *SeqSingleton) P() Term            { return x.p }
func (x *SeqSingleton) ElementsSort() Sort { return x.elementsSort }
func (x *SeqSingleton) Sort() Sort         { return x.sort }

// String: override lazy val toString = s"[$p]"
func (x *SeqSingleton) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("[%s]", rt.Str(x.p))
	})
}

// SeqSingletonObjT: object SeqSingleton extends CondFlyweightFactory[Term, SeqTerm, SeqSingleton]
type SeqSingletonObjT struct {
	condFlyweightFactoryBase[Term, *SeqSingleton]
}

var SeqSingletonObj = &SeqSingletonObjT{newCondFlyweightFactoryBase[Term, *SeqSingleton]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *SeqSingletonObjT) Apply(v1 Term) SeqTerm { return cfCreate(o.pool, v1, o.ActualCreate) }

// ActualCreate: override def actualCreate(args: Term): SeqSingleton
func (*SeqSingletonObjT) ActualCreate(args Term) *SeqSingleton { return NewSeqSingleton(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SeqSingletonObjT) CreateIfNonExistent(args Term) *SeqSingleton {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SeqAppend: class SeqAppend private[terms] (val p0: Term, val p1: Term) extends SeqTerm with ConditionalFlyweightBinaryOp[SeqAppend]
type SeqAppend struct {
	CondFlyweight
	TermBase
	p0           Term
	p1           Term
	elementsSort Sort
	sort         *Seq
}

func NewSeqAppend(p0 Term, p1 Term) *SeqAppend {
	es := p0.Sort().(*Seq).ElementsSort()
	x := &SeqAppend{p0: p0, p1: p1, elementsSort: es, sort: NewSeq(es)}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*SeqAppend) Is_Term()             {}
func (*SeqAppend) Is_SeqTerm()          {}
func (*SeqAppend) Is_BinaryOp()         {}
func (x *SeqAppend) P0() Term           { return x.p0 }
func (x *SeqAppend) P1() Term           { return x.p1 }
func (x *SeqAppend) ElementsSort() Sort { return x.elementsSort }
func (x *SeqAppend) Sort() Sort         { return x.sort }
func (*SeqAppend) Op() string           { return "++" }

func (x *SeqAppend) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "++", x.p1)
	})
}

// SeqAppendObjT: object SeqAppend extends CondFlyweightTermFactory[(Term, Term), SeqAppend]
type SeqAppendObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *SeqAppend]
}

var SeqAppendObj = &SeqAppendObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *SeqAppend]()}

// Apply: override def apply(v0: (Term, Term))
func (o *SeqAppendObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	Utils.AssertSameSorts[*Seq](v0.F1, v0.F2)
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): SeqAppend
func (*SeqAppendObjT) ActualCreate(args rt.Tuple2[Term, Term]) *SeqAppend {
	return NewSeqAppend(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SeqAppendObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *SeqAppend {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SeqDrop: class SeqDrop private[terms] (val p0: Term, val p1: Term) extends SeqTerm with ConditionalFlyweightBinaryOp[SeqDrop]
type SeqDrop struct {
	CondFlyweight
	TermBase
	p0           Term
	p1           Term
	elementsSort Sort
	sort         *Seq
}

func NewSeqDrop(p0 Term, p1 Term) *SeqDrop {
	es := p0.Sort().(*Seq).ElementsSort()
	x := &SeqDrop{p0: p0, p1: p1, elementsSort: es, sort: NewSeq(es)}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*SeqDrop) Is_Term()             {}
func (*SeqDrop) Is_SeqTerm()          {}
func (*SeqDrop) Is_BinaryOp()         {}
func (x *SeqDrop) Op() string         { return BinaryOp_Op(x) }
func (x *SeqDrop) P0() Term           { return x.p0 }
func (x *SeqDrop) P1() Term           { return x.p1 }
func (x *SeqDrop) ElementsSort() Sort { return x.elementsSort }
func (x *SeqDrop) Sort() Sort         { return x.sort }

// String: override lazy val toString = p0.toString + "[" + p1.toString + ":]"
func (x *SeqDrop) String() string {
	return x.toString.Get(func() string {
		return rt.Str(x.p0) + "[" + rt.Str(x.p1) + ":]"
	})
}

// SeqDropObjT: object SeqDrop extends CondFlyweightTermFactory[(Term, Term), SeqDrop]
type SeqDropObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *SeqDrop]
}

var SeqDropObj = &SeqDropObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *SeqDrop]()}

// Apply: override def apply(v0: (Term, Term))
func (o *SeqDropObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSort3(t0, func() string { return "first operand" }, "Seq", func(s Sort) bool { _, ok := s.(*Seq); return ok })
	Utils.AssertSort(t1, func() string { return "second operand" }, Int)
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): SeqDrop
func (*SeqDropObjT) ActualCreate(args rt.Tuple2[Term, Term]) *SeqDrop {
	return NewSeqDrop(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SeqDropObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *SeqDrop {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SeqTake: class SeqTake private[terms] (val p0: Term, val p1: Term) extends SeqTerm with ConditionalFlyweightBinaryOp[SeqTake]
type SeqTake struct {
	CondFlyweight
	TermBase
	p0           Term
	p1           Term
	elementsSort Sort
	sort         *Seq
}

func NewSeqTake(p0 Term, p1 Term) *SeqTake {
	es := p0.Sort().(*Seq).ElementsSort()
	x := &SeqTake{p0: p0, p1: p1, elementsSort: es, sort: NewSeq(es)}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*SeqTake) Is_Term()             {}
func (*SeqTake) Is_SeqTerm()          {}
func (*SeqTake) Is_BinaryOp()         {}
func (x *SeqTake) Op() string         { return BinaryOp_Op(x) }
func (x *SeqTake) P0() Term           { return x.p0 }
func (x *SeqTake) P1() Term           { return x.p1 }
func (x *SeqTake) ElementsSort() Sort { return x.elementsSort }
func (x *SeqTake) Sort() Sort         { return x.sort }

// String: override lazy val toString = p0.toString + "[:" + p1.toString + "]"
func (x *SeqTake) String() string {
	return x.toString.Get(func() string {
		return rt.Str(x.p0) + "[:" + rt.Str(x.p1) + "]"
	})
}

// SeqTakeObjT: object SeqTake extends CondFlyweightTermFactory[(Term, Term), SeqTake]
type SeqTakeObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *SeqTake]
}

var SeqTakeObj = &SeqTakeObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *SeqTake]()}

// Apply: override def apply(v0: (Term, Term))
func (o *SeqTakeObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSort3(t0, func() string { return "first operand" }, "Seq", func(s Sort) bool { _, ok := s.(*Seq); return ok })
	Utils.AssertSort(t1, func() string { return "second operand" }, Int)
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): SeqTake
func (*SeqTakeObjT) ActualCreate(args rt.Tuple2[Term, Term]) *SeqTake {
	return NewSeqTake(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SeqTakeObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *SeqTake {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SeqLength: class SeqLength private[terms] (val p: Term) extends Term with ConditionalFlyweightUnaryOp[SeqLength]
type SeqLength struct {
	CondFlyweight
	TermBase
	p Term
}

func NewSeqLength(p Term) *SeqLength {
	x := &SeqLength{p: p}
	x.initCF(x, p)
	x.InitSelf(x)
	return x
}

func (*SeqLength) Is_Term()     {}
func (*SeqLength) Is_UnaryOp()  {}
func (x *SeqLength) Op() string { return UnaryOp_Op(x) }
func (x *SeqLength) P() Term    { return x.p }
func (*SeqLength) Sort() Sort   { return Int }

func (x *SeqLength) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("|%s|", rt.Str(x.p))
	})
}

// SeqLengthObjT: object SeqLength extends CondFlyweightTermFactory[Term, SeqLength]
type SeqLengthObjT struct {
	condFlyweightFactoryBase[Term, *SeqLength]
}

var SeqLengthObj = &SeqLengthObjT{newCondFlyweightFactoryBase[Term, *SeqLength]()}

// Apply: override def apply(t: Term)
func (o *SeqLengthObjT) Apply(t Term) Term {
	Utils.AssertSort3(t, func() string { return "term" }, "Seq", func(s Sort) bool { _, ok := s.(*Seq); return ok })
	return cfCreate(o.pool, t, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Term): SeqLength
func (*SeqLengthObjT) ActualCreate(args Term) *SeqLength { return NewSeqLength(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SeqLengthObjT) CreateIfNonExistent(args Term) *SeqLength {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SeqAt: class SeqAt private[terms] (val p0: Term, val p1: Term) extends Term with ConditionalFlyweightBinaryOp[SeqAt]
type SeqAt struct {
	CondFlyweight
	TermBase
	p0   Term
	p1   Term
	sort Sort
}

func NewSeqAt(p0 Term, p1 Term) *SeqAt {
	x := &SeqAt{p0: p0, p1: p1, sort: p0.Sort().(*Seq).ElementsSort()}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*SeqAt) Is_Term()     {}
func (*SeqAt) Is_BinaryOp() {}
func (x *SeqAt) Op() string { return BinaryOp_Op(x) }
func (x *SeqAt) P0() Term   { return x.p0 }
func (x *SeqAt) P1() Term   { return x.p1 }
func (x *SeqAt) Sort() Sort { return x.sort }

// String: override lazy val toString = s"$p0[$p1]"
func (x *SeqAt) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("%s[%s]", rt.Str(x.p0), rt.Str(x.p1))
	})
}

// SeqAtObjT: object SeqAt extends CondFlyweightTermFactory[(Term, Term), SeqAt]
type SeqAtObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *SeqAt]
}

var SeqAtObj = &SeqAtObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *SeqAt]()}

// Apply: override def apply(v0: (Term, Term))
func (o *SeqAtObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSort3(t0, func() string { return "first operand" }, "Seq", func(s Sort) bool { _, ok := s.(*Seq); return ok })
	Utils.AssertSort(t1, func() string { return "second operand" }, Int)
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): SeqAt
func (*SeqAtObjT) ActualCreate(args rt.Tuple2[Term, Term]) *SeqAt {
	return NewSeqAt(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SeqAtObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *SeqAt {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SeqIn: class SeqIn private[terms] (val p0: Term, val p1: Term) extends BooleanTerm with ConditionalFlyweightBinaryOp[SeqIn]
type SeqIn struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewSeqIn(p0 Term, p1 Term) *SeqIn {
	x := &SeqIn{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*SeqIn) Is_Term()        {}
func (*SeqIn) Is_BooleanTerm() {}
func (*SeqIn) Is_BinaryOp()    {}
func (x *SeqIn) Op() string    { return BinaryOp_Op(x) }
func (x *SeqIn) P0() Term      { return x.p0 }
func (x *SeqIn) P1() Term      { return x.p1 }
func (*SeqIn) Sort() Sort      { return Bool }

// String: override lazy val toString = s"$p1 in $p0"
func (x *SeqIn) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("%s in %s", rt.Str(x.p1), rt.Str(x.p0))
	})
}

// SeqInObjT: object SeqIn extends CondFlyweightTermFactory[(Term, Term), SeqIn]
type SeqInObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *SeqIn]
}

var SeqInObj = &SeqInObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *SeqIn]()}

// Apply: override def apply(v0: (Term, Term))
func (o *SeqInObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSort3(t0, func() string { return "first operand" }, "Seq", func(s Sort) bool { _, ok := s.(*Seq); return ok })
	Utils.AssertSort(t1, func() string { return "second operand" }, t0.Sort().(*Seq).ElementsSort())
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): SeqIn
func (*SeqInObjT) ActualCreate(args rt.Tuple2[Term, Term]) *SeqIn {
	return NewSeqIn(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SeqInObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *SeqIn {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SeqInTrigger: class SeqInTrigger private[terms] (val p0: Term, val p1: Term) extends BooleanTerm with ConditionalFlyweightBinaryOp[SeqInTrigger]
type SeqInTrigger struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewSeqInTrigger(p0 Term, p1 Term) *SeqInTrigger {
	x := &SeqInTrigger{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*SeqInTrigger) Is_Term()        {}
func (*SeqInTrigger) Is_BooleanTerm() {}
func (*SeqInTrigger) Is_BinaryOp()    {}
func (x *SeqInTrigger) Op() string    { return BinaryOp_Op(x) }
func (x *SeqInTrigger) P0() Term      { return x.p0 }
func (x *SeqInTrigger) P1() Term      { return x.p1 }
func (*SeqInTrigger) Sort() Sort      { return Bool }

// String: override lazy val toString = s"$p1 in $p0"
func (x *SeqInTrigger) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("%s in %s", rt.Str(x.p1), rt.Str(x.p0))
	})
}

// SeqInTriggerObjT: object SeqInTrigger extends CondFlyweightTermFactory[(Term, Term), SeqInTrigger]
type SeqInTriggerObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *SeqInTrigger]
}

var SeqInTriggerObj = &SeqInTriggerObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *SeqInTrigger]()}

// Apply: override def apply(v0: (Term, Term))
func (o *SeqInTriggerObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSort3(t0, func() string { return "first operand" }, "Seq", func(s Sort) bool { _, ok := s.(*Seq); return ok })
	Utils.AssertSort(t1, func() string { return "second operand" }, t0.Sort().(*Seq).ElementsSort())
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): SeqInTrigger
func (*SeqInTriggerObjT) ActualCreate(args rt.Tuple2[Term, Term]) *SeqInTrigger {
	return NewSeqInTrigger(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SeqInTriggerObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *SeqInTrigger {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SeqUpdate: class SeqUpdate private[terms] (val t0: Term, val t1: Term, val t2: Term) extends SeqTerm with ConditionalFlyweight[(Term, Term, Term), SeqUpdate]
type SeqUpdate struct {
	CondFlyweight
	TermBase
	t0           Term
	t1           Term
	t2           Term
	sort         *Seq
	elementsSort Sort
}

func NewSeqUpdate(t0 Term, t1 Term, t2 Term) *SeqUpdate {
	srt := t0.Sort().(*Seq)
	x := &SeqUpdate{t0: t0, t1: t1, t2: t2, sort: srt, elementsSort: srt.ElementsSort()}
	x.initCF(x, rt.Tuple3[Term, Term, Term]{F1: t0, F2: t1, F3: t2})
	x.InitSelf(x)
	return x
}

func (*SeqUpdate) Is_Term()             {}
func (*SeqUpdate) Is_SeqTerm()          {}
func (x *SeqUpdate) T0() Term           { return x.t0 }
func (x *SeqUpdate) T1() Term           { return x.t1 }
func (x *SeqUpdate) T2() Term           { return x.t2 }
func (x *SeqUpdate) ElementsSort() Sort { return x.elementsSort }
func (x *SeqUpdate) Sort() Sort         { return x.sort }

// String: override lazy val toString = s"$t0[$t1] := $t2"
func (x *SeqUpdate) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("%s[%s] := %s", rt.Str(x.t0), rt.Str(x.t1), rt.Str(x.t2))
	})
}

// SeqUpdateObjT: object SeqUpdate extends CondFlyweightTermFactory[(Term, Term, Term), SeqUpdate]
type SeqUpdateObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[Term, Term, Term], *SeqUpdate]
}

var SeqUpdateObj = &SeqUpdateObjT{newCondFlyweightFactoryBase[rt.Tuple3[Term, Term, Term], *SeqUpdate]()}

// Apply: override def apply(v0: (Term, Term, Term))
func (o *SeqUpdateObjT) Apply(v0 rt.Tuple3[Term, Term, Term]) Term {
	t0, t1, t2 := v0.F1, v0.F2, v0.F3
	Utils.AssertSort3(t0, func() string { return "first operand" }, "Seq", func(s Sort) bool { _, ok := s.(*Seq); return ok })
	Utils.AssertSort(t1, func() string { return "second operand" }, Int)
	Utils.AssertSort(t2, func() string { return "third operand" }, t0.Sort().(*Seq).ElementsSort())
	if VerifierObj.Config().UseOldAxiomatization().Apply() {
		return cfCreate(o.pool, v0, o.ActualCreate)
	}
	return SeqAppendObj.Apply(rt.Tuple2[Term, Term]{
		F1: SeqTakeObj.Apply(rt.Tuple2[Term, Term]{F1: t0, F2: t1}),
		F2: SeqAppendObj.Apply(rt.Tuple2[Term, Term]{
			F1: SeqSingletonObj.Apply(t2),
			F2: SeqDropObj.Apply(rt.Tuple2[Term, Term]{
				F1: t0,
				F2: PlusObj.Apply(rt.Tuple2[Term, Term]{F1: t1, F2: IntLiteralObj.Apply(big.NewInt(1))}),
			}),
		}),
	})
}

// ActualCreate: override def actualCreate(args: (Term, Term, Term)): SeqUpdate
func (*SeqUpdateObjT) ActualCreate(args rt.Tuple3[Term, Term, Term]) *SeqUpdate {
	return NewSeqUpdate(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SeqUpdateObjT) CreateIfNonExistent(args rt.Tuple3[Term, Term, Term]) *SeqUpdate {
	return cfCreate(o.pool, args, o.ActualCreate)
}

/* Sets */

// SetTerm: sealed trait SetTerm extends Term { val elementsSort: Sort; val sort: sorts.Set }
type SetTerm interface {
	Term
	Is_SetTerm()
	ElementsSort() Sort
}

// BinarySetOp: sealed trait BinarySetOp extends SetTerm { val p0: Term; val p1: Term }
type BinarySetOp interface {
	SetTerm
	Is_BinarySetOp()
	P0() Term
	P1() Term
}

// EmptySet: class EmptySet private[terms] (val elementsSort: Sort) extends ConditionalFlyweight[Sort, EmptySet] with SetTerm with Literal
type EmptySet struct {
	CondFlyweight
	TermBase
	elementsSort Sort
	sort         *Set
}

func NewEmptySet(elementsSort Sort) *EmptySet {
	x := &EmptySet{elementsSort: elementsSort, sort: NewSet(elementsSort)}
	x.initCF(x, elementsSort)
	x.InitSelf(x)
	return x
}

func (*EmptySet) Is_Term()             {}
func (*EmptySet) Is_SetTerm()          {}
func (*EmptySet) Is_Literal()          {}
func (x *EmptySet) ElementsSort() Sort { return x.elementsSort }
func (x *EmptySet) Sort() Sort         { return x.sort }
func (*EmptySet) String() string       { return "Ø" }

// EmptySetObjT: object EmptySet extends CondFlyweightTermFactory[Sort, EmptySet]
type EmptySetObjT struct {
	condFlyweightFactoryBase[Sort, *EmptySet]
}

var EmptySetObj = &EmptySetObjT{newCondFlyweightFactoryBase[Sort, *EmptySet]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *EmptySetObjT) Apply(v1 Sort) Term { return cfCreate(o.pool, v1, o.ActualCreate) }

// ActualCreate: override def actualCreate(args: Sort): EmptySet
func (*EmptySetObjT) ActualCreate(args Sort) *EmptySet { return NewEmptySet(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *EmptySetObjT) CreateIfNonExistent(args Sort) *EmptySet {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SingletonSet: class SingletonSet private[terms] (val p: Term) extends ConditionalFlyweight[Term, SingletonSet] with SetTerm
type SingletonSet struct {
	CondFlyweight
	TermBase
	p            Term
	elementsSort Sort
	sort         *Set
}

func NewSingletonSet(p Term) *SingletonSet {
	es := p.Sort()
	x := &SingletonSet{p: p, elementsSort: es, sort: NewSet(es)}
	x.initCF(x, p)
	x.InitSelf(x)
	return x
}

func (*SingletonSet) Is_Term()             {}
func (*SingletonSet) Is_SetTerm()          {}
func (x *SingletonSet) P() Term            { return x.p }
func (x *SingletonSet) ElementsSort() Sort { return x.elementsSort }
func (x *SingletonSet) Sort() Sort         { return x.sort }

// String: override lazy val toString = s"{$p}"
func (x *SingletonSet) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("{%s}", rt.Str(x.p))
	})
}

// SingletonSetObjT: object SingletonSet extends PreciseCondFlyweightFactory[Term, SingletonSet]
type SingletonSetObjT struct {
	condFlyweightFactoryBase[Term, *SingletonSet]
}

var SingletonSetObj = &SingletonSetObjT{newCondFlyweightFactoryBase[Term, *SingletonSet]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *SingletonSetObjT) Apply(v1 Term) *SingletonSet { return cfCreate(o.pool, v1, o.ActualCreate) }

// ActualCreate: override def actualCreate(args: Term): SingletonSet
func (*SingletonSetObjT) ActualCreate(args Term) *SingletonSet { return NewSingletonSet(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SingletonSetObjT) CreateIfNonExistent(args Term) *SingletonSet {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SetAdd: class SetAdd private[terms] (val p0: Term, val p1: Term) extends SetTerm with ConditionalFlyweightBinaryOp[SetAdd]
type SetAdd struct {
	CondFlyweight
	TermBase
	p0           Term
	p1           Term
	elementsSort Sort
	sort         *Set
}

func NewSetAdd(p0 Term, p1 Term) *SetAdd {
	es := p0.Sort().(*Set).ElementsSort()
	x := &SetAdd{p0: p0, p1: p1, elementsSort: es, sort: NewSet(es)}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*SetAdd) Is_Term()             {}
func (*SetAdd) Is_SetTerm()          {}
func (*SetAdd) Is_BinaryOp()         {}
func (x *SetAdd) P0() Term           { return x.p0 }
func (x *SetAdd) P1() Term           { return x.p1 }
func (x *SetAdd) ElementsSort() Sort { return x.elementsSort }
func (x *SetAdd) Sort() Sort         { return x.sort }
func (*SetAdd) Op() string           { return "+" }

func (x *SetAdd) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "+", x.p1)
	})
}

// SetAddObjT: object SetAdd extends CondFlyweightTermFactory[(Term, Term), SetAdd]
type SetAddObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *SetAdd]
}

var SetAddObj = &SetAddObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *SetAdd]()}

// Apply: override def apply(v0: (Term, Term))
func (o *SetAddObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSort3(t0, func() string { return "first operand" }, "Set", func(s Sort) bool { _, ok := s.(*Set); return ok })
	Utils.AssertSort(t1, func() string { return "second operand" }, t0.Sort().(*Set).ElementsSort())
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): SetAdd
func (*SetAddObjT) ActualCreate(args rt.Tuple2[Term, Term]) *SetAdd {
	return NewSetAdd(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SetAddObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *SetAdd {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SetUnion: class SetUnion(val p0: Term, val p1: Term) extends ConditionalFlyweightBinaryOp[SetUnion] with BinarySetOp
type SetUnion struct {
	CondFlyweight
	TermBase
	p0           Term
	p1           Term
	elementsSort Sort
	sort         *Set
}

func NewSetUnion(p0 Term, p1 Term) *SetUnion {
	es := p0.Sort().(*Set).ElementsSort()
	x := &SetUnion{p0: p0, p1: p1, elementsSort: es, sort: NewSet(es)}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*SetUnion) Is_BinarySetOp()      {}
func (*SetUnion) Is_Term()             {}
func (*SetUnion) Is_SetTerm()          {}
func (*SetUnion) Is_BinaryOp()         {}
func (x *SetUnion) P0() Term           { return x.p0 }
func (x *SetUnion) P1() Term           { return x.p1 }
func (x *SetUnion) ElementsSort() Sort { return x.elementsSort }
func (x *SetUnion) Sort() Sort         { return x.sort }
func (*SetUnion) Op() string           { return "∪" }

func (x *SetUnion) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "∪", x.p1)
	})
}

// SetUnionObjT: object SetUnion extends PreciseCondFlyweightFactory[(Term, Term), SetUnion]
type SetUnionObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *SetUnion]
}

var SetUnionObj = &SetUnionObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *SetUnion]()}

// Apply: override def apply(v0: (Term, Term))
func (o *SetUnionObjT) Apply(v0 rt.Tuple2[Term, Term]) *SetUnion {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSameSorts[*Set](t0, t1)
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): SetUnion
func (*SetUnionObjT) ActualCreate(args rt.Tuple2[Term, Term]) *SetUnion {
	return NewSetUnion(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SetUnionObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *SetUnion {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SetIntersection: class SetIntersection private[terms] (val p0: Term, val p1: Term) extends ConditionalFlyweightBinaryOp[SetIntersection] with BinarySetOp
type SetIntersection struct {
	CondFlyweight
	TermBase
	p0           Term
	p1           Term
	elementsSort Sort
	sort         *Set
}

func NewSetIntersection(p0 Term, p1 Term) *SetIntersection {
	es := p0.Sort().(*Set).ElementsSort()
	x := &SetIntersection{p0: p0, p1: p1, elementsSort: es, sort: NewSet(es)}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*SetIntersection) Is_BinarySetOp()      {}
func (*SetIntersection) Is_Term()             {}
func (*SetIntersection) Is_SetTerm()          {}
func (*SetIntersection) Is_BinaryOp()         {}
func (x *SetIntersection) P0() Term           { return x.p0 }
func (x *SetIntersection) P1() Term           { return x.p1 }
func (x *SetIntersection) ElementsSort() Sort { return x.elementsSort }
func (x *SetIntersection) Sort() Sort         { return x.sort }
func (*SetIntersection) Op() string           { return "∩" }

func (x *SetIntersection) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "∩", x.p1)
	})
}

// SetIntersectionObjT: object SetIntersection extends PreciseCondFlyweightFactory[(Term, Term), SetIntersection]
type SetIntersectionObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *SetIntersection]
}

var SetIntersectionObj = &SetIntersectionObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *SetIntersection]()}

// Apply: override def apply(v0: (Term, Term))
func (o *SetIntersectionObjT) Apply(v0 rt.Tuple2[Term, Term]) *SetIntersection {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSameSorts[*Set](t0, t1)
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): SetIntersection
func (*SetIntersectionObjT) ActualCreate(args rt.Tuple2[Term, Term]) *SetIntersection {
	return NewSetIntersection(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SetIntersectionObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *SetIntersection {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SetSubset: class SetSubset private[terms] (val p0: Term, val p1: Term) extends BooleanTerm with ConditionalFlyweightBinaryOp[SetSubset]
type SetSubset struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewSetSubset(p0 Term, p1 Term) *SetSubset {
	x := &SetSubset{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*SetSubset) Is_Term()        {}
func (*SetSubset) Is_BooleanTerm() {}
func (*SetSubset) Is_BinaryOp()    {}
func (x *SetSubset) P0() Term      { return x.p0 }
func (x *SetSubset) P1() Term      { return x.p1 }
func (*SetSubset) Sort() Sort      { return Bool }
func (*SetSubset) Op() string      { return "⊂" }

func (x *SetSubset) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "⊂", x.p1)
	})
}

// SetSubsetObjT: object SetSubset extends PreciseCondFlyweightFactory[(Term, Term), SetSubset]
type SetSubsetObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *SetSubset]
}

var SetSubsetObj = &SetSubsetObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *SetSubset]()}

// Apply: override def apply(v0: (Term, Term))
func (o *SetSubsetObjT) Apply(v0 rt.Tuple2[Term, Term]) *SetSubset {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSameSorts[*Set](t0, t1)
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): SetSubset
func (*SetSubsetObjT) ActualCreate(args rt.Tuple2[Term, Term]) *SetSubset {
	return NewSetSubset(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SetSubsetObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *SetSubset {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SetDisjoint: class SetDisjoint private[terms] (val p0: Term, val p1: Term) extends BooleanTerm with ConditionalFlyweightBinaryOp[SetDisjoint]
type SetDisjoint struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewSetDisjoint(p0 Term, p1 Term) *SetDisjoint {
	x := &SetDisjoint{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*SetDisjoint) Is_Term()        {}
func (*SetDisjoint) Is_BooleanTerm() {}
func (*SetDisjoint) Is_BinaryOp()    {}
func (x *SetDisjoint) P0() Term      { return x.p0 }
func (x *SetDisjoint) P1() Term      { return x.p1 }
func (*SetDisjoint) Sort() Sort      { return Bool }
func (*SetDisjoint) Op() string      { return "disj" }

func (x *SetDisjoint) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "disj", x.p1)
	})
}

// SetDisjointObjT: object SetDisjoint extends PreciseCondFlyweightFactory[(Term, Term), SetDisjoint]
type SetDisjointObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *SetDisjoint]
}

var SetDisjointObj = &SetDisjointObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *SetDisjoint]()}

// Apply: override def apply(v0: (Term, Term))
func (o *SetDisjointObjT) Apply(v0 rt.Tuple2[Term, Term]) *SetDisjoint {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSameSorts[*Set](t0, t1)
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): SetDisjoint
func (*SetDisjointObjT) ActualCreate(args rt.Tuple2[Term, Term]) *SetDisjoint {
	return NewSetDisjoint(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SetDisjointObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *SetDisjoint {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SetDifference: class SetDifference private[terms] (val p0: Term, val p1: Term) extends ConditionalFlyweightBinaryOp[SetDifference] with BinarySetOp
type SetDifference struct {
	CondFlyweight
	TermBase
	p0           Term
	p1           Term
	elementsSort Sort
	sort         *Set
}

func NewSetDifference(p0 Term, p1 Term) *SetDifference {
	es := p0.Sort().(*Set).ElementsSort()
	x := &SetDifference{p0: p0, p1: p1, elementsSort: es, sort: NewSet(es)}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*SetDifference) Is_BinarySetOp()      {}
func (*SetDifference) Is_Term()             {}
func (*SetDifference) Is_SetTerm()          {}
func (*SetDifference) Is_BinaryOp()         {}
func (x *SetDifference) P0() Term           { return x.p0 }
func (x *SetDifference) P1() Term           { return x.p1 }
func (x *SetDifference) ElementsSort() Sort { return x.elementsSort }
func (x *SetDifference) Sort() Sort         { return x.sort }
func (*SetDifference) Op() string           { return "\\" }

func (x *SetDifference) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "\\", x.p1)
	})
}

// SetDifferenceObjT: object SetDifference extends PreciseCondFlyweightFactory[(Term, Term), SetDifference]
type SetDifferenceObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *SetDifference]
}

var SetDifferenceObj = &SetDifferenceObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *SetDifference]()}

// Apply: override def apply(v0: (Term, Term))
func (o *SetDifferenceObjT) Apply(v0 rt.Tuple2[Term, Term]) *SetDifference {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSameSorts[*Set](t0, t1)
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): SetDifference
func (*SetDifferenceObjT) ActualCreate(args rt.Tuple2[Term, Term]) *SetDifference {
	return NewSetDifference(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SetDifferenceObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *SetDifference {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SetIn: class SetIn private[terms] (val p0: Term, val p1: Term) extends BooleanTerm with ConditionalFlyweightBinaryOp[SetIn]
type SetIn struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewSetIn(p0 Term, p1 Term) *SetIn {
	x := &SetIn{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*SetIn) Is_Term()        {}
func (*SetIn) Is_BooleanTerm() {}
func (*SetIn) Is_BinaryOp()    {}
func (x *SetIn) P0() Term      { return x.p0 }
func (x *SetIn) P1() Term      { return x.p1 }
func (*SetIn) Sort() Sort      { return Bool }
func (*SetIn) Op() string      { return "in" }

func (x *SetIn) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "in", x.p1)
	})
}

// SetInObjT: object SetIn extends PreciseCondFlyweightFactory[(Term, Term), SetIn]
type SetInObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *SetIn]
}

var SetInObj = &SetInObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *SetIn]()}

// Apply: override def apply(v0: (Term, Term))
func (o *SetInObjT) Apply(v0 rt.Tuple2[Term, Term]) *SetIn {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSort3(t1, func() string { return "second operand" }, "Set", func(s Sort) bool { _, ok := s.(*Set); return ok })
	Utils.AssertSort(t0, func() string { return "first operand" }, t1.Sort().(*Set).ElementsSort())
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): SetIn
func (*SetInObjT) ActualCreate(args rt.Tuple2[Term, Term]) *SetIn {
	return NewSetIn(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SetInObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *SetIn {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SetCardinality: class SetCardinality private[terms] (val p: Term) extends Term with ConditionalFlyweightUnaryOp[SetCardinality]
type SetCardinality struct {
	CondFlyweight
	TermBase
	p Term
}

func NewSetCardinality(p Term) *SetCardinality {
	x := &SetCardinality{p: p}
	x.initCF(x, p)
	x.InitSelf(x)
	return x
}

func (*SetCardinality) Is_Term()     {}
func (*SetCardinality) Is_UnaryOp()  {}
func (x *SetCardinality) Op() string { return UnaryOp_Op(x) }
func (x *SetCardinality) P() Term    { return x.p }
func (*SetCardinality) Sort() Sort   { return Int }

func (x *SetCardinality) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("|%s|", rt.Str(x.p))
	})
}

// SetCardinalityObjT: object SetCardinality extends PreciseCondFlyweightFactory[Term, SetCardinality]
type SetCardinalityObjT struct {
	condFlyweightFactoryBase[Term, *SetCardinality]
}

var SetCardinalityObj = &SetCardinalityObjT{newCondFlyweightFactoryBase[Term, *SetCardinality]()}

// Apply: override def apply(t: Term)
func (o *SetCardinalityObjT) Apply(t Term) *SetCardinality {
	Utils.AssertSort3(t, func() string { return "term" }, "Set", func(s Sort) bool { _, ok := s.(*Set); return ok })
	return cfCreate(o.pool, t, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Term): SetCardinality
func (*SetCardinalityObjT) ActualCreate(args Term) *SetCardinality { return NewSetCardinality(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SetCardinalityObjT) CreateIfNonExistent(args Term) *SetCardinality {
	return cfCreate(o.pool, args, o.ActualCreate)
}

/* Multisets */

// MultisetTerm: sealed trait MultisetTerm extends Term { val elementsSort: Sort; val sort: sorts.Multiset }
type MultisetTerm interface {
	Term
	Is_MultisetTerm()
	ElementsSort() Sort
}

// BinaryMultisetOp: sealed trait BinaryMultisetOp extends MultisetTerm { val p0: Term }
type BinaryMultisetOp interface {
	MultisetTerm
	Is_BinaryMultisetOp()
	P0() Term
}

// EmptyMultiset: class EmptyMultiset private[terms] (val elementsSort: Sort) extends MultisetTerm with Literal with ConditionalFlyweight[Sort, EmptyMultiset]
type EmptyMultiset struct {
	CondFlyweight
	TermBase
	elementsSort Sort
	sort         *Multiset
}

func NewEmptyMultiset(elementsSort Sort) *EmptyMultiset {
	x := &EmptyMultiset{elementsSort: elementsSort, sort: NewMultiset(elementsSort)}
	x.initCF(x, elementsSort)
	x.InitSelf(x)
	return x
}

func (*EmptyMultiset) Is_Term()             {}
func (*EmptyMultiset) Is_MultisetTerm()     {}
func (*EmptyMultiset) Is_Literal()          {}
func (x *EmptyMultiset) ElementsSort() Sort { return x.elementsSort }
func (x *EmptyMultiset) Sort() Sort         { return x.sort }
func (*EmptyMultiset) String() string       { return "Ø" }

// EmptyMultisetObjT: object EmptyMultiset extends PreciseCondFlyweightFactory[Sort, EmptyMultiset]
type EmptyMultisetObjT struct {
	condFlyweightFactoryBase[Sort, *EmptyMultiset]
}

var EmptyMultisetObj = &EmptyMultisetObjT{newCondFlyweightFactoryBase[Sort, *EmptyMultiset]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *EmptyMultisetObjT) Apply(v1 Sort) *EmptyMultiset {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Sort): EmptyMultiset
func (*EmptyMultisetObjT) ActualCreate(args Sort) *EmptyMultiset { return NewEmptyMultiset(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *EmptyMultisetObjT) CreateIfNonExistent(args Sort) *EmptyMultiset {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SingletonMultiset: class SingletonMultiset private[terms] (val p: Term) extends MultisetTerm with ConditionalFlyweight[Term, SingletonMultiset]
type SingletonMultiset struct {
	CondFlyweight
	TermBase
	p            Term
	elementsSort Sort
	sort         *Multiset
}

func NewSingletonMultiset(p Term) *SingletonMultiset {
	es := p.Sort()
	x := &SingletonMultiset{p: p, elementsSort: es, sort: NewMultiset(es)}
	x.initCF(x, p)
	x.InitSelf(x)
	return x
}

func (*SingletonMultiset) Is_Term()             {}
func (*SingletonMultiset) Is_MultisetTerm()     {}
func (x *SingletonMultiset) P() Term            { return x.p }
func (x *SingletonMultiset) ElementsSort() Sort { return x.elementsSort }
func (x *SingletonMultiset) Sort() Sort         { return x.sort }

// String: override lazy val toString = s"{$p}"
func (x *SingletonMultiset) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("{%s}", rt.Str(x.p))
	})
}

// SingletonMultisetObjT: object SingletonMultiset extends PreciseCondFlyweightFactory[Term, SingletonMultiset]
type SingletonMultisetObjT struct {
	condFlyweightFactoryBase[Term, *SingletonMultiset]
}

var SingletonMultisetObj = &SingletonMultisetObjT{newCondFlyweightFactoryBase[Term, *SingletonMultiset]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *SingletonMultisetObjT) Apply(v1 Term) *SingletonMultiset {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Term): SingletonMultiset
func (*SingletonMultisetObjT) ActualCreate(args Term) *SingletonMultiset {
	return NewSingletonMultiset(args)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SingletonMultisetObjT) CreateIfNonExistent(args Term) *SingletonMultiset {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MultisetAdd: class MultisetAdd private[terms] (val p0: Term, val p1: Term) extends BinaryMultisetOp with ConditionalFlyweightBinaryOp[MultisetAdd]
type MultisetAdd struct {
	CondFlyweight
	TermBase
	p0           Term
	p1           Term
	elementsSort Sort
	sort         *Multiset
}

func NewMultisetAdd(p0 Term, p1 Term) *MultisetAdd {
	es := p0.Sort().(*Multiset).ElementsSort()
	x := &MultisetAdd{p0: p0, p1: p1, elementsSort: es, sort: NewMultiset(es)}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*MultisetAdd) Is_BinaryMultisetOp() {}
func (*MultisetAdd) Is_Term()             {}
func (*MultisetAdd) Is_MultisetTerm()     {}
func (*MultisetAdd) Is_BinaryOp()         {}
func (x *MultisetAdd) P0() Term           { return x.p0 }
func (x *MultisetAdd) P1() Term           { return x.p1 }
func (x *MultisetAdd) ElementsSort() Sort { return x.elementsSort }
func (x *MultisetAdd) Sort() Sort         { return x.sort }
func (*MultisetAdd) Op() string           { return "+" }

func (x *MultisetAdd) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "+", x.p1)
	})
}

// MultisetAddObjT: object MultisetAdd extends PreciseCondFlyweightFactory[(Term, Term), MultisetAdd]
type MultisetAddObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *MultisetAdd]
}

var MultisetAddObj = &MultisetAddObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *MultisetAdd]()}

// Apply: override def apply(v0: (Term, Term))
func (o *MultisetAddObjT) Apply(v0 rt.Tuple2[Term, Term]) *MultisetAdd {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSort3(t0, func() string { return "first operand" }, "Multiset", func(s Sort) bool { _, ok := s.(*Multiset); return ok })
	Utils.AssertSort(t1, func() string { return "second operand" }, t0.Sort().(*Multiset).ElementsSort())
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): MultisetAdd
func (*MultisetAddObjT) ActualCreate(args rt.Tuple2[Term, Term]) *MultisetAdd {
	return NewMultisetAdd(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MultisetAddObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *MultisetAdd {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MultisetUnion: class MultisetUnion private[terms] (val p0: Term, val p1: Term) extends BinaryMultisetOp with ConditionalFlyweightBinaryOp[MultisetUnion]
type MultisetUnion struct {
	CondFlyweight
	TermBase
	p0           Term
	p1           Term
	elementsSort Sort
	sort         *Multiset
}

func NewMultisetUnion(p0 Term, p1 Term) *MultisetUnion {
	es := p0.Sort().(*Multiset).ElementsSort()
	x := &MultisetUnion{p0: p0, p1: p1, elementsSort: es, sort: NewMultiset(es)}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*MultisetUnion) Is_BinaryMultisetOp() {}
func (*MultisetUnion) Is_Term()             {}
func (*MultisetUnion) Is_MultisetTerm()     {}
func (*MultisetUnion) Is_BinaryOp()         {}
func (x *MultisetUnion) P0() Term           { return x.p0 }
func (x *MultisetUnion) P1() Term           { return x.p1 }
func (x *MultisetUnion) ElementsSort() Sort { return x.elementsSort }
func (x *MultisetUnion) Sort() Sort         { return x.sort }
func (*MultisetUnion) Op() string           { return "∪" }

func (x *MultisetUnion) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "∪", x.p1)
	})
}

// MultisetUnionObjT: object MultisetUnion extends PreciseCondFlyweightFactory[(Term, Term), MultisetUnion]
type MultisetUnionObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *MultisetUnion]
}

var MultisetUnionObj = &MultisetUnionObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *MultisetUnion]()}

// Apply: override def apply(v0: (Term, Term))
func (o *MultisetUnionObjT) Apply(v0 rt.Tuple2[Term, Term]) *MultisetUnion {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSameSorts[*Multiset](t0, t1)
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): MultisetUnion
func (*MultisetUnionObjT) ActualCreate(args rt.Tuple2[Term, Term]) *MultisetUnion {
	return NewMultisetUnion(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MultisetUnionObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *MultisetUnion {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MultisetIntersection: class MultisetIntersection private[terms] (val p0: Term, val p1: Term) extends BinaryMultisetOp with ConditionalFlyweightBinaryOp[MultisetIntersection]
type MultisetIntersection struct {
	CondFlyweight
	TermBase
	p0           Term
	p1           Term
	elementsSort Sort
	sort         *Multiset
}

func NewMultisetIntersection(p0 Term, p1 Term) *MultisetIntersection {
	es := p0.Sort().(*Multiset).ElementsSort()
	x := &MultisetIntersection{p0: p0, p1: p1, elementsSort: es, sort: NewMultiset(es)}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*MultisetIntersection) Is_BinaryMultisetOp() {}
func (*MultisetIntersection) Is_Term()             {}
func (*MultisetIntersection) Is_MultisetTerm()     {}
func (*MultisetIntersection) Is_BinaryOp()         {}
func (x *MultisetIntersection) P0() Term           { return x.p0 }
func (x *MultisetIntersection) P1() Term           { return x.p1 }
func (x *MultisetIntersection) ElementsSort() Sort { return x.elementsSort }
func (x *MultisetIntersection) Sort() Sort         { return x.sort }
func (*MultisetIntersection) Op() string           { return "∩" }

func (x *MultisetIntersection) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "∩", x.p1)
	})
}

// MultisetIntersectionObjT: object MultisetIntersection extends PreciseCondFlyweightFactory[(Term, Term), MultisetIntersection]
type MultisetIntersectionObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *MultisetIntersection]
}

var MultisetIntersectionObj = &MultisetIntersectionObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *MultisetIntersection]()}

// Apply: override def apply(v0: (Term, Term))
func (o *MultisetIntersectionObjT) Apply(v0 rt.Tuple2[Term, Term]) *MultisetIntersection {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSameSorts[*Multiset](t0, t1)
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): MultisetIntersection
func (*MultisetIntersectionObjT) ActualCreate(args rt.Tuple2[Term, Term]) *MultisetIntersection {
	return NewMultisetIntersection(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MultisetIntersectionObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *MultisetIntersection {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MultisetSubset: class MultisetSubset private[terms] (val p0: Term, val p1: Term) extends BooleanTerm with ConditionalFlyweightBinaryOp[MultisetSubset]
type MultisetSubset struct {
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewMultisetSubset(p0 Term, p1 Term) *MultisetSubset {
	x := &MultisetSubset{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*MultisetSubset) Is_Term()        {}
func (*MultisetSubset) Is_BooleanTerm() {}
func (*MultisetSubset) Is_BinaryOp()    {}
func (x *MultisetSubset) P0() Term      { return x.p0 }
func (x *MultisetSubset) P1() Term      { return x.p1 }
func (*MultisetSubset) Sort() Sort      { return Bool }
func (*MultisetSubset) Op() string      { return "⊂" }

func (x *MultisetSubset) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "⊂", x.p1)
	})
}

// MultisetSubsetObjT: object MultisetSubset extends PreciseCondFlyweightFactory[(Term, Term), MultisetSubset]
type MultisetSubsetObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *MultisetSubset]
}

var MultisetSubsetObj = &MultisetSubsetObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *MultisetSubset]()}

// Apply: override def apply(v0: (Term, Term))
func (o *MultisetSubsetObjT) Apply(v0 rt.Tuple2[Term, Term]) *MultisetSubset {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSameSorts[*Multiset](t0, t1)
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): MultisetSubset
func (*MultisetSubsetObjT) ActualCreate(args rt.Tuple2[Term, Term]) *MultisetSubset {
	return NewMultisetSubset(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MultisetSubsetObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *MultisetSubset {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MultisetDifference: class MultisetDifference private[terms] (val p0: Term, val p1: Term) extends BinaryMultisetOp with ConditionalFlyweightBinaryOp[MultisetDifference]
type MultisetDifference struct {
	CondFlyweight
	TermBase
	p0           Term
	p1           Term
	elementsSort Sort
	sort         *Multiset
}

func NewMultisetDifference(p0 Term, p1 Term) *MultisetDifference {
	es := p0.Sort().(*Multiset).ElementsSort()
	x := &MultisetDifference{p0: p0, p1: p1, elementsSort: es, sort: NewMultiset(es)}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*MultisetDifference) Is_BinaryMultisetOp() {}
func (*MultisetDifference) Is_Term()             {}
func (*MultisetDifference) Is_MultisetTerm()     {}
func (*MultisetDifference) Is_BinaryOp()         {}
func (x *MultisetDifference) P0() Term           { return x.p0 }
func (x *MultisetDifference) P1() Term           { return x.p1 }
func (x *MultisetDifference) ElementsSort() Sort { return x.elementsSort }
func (x *MultisetDifference) Sort() Sort         { return x.sort }
func (*MultisetDifference) Op() string           { return "\\" }

func (x *MultisetDifference) String() string {
	return x.toString.Get(func() string {
		return binaryOpString(x.p0, "\\", x.p1)
	})
}

// MultisetDifferenceObjT: object MultisetDifference extends PreciseCondFlyweightFactory[(Term, Term), MultisetDifference]
type MultisetDifferenceObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *MultisetDifference]
}

var MultisetDifferenceObj = &MultisetDifferenceObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *MultisetDifference]()}

// Apply: override def apply(v0: (Term, Term))
func (o *MultisetDifferenceObjT) Apply(v0 rt.Tuple2[Term, Term]) *MultisetDifference {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSameSorts[*Multiset](t0, t1)
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): MultisetDifference
func (*MultisetDifferenceObjT) ActualCreate(args rt.Tuple2[Term, Term]) *MultisetDifference {
	return NewMultisetDifference(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MultisetDifferenceObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *MultisetDifference {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MultisetCardinality: class MultisetCardinality private[terms] (val p: Term) extends Term with ConditionalFlyweightUnaryOp[MultisetCardinality]
type MultisetCardinality struct {
	CondFlyweight
	TermBase
	p Term
}

func NewMultisetCardinality(p Term) *MultisetCardinality {
	x := &MultisetCardinality{p: p}
	x.initCF(x, p)
	x.InitSelf(x)
	return x
}

func (*MultisetCardinality) Is_Term()     {}
func (*MultisetCardinality) Is_UnaryOp()  {}
func (x *MultisetCardinality) Op() string { return UnaryOp_Op(x) }
func (x *MultisetCardinality) P() Term    { return x.p }
func (*MultisetCardinality) Sort() Sort   { return Int }

func (x *MultisetCardinality) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("|%s|", rt.Str(x.p))
	})
}

// MultisetCardinalityObjT: object MultisetCardinality extends PreciseCondFlyweightFactory[Term, MultisetCardinality]
type MultisetCardinalityObjT struct {
	condFlyweightFactoryBase[Term, *MultisetCardinality]
}

var MultisetCardinalityObj = &MultisetCardinalityObjT{newCondFlyweightFactoryBase[Term, *MultisetCardinality]()}

// Apply: override def apply(t: Term)
func (o *MultisetCardinalityObjT) Apply(t Term) *MultisetCardinality {
	Utils.AssertSort3(t, func() string { return "term" }, "Multiset", func(s Sort) bool { _, ok := s.(*Multiset); return ok })
	return cfCreate(o.pool, t, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Term): MultisetCardinality
func (*MultisetCardinalityObjT) ActualCreate(args Term) *MultisetCardinality {
	return NewMultisetCardinality(args)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MultisetCardinalityObjT) CreateIfNonExistent(args Term) *MultisetCardinality {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MultisetCount: class MultisetCount private[terms] (val p0: Term, val p1: Term) extends Term with ConditionalFlyweightBinaryOp[MultisetCount]
type MultisetCount struct {
	CondFlyweight
	TermBase
	p0   Term
	p1   Term
	sort Sort
}

func NewMultisetCount(p0 Term, p1 Term) *MultisetCount {
	x := &MultisetCount{p0: p0, p1: p1, sort: Int}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*MultisetCount) Is_Term()     {}
func (*MultisetCount) Is_BinaryOp() {}
func (x *MultisetCount) Op() string { return BinaryOp_Op(x) }
func (x *MultisetCount) P0() Term   { return x.p0 }
func (x *MultisetCount) P1() Term   { return x.p1 }
func (x *MultisetCount) Sort() Sort { return Int }

// String: override lazy val toString = s"$p0($p1)"
func (x *MultisetCount) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("%s(%s)", rt.Str(x.p0), rt.Str(x.p1))
	})
}

// MultisetCountObjT: object MultisetCount extends PreciseCondFlyweightFactory[(Term, Term), MultisetCount]
type MultisetCountObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *MultisetCount]
}

var MultisetCountObj = &MultisetCountObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *MultisetCount]()}

// Apply: override def apply(v0: (Term, Term))
func (o *MultisetCountObjT) Apply(v0 rt.Tuple2[Term, Term]) *MultisetCount {
	ms, el := v0.F1, v0.F2
	Utils.AssertSort3(ms, func() string { return "first operand" }, "Multiset", func(s Sort) bool { _, ok := s.(*Multiset); return ok })
	Utils.AssertSort(el, func() string { return "second operand" }, ms.Sort().(*Multiset).ElementsSort())
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): MultisetCount
func (*MultisetCountObjT) ActualCreate(args rt.Tuple2[Term, Term]) *MultisetCount {
	return NewMultisetCount(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MultisetCountObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *MultisetCount {
	return cfCreate(o.pool, args, o.ActualCreate)
}

/* Maps */

// MapTerm: sealed trait MapTerm extends Term { val keySort: Sort; val valueSort: Sort; val sort: sorts.Map }
type MapTerm interface {
	Term
	Is_MapTerm()
	KeySort() Sort
	ValueSort() Sort
}

// EmptyMap: class EmptyMap private[terms] (val keySort: Sort, val valueSort: Sort) extends MapTerm with Literal with ConditionalFlyweight[(Sort, Sort), EmptyMap]
type EmptyMap struct {
	CondFlyweight
	TermBase
	keySort   Sort
	valueSort Sort
	sort      *Map
}

func NewEmptyMap(keySort Sort, valueSort Sort) *EmptyMap {
	x := &EmptyMap{keySort: keySort, valueSort: valueSort, sort: NewMap(keySort, valueSort)}
	x.initCF(x, rt.Tuple2[Sort, Sort]{F1: keySort, F2: valueSort})
	x.InitSelf(x)
	return x
}

func (*EmptyMap) Is_Term()          {}
func (*EmptyMap) Is_MapTerm()       {}
func (*EmptyMap) Is_Literal()       {}
func (x *EmptyMap) KeySort() Sort   { return x.keySort }
func (x *EmptyMap) ValueSort() Sort { return x.valueSort }
func (x *EmptyMap) Sort() Sort      { return x.sort }
func (*EmptyMap) String() string    { return "Ø" }

// EmptyMapObjT: object EmptyMap extends PreciseCondFlyweightFactory[(Sort, Sort), EmptyMap]
type EmptyMapObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Sort, Sort], *EmptyMap]
}

var EmptyMapObj = &EmptyMapObjT{newCondFlyweightFactoryBase[rt.Tuple2[Sort, Sort], *EmptyMap]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *EmptyMapObjT) Apply(v1 rt.Tuple2[Sort, Sort]) *EmptyMap {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Sort, Sort)): EmptyMap
func (*EmptyMapObjT) ActualCreate(args rt.Tuple2[Sort, Sort]) *EmptyMap {
	return NewEmptyMap(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *EmptyMapObjT) CreateIfNonExistent(args rt.Tuple2[Sort, Sort]) *EmptyMap {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MapLookup: class MapLookup private[terms] (val base: Term, val key: Term) extends Term with ConditionalFlyweightBinaryOp[MapLookup]
type MapLookup struct {
	CondFlyweight
	TermBase
	base Term
	key  Term
	sort Sort
}

func NewMapLookup(base Term, key Term) *MapLookup {
	x := &MapLookup{base: base, key: key, sort: base.Sort().(*Map).ValueSort()}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: base, F2: key})
	x.InitSelf(x)
	return x
}

func (*MapLookup) Is_Term()     {}
func (*MapLookup) Is_BinaryOp() {}
func (x *MapLookup) Op() string { return BinaryOp_Op(x) }
func (x *MapLookup) Base() Term { return x.base }
func (x *MapLookup) Key() Term  { return x.key }
func (x *MapLookup) P0() Term   { return x.base }
func (x *MapLookup) P1() Term   { return x.key }
func (x *MapLookup) Sort() Sort { return x.sort }

// String: override lazy val toString = s"$p0[$p1]"
func (x *MapLookup) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("%s[%s]", rt.Str(x.P0()), rt.Str(x.P1()))
	})
}

// MapLookupObjT: object MapLookup extends PreciseCondFlyweightFactory[(Term, Term), MapLookup]
type MapLookupObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *MapLookup]
}

var MapLookupObj = &MapLookupObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *MapLookup]()}

// Apply: override def apply(v0: (Term, Term))
func (o *MapLookupObjT) Apply(v0 rt.Tuple2[Term, Term]) *MapLookup {
	t0, t1 := v0.F1, v0.F2
	Utils.AssertSort3(t0, func() string { return "first operand" }, "Map", func(s Sort) bool { _, ok := s.(*Map); return ok })
	Utils.AssertSort(t1, func() string { return "second operand" }, t0.Sort().(*Map).KeySort())
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): MapLookup
func (*MapLookupObjT) ActualCreate(args rt.Tuple2[Term, Term]) *MapLookup {
	return NewMapLookup(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MapLookupObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *MapLookup {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MapCardinality: class MapCardinality private[terms] (val p: Term) extends Term with ConditionalFlyweightUnaryOp[MapCardinality]
type MapCardinality struct {
	CondFlyweight
	TermBase
	p Term
}

func NewMapCardinality(p Term) *MapCardinality {
	x := &MapCardinality{p: p}
	x.initCF(x, p)
	x.InitSelf(x)
	return x
}

func (*MapCardinality) Is_Term()     {}
func (*MapCardinality) Is_UnaryOp()  {}
func (x *MapCardinality) Op() string { return UnaryOp_Op(x) }
func (x *MapCardinality) P() Term    { return x.p }
func (*MapCardinality) Sort() Sort   { return Int }

func (x *MapCardinality) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("|%s|", rt.Str(x.p))
	})
}

// MapCardinalityObjT: object MapCardinality extends PreciseCondFlyweightFactory[Term, MapCardinality]
type MapCardinalityObjT struct {
	condFlyweightFactoryBase[Term, *MapCardinality]
}

var MapCardinalityObj = &MapCardinalityObjT{newCondFlyweightFactoryBase[Term, *MapCardinality]()}

// Apply: override def apply(t: Term): MapCardinality
func (o *MapCardinalityObjT) Apply(t Term) *MapCardinality {
	Utils.AssertSort3(t, func() string { return "term" }, "Map", func(s Sort) bool { _, ok := s.(*Map); return ok })
	return cfCreate(o.pool, t, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Term): MapCardinality
func (*MapCardinalityObjT) ActualCreate(args Term) *MapCardinality { return NewMapCardinality(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MapCardinalityObjT) CreateIfNonExistent(args Term) *MapCardinality {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MapUpdate: class MapUpdate private[terms] (val base: Term, val key: Term, val value: Term) extends MapTerm with ConditionalFlyweight[(Term, Term, Term), MapUpdate]
type MapUpdate struct {
	CondFlyweight
	TermBase
	base      Term
	key       Term
	value     Term
	sort      *Map
	keySort   Sort
	valueSort Sort
}

func NewMapUpdate(base Term, key Term, value Term) *MapUpdate {
	srt := base.Sort().(*Map)
	x := &MapUpdate{base: base, key: key, value: value, sort: srt, keySort: srt.KeySort(), valueSort: srt.ValueSort()}
	x.initCF(x, rt.Tuple3[Term, Term, Term]{F1: base, F2: key, F3: value})
	x.InitSelf(x)
	return x
}

func (*MapUpdate) Is_Term()          {}
func (*MapUpdate) Is_MapTerm()       {}
func (x *MapUpdate) Base() Term      { return x.base }
func (x *MapUpdate) Key() Term       { return x.key }
func (x *MapUpdate) Value() Term     { return x.value }
func (x *MapUpdate) KeySort() Sort   { return x.keySort }
func (x *MapUpdate) ValueSort() Sort { return x.valueSort }
func (x *MapUpdate) Sort() Sort      { return x.sort }

// MapUpdateObjT: object MapUpdate extends PreciseCondFlyweightFactory[(Term, Term, Term), MapUpdate]
type MapUpdateObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[Term, Term, Term], *MapUpdate]
}

var MapUpdateObj = &MapUpdateObjT{newCondFlyweightFactoryBase[rt.Tuple3[Term, Term, Term], *MapUpdate]()}

// Apply: override def apply(v0: (Term, Term, Term)): MapUpdate
func (o *MapUpdateObjT) Apply(v0 rt.Tuple3[Term, Term, Term]) *MapUpdate {
	t0, t1, t2 := v0.F1, v0.F2, v0.F3
	Utils.AssertSort3(t0, func() string { return "first operand" }, "Map", func(s Sort) bool { _, ok := s.(*Map); return ok })
	Utils.AssertSort(t1, func() string { return "second operand" }, t0.Sort().(*Map).KeySort())
	Utils.AssertSort(t2, func() string { return "third operand" }, t0.Sort().(*Map).ValueSort())
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term, Term)): MapUpdate
func (*MapUpdateObjT) ActualCreate(args rt.Tuple3[Term, Term, Term]) *MapUpdate {
	return NewMapUpdate(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MapUpdateObjT) CreateIfNonExistent(args rt.Tuple3[Term, Term, Term]) *MapUpdate {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MapDomain: class MapDomain private[terms] (val p: Term) extends SetTerm with ConditionalFlyweightUnaryOp[MapDomain]
type MapDomain struct {
	CondFlyweight
	TermBase
	p            Term
	elementsSort Sort
	sort         *Set
}

func NewMapDomain(p Term) *MapDomain {
	es := p.Sort().(*Map).KeySort()
	x := &MapDomain{p: p, elementsSort: es, sort: NewSet(es)}
	x.initCF(x, p)
	x.InitSelf(x)
	return x
}

func (*MapDomain) Is_Term()             {}
func (*MapDomain) Is_SetTerm()          {}
func (*MapDomain) Is_UnaryOp()          {}
func (x *MapDomain) Op() string         { return UnaryOp_Op(x) }
func (x *MapDomain) P() Term            { return x.p }
func (x *MapDomain) ElementsSort() Sort { return x.elementsSort }
func (x *MapDomain) Sort() Sort         { return x.sort }

// String: override lazy val toString = s"domain($p)"
func (x *MapDomain) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("domain(%s)", rt.Str(x.p))
	})
}

// MapDomainObjT: object MapDomain extends PreciseCondFlyweightFactory[Term, MapDomain]
type MapDomainObjT struct {
	condFlyweightFactoryBase[Term, *MapDomain]
}

var MapDomainObj = &MapDomainObjT{newCondFlyweightFactoryBase[Term, *MapDomain]()}

// Apply: override def apply(t0: Term)
func (o *MapDomainObjT) Apply(t0 Term) *MapDomain {
	Utils.AssertSort3(t0, func() string { return "term" }, "Map", func(s Sort) bool { _, ok := s.(*Map); return ok })
	return cfCreate(o.pool, t0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Term): MapDomain
func (*MapDomainObjT) ActualCreate(args Term) *MapDomain { return NewMapDomain(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MapDomainObjT) CreateIfNonExistent(args Term) *MapDomain {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MapRange: class MapRange private[terms] (val p: Term) extends SetTerm with ConditionalFlyweightUnaryOp[MapRange]
type MapRange struct {
	CondFlyweight
	TermBase
	p            Term
	elementsSort Sort
	sort         *Set
}

func NewMapRange(p Term) *MapRange {
	es := p.Sort().(*Map).ValueSort()
	x := &MapRange{p: p, elementsSort: es, sort: NewSet(es)}
	x.initCF(x, p)
	x.InitSelf(x)
	return x
}

func (*MapRange) Is_Term()             {}
func (*MapRange) Is_SetTerm()          {}
func (*MapRange) Is_UnaryOp()          {}
func (x *MapRange) Op() string         { return UnaryOp_Op(x) }
func (x *MapRange) P() Term            { return x.p }
func (x *MapRange) ElementsSort() Sort { return x.elementsSort }
func (x *MapRange) Sort() Sort         { return x.sort }

// String: override lazy val toString = s"range($p)"
func (x *MapRange) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("range(%s)", rt.Str(x.p))
	})
}

// MapRangeObjT: object MapRange extends PreciseCondFlyweightFactory[Term, MapRange]
type MapRangeObjT struct {
	condFlyweightFactoryBase[Term, *MapRange]
}

var MapRangeObj = &MapRangeObjT{newCondFlyweightFactoryBase[Term, *MapRange]()}

// Apply: override def apply(t0: Term)
func (o *MapRangeObjT) Apply(t0 Term) *MapRange {
	Utils.AssertSort3(t0, func() string { return "term" }, "Map", func(s Sort) bool { _, ok := s.(*Map); return ok })
	return cfCreate(o.pool, t0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Term): MapRange
func (*MapRangeObjT) ActualCreate(args Term) *MapRange { return NewMapRange(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MapRangeObjT) CreateIfNonExistent(args Term) *MapRange {
	return cfCreate(o.pool, args, o.ActualCreate)
}

/* Snapshots */

// SnapshotTerm: sealed trait SnapshotTerm extends Term { val sort = sorts.Snap }
type SnapshotTerm interface {
	Term
	Is_SnapshotTerm()
}

// Combine: class Combine(val p0: Term, val p1: Term) extends SnapshotTerm with ConditionalFlyweightBinaryOp[Combine]
type Combine struct {
 sourceCombine *sourceSnapshotCombineOwner
	CondFlyweight
	TermBase
	p0 Term
	p1 Term
}

func NewCombine(p0 Term, p1 Term) *Combine { sourceTermNativeGuard(p0);sourceTermNativeGuard(p1);
	Utils.AssertSort(p0, func() string { return "first operand" }, Snap)
	Utils.AssertSort(p1, func() string { return "second operand" }, Snap)
	x := &Combine{p0: p0, p1: p1}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: p0, F2: p1})
	x.InitSelf(x)
	return x
}

func (*Combine) Is_Term()         {}
func (*Combine) Is_SnapshotTerm() {}
func (*Combine) Is_BinaryOp()     {}
func (x *Combine) Op() string { if x.sourceCombine!=nil{v,k:=sourceSnapshotCombineOp(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Combine op"})};return v};return BinaryOp_Op(x) }
func (x *Combine) P0() Term { if x.sourceCombine!=nil&&!sourceSnapshotCombineKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Combine owner"})};return x.p0 }
func (x *Combine) P1() Term { if x.sourceCombine!=nil&&!sourceSnapshotCombineKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Combine owner"})};return x.p1 }
func (x *Combine) Sort() Sort { if x.sourceCombine!=nil{if !sourceSnapshotCombineKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Combine owner"})};return x.sourceCombine.sort};return Snap }

// String: override lazy val toString = s"($p0, $p1)"
func (x *Combine) String() string {
 if x.sourceCombine!=nil{v,k:=sourceSnapshotCombineString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Combine String"})};return v}
	return x.toString.Get(func() string {
		return fmt.Sprintf("(%s, %s)", rt.Str(x.p0), rt.Str(x.p1))
	})
}

// CombineObjT: object Combine extends CondFlyweightTermFactory[(Term, Term), Combine]
type CombineObjT struct {
 sourceModule *sourceSelectedFactoryOwner
 sourceNativeCombine bool
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *Combine]
}

var CombineObj = &CombineObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *Combine]()}

// Apply: override def apply(v0: (Term, Term)) = createIfNonExistent(v0._1.convert(sorts.Snap), v0._2.convert(sorts.Snap))
func (o *CombineObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {o.requireOrdinaryCombine();sourceTermNativeGuard(v0.F1);sourceTermNativeGuard(v0.F2);
	return cfCreate(o.pool, rt.Tuple2[Term, Term]{F1: v0.F1.Convert(Snap), F2: v0.F2.Convert(Snap)}, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): Combine
func (o *CombineObjT) ActualCreate(args rt.Tuple2[Term, Term]) *Combine {o.requireOrdinaryCombine();
	return NewCombine(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *CombineObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *Combine {o.requireOrdinaryCombine();sourceTermNativeGuard(args.F1);sourceTermNativeGuard(args.F2);
	return cfCreate(o.pool, args, o.ActualCreate)
}

// First: class First(val p: Term) extends SnapshotTerm with ConditionalFlyweightUnaryOp[First]
type First struct {
 sourceProjection *sourceSnapshotProjectionOwner
	CondFlyweight
	TermBase
	p Term
}

func NewFirst(p Term) *First { sourceTermNativeGuard(p);
	Utils.AssertSort(p, func() string { return "term" }, Snap)
	x := &First{p: p}
	x.initCF(x, p)
	x.InitSelf(x)
	return x
}

func (*First) Is_Term()         {}
func (*First) Is_SnapshotTerm() {}
func (*First) Is_UnaryOp()      {}
func (x *First) Op() string { if x.sourceProjection!=nil{v,k:=sourceSnapshotProjectionOp(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected First op"})};return v};return UnaryOp_Op(x) }
func (x *First) P() Term { if x.sourceProjection!=nil&&!sourceSnapshotProjectionKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected First owner"})};return x.p }
func (x *First) Sort() Sort { if x.sourceProjection!=nil{if !sourceSnapshotProjectionKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected First owner"})};return x.sourceProjection.sort};return Snap }

// String: UnaryOp.toString = s"$op($p)"
func (x *First) String() string {
 if x.sourceProjection!=nil{v,k:=sourceSnapshotProjectionString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected First String"})};return v}
	return x.toString.Get(func() string { return UnaryOp_String[Term](x) })
}

// FirstObjT: object First extends CondFlyweightTermFactory[Term, First]
type FirstObjT struct {
 sourceModule *sourceSelectedFactoryOwner
 sourceNativeProjection bool
	condFlyweightFactoryBase[Term, *First]
}

var FirstObj = &FirstObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[Term, *First]()}

// Apply: override def apply(t: Term)
func (o *FirstObjT) Apply(t Term) Term { o.requireOrdinaryProjection();sourceTermNativeGuard(t);
	if c, ok := t.(*Combine); ok {
		return c.P0()
	}
	return cfCreate(o.pool, t, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Term): First
func (o *FirstObjT) ActualCreate(args Term) *First { o.requireOrdinaryProjection();return NewFirst(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *FirstObjT) CreateIfNonExistent(args Term) *First { o.requireOrdinaryProjection();sourceTermNativeGuard(args);
	return cfCreate(o.pool, args, o.ActualCreate)
}

// Second: class Second(val p: Term) extends SnapshotTerm with ConditionalFlyweightUnaryOp[Second]
type Second struct {
 sourceProjection *sourceSnapshotProjectionOwner
	CondFlyweight
	TermBase
	p Term
}

func NewSecond(p Term) *Second { sourceTermNativeGuard(p);
	Utils.AssertSort(p, func() string { return "term" }, Snap)
	x := &Second{p: p}
	x.initCF(x, p)
	x.InitSelf(x)
	return x
}

func (*Second) Is_Term()         {}
func (*Second) Is_SnapshotTerm() {}
func (*Second) Is_UnaryOp()      {}
func (x *Second) Op() string { if x.sourceProjection!=nil{v,k:=sourceSnapshotProjectionOp(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Second op"})};return v};return UnaryOp_Op(x) }
func (x *Second) P() Term { if x.sourceProjection!=nil&&!sourceSnapshotProjectionKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Second owner"})};return x.p }
func (x *Second) Sort() Sort { if x.sourceProjection!=nil{if !sourceSnapshotProjectionKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Second owner"})};return x.sourceProjection.sort};return Snap }

// String: UnaryOp.toString = s"$op($p)"
func (x *Second) String() string {
 if x.sourceProjection!=nil{v,k:=sourceSnapshotProjectionString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Second String"})};return v}
	return x.toString.Get(func() string { return UnaryOp_String[Term](x) })
}

// SecondObjT: object Second extends CondFlyweightTermFactory[Term, Second]
type SecondObjT struct {
 sourceModule *sourceSelectedFactoryOwner
 sourceNativeProjection bool
	condFlyweightFactoryBase[Term, *Second]
}

var SecondObj = &SecondObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[Term, *Second]()}

// Apply: override def apply(t: Term)
func (o *SecondObjT) Apply(t Term) Term { o.requireOrdinaryProjection();sourceTermNativeGuard(t);
	if c, ok := t.(*Combine); ok {
		return c.P1()
	}
	return cfCreate(o.pool, t, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Term): Second
func (o *SecondObjT) ActualCreate(args Term) *Second { o.requireOrdinaryProjection();return NewSecond(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SecondObjT) CreateIfNonExistent(args Term) *Second { o.requireOrdinaryProjection();sourceTermNativeGuard(args);
	return cfCreate(o.pool, args, o.ActualCreate)
}

/* Quantified permissions */

// Lookup: class Lookup(val field: String, val fvf: Term, val at: Term) extends Term with ConditionalFlyweight[(String, Term, Term), Lookup]
type Lookup struct {
	CondFlyweight
	TermBase
	field string
	fvf   Term
	at    Term
	sort  Sort
}

func NewLookup(field string, fvf Term, at Term) *Lookup {
	Utils.AssertSort3(fvf, func() string { return "field value function" }, "FieldValueFunction", func(s Sort) bool { _, ok := s.(*FieldValueFunction); return ok })
	Utils.AssertSort(at, func() string { return "receiver" }, Ref)
	x := &Lookup{field: field, fvf: fvf, at: at, sort: fvf.Sort().(*FieldValueFunction).CodomainSort()}
	x.initCF(x, rt.Tuple3[string, Term, Term]{F1: field, F2: fvf, F3: at})
	x.InitSelf(x)
	return x
}

func (*Lookup) Is_Term()        {}
func (x *Lookup) Field() string { return x.field }
func (x *Lookup) Fvf() Term     { return x.fvf }
func (x *Lookup) At() Term      { return x.at }
func (x *Lookup) Sort() Sort    { return x.sort }

// LookupObjT: object Lookup extends PreciseCondFlyweightFactory[(String, Term, Term), Lookup]
type LookupObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[string, Term, Term], *Lookup]
}

var LookupObj = &LookupObjT{newCondFlyweightFactoryBase[rt.Tuple3[string, Term, Term], *Lookup]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *LookupObjT) Apply(v1 rt.Tuple3[string, Term, Term]) *Lookup {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (String, Term, Term)): Lookup
func (*LookupObjT) ActualCreate(args rt.Tuple3[string, Term, Term]) *Lookup {
	return NewLookup(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *LookupObjT) CreateIfNonExistent(args rt.Tuple3[string, Term, Term]) *Lookup {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// PermLookup: class PermLookup(val field: String, val pm: Term, val at: Term) extends Term with ConditionalFlyweight[(String, Term, Term), PermLookup]
type PermLookup struct {
	CondFlyweight
	TermBase
	field string
	pm    Term
	at    Term
}

func NewPermLookup(field string, pm Term, at Term) *PermLookup {
	Utils.AssertSort3(pm, func() string { return "field perm function" }, "FieldPermFunction", func(s Sort) bool { _, ok := s.(*FieldPermFunction); return ok })
	Utils.AssertSort(at, func() string { return "receiver" }, Ref)
	x := &PermLookup{field: field, pm: pm, at: at}
	x.initCF(x, rt.Tuple3[string, Term, Term]{F1: field, F2: pm, F3: at})
	x.InitSelf(x)
	return x
}

func (*PermLookup) Is_Term()        {}
func (x *PermLookup) Field() string { return x.field }
func (x *PermLookup) Pm() Term      { return x.pm }
func (x *PermLookup) At() Term      { return x.at }
func (*PermLookup) Sort() Sort      { return Perm }

// PermLookupObjT: object PermLookup extends PreciseCondFlyweightFactory[(String, Term, Term), PermLookup]
type PermLookupObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[string, Term, Term], *PermLookup]
}

var PermLookupObj = &PermLookupObjT{newCondFlyweightFactoryBase[rt.Tuple3[string, Term, Term], *PermLookup]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *PermLookupObjT) Apply(v1 rt.Tuple3[string, Term, Term]) *PermLookup {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (String, Term, Term)): PermLookup
func (*PermLookupObjT) ActualCreate(args rt.Tuple3[string, Term, Term]) *PermLookup {
	return NewPermLookup(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *PermLookupObjT) CreateIfNonExistent(args rt.Tuple3[string, Term, Term]) *PermLookup {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// Domain: class Domain(val field: String, val fvf: Term) extends SetTerm with ConditionalFlyweight[(String, Term), Domain]
type Domain struct {
	CondFlyweight
	TermBase
	field        string
	fvf          Term
	elementsSort Sort
	sort         *Set
}

func NewDomain(field string, fvf Term) *Domain {
	Utils.AssertSort3(fvf, func() string { return "field value function" }, "FieldValueFunction", func(s Sort) bool { _, ok := s.(*FieldValueFunction); return ok })
	x := &Domain{field: field, fvf: fvf, elementsSort: Ref, sort: NewSet(Ref)}
	x.initCF(x, rt.Tuple2[string, Term]{F1: field, F2: fvf})
	x.InitSelf(x)
	return x
}

func (*Domain) Is_Term()             {}
func (*Domain) Is_SetTerm()          {}
func (x *Domain) Field() string      { return x.field }
func (x *Domain) Fvf() Term          { return x.fvf }
func (x *Domain) ElementsSort() Sort { return x.elementsSort }
func (x *Domain) Sort() Sort         { return x.sort }

// DomainObjT: object Domain extends CondFlyweightTermFactory[(String, Term), Domain]
type DomainObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[string, Term], *Domain]
}

var DomainObj = &DomainObjT{newCondFlyweightFactoryBase[rt.Tuple2[string, Term], *Domain]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *DomainObjT) Apply(v1 rt.Tuple2[string, Term]) Term {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (String, Term)): Domain
func (*DomainObjT) ActualCreate(args rt.Tuple2[string, Term]) *Domain {
	return NewDomain(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *DomainObjT) CreateIfNonExistent(args rt.Tuple2[string, Term]) *Domain {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// HasDomain: class HasDomain(val field: String, val fvf: Term, val isGlobal: Boolean) extends Term with ConditionalFlyweight[(String, Term, Boolean), HasDomain]
//
// Marks FVFs that have a defined domain (i.e. for which some information is available about Domain(field, fvf)).
// Only for these FVFs is it useful to trigger the extensionality axiom.
type HasDomain struct {
	CondFlyweight
	TermBase
	field    string
	fvf      Term
	isGlobal bool
}

func NewHasDomain(field string, fvf Term, isGlobal bool) *HasDomain {
	Utils.AssertSort3(fvf, func() string { return "field value function" }, "FieldValueFunction", func(s Sort) bool { _, ok := s.(*FieldValueFunction); return ok })
	x := &HasDomain{field: field, fvf: fvf, isGlobal: isGlobal}
	x.initCF(x, rt.Tuple3[string, Term, bool]{F1: field, F2: fvf, F3: isGlobal})
	x.InitSelf(x)
	return x
}

func (*HasDomain) Is_Term()         {}
func (x *HasDomain) Field() string  { return x.field }
func (x *HasDomain) Fvf() Term      { return x.fvf }
func (x *HasDomain) IsGlobal() bool { return x.isGlobal }
func (*HasDomain) Sort() Sort       { return Bool }

// HasDomainObjT: object HasDomain extends CondFlyweightTermFactory[(String, Term, Boolean), HasDomain]
type HasDomainObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[string, Term, bool], *HasDomain]
}

var HasDomainObj = &HasDomainObjT{newCondFlyweightFactoryBase[rt.Tuple3[string, Term, bool], *HasDomain]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *HasDomainObjT) Apply(v1 rt.Tuple3[string, Term, bool]) Term {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (String, Term, Boolean)): HasDomain
func (*HasDomainObjT) ActualCreate(args rt.Tuple3[string, Term, bool]) *HasDomain {
	return NewHasDomain(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *HasDomainObjT) CreateIfNonExistent(args rt.Tuple3[string, Term, bool]) *HasDomain {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// FieldTrigger: class FieldTrigger(val field: String, val fvf: Term, val at: Term) extends Term with ConditionalFlyweight[(String, Term, Term), FieldTrigger]
type FieldTrigger struct {
	CondFlyweight
	TermBase
	field string
	fvf   Term
	at    Term
}

func NewFieldTrigger(field string, fvf Term, at Term) *FieldTrigger {
	Utils.AssertSort3(fvf, func() string { return "field value function" }, "FieldValueFunction", func(s Sort) bool { _, ok := s.(*FieldValueFunction); return ok })
	Utils.AssertSort(at, func() string { return "receiver" }, Ref)
	x := &FieldTrigger{field: field, fvf: fvf, at: at}
	x.initCF(x, rt.Tuple3[string, Term, Term]{F1: field, F2: fvf, F3: at})
	x.InitSelf(x)
	return x
}

func (*FieldTrigger) Is_Term()        {}
func (x *FieldTrigger) Field() string { return x.field }
func (x *FieldTrigger) Fvf() Term     { return x.fvf }
func (x *FieldTrigger) At() Term      { return x.at }
func (*FieldTrigger) Sort() Sort      { return Bool }

// FieldTriggerObjT: object FieldTrigger extends PreciseCondFlyweightFactory[(String, Term, Term), FieldTrigger]
type FieldTriggerObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[string, Term, Term], *FieldTrigger]
}

var FieldTriggerObj = &FieldTriggerObjT{newCondFlyweightFactoryBase[rt.Tuple3[string, Term, Term], *FieldTrigger]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *FieldTriggerObjT) Apply(v1 rt.Tuple3[string, Term, Term]) *FieldTrigger {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (String, Term, Term)): FieldTrigger
func (*FieldTriggerObjT) ActualCreate(args rt.Tuple3[string, Term, Term]) *FieldTrigger {
	return NewFieldTrigger(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *FieldTriggerObjT) CreateIfNonExistent(args rt.Tuple3[string, Term, Term]) *FieldTrigger {
	return cfCreate(o.pool, args, o.ActualCreate)
}

/* Quantified predicates */

// PredicateLookup: class PredicateLookup(val predname: String, val psf: Term, val args: Seq[Term]) extends Term with ConditionalFlyweight[(String, Term, Seq[Term]), PredicateLookup]
type PredicateLookup struct {
	CondFlyweight
	TermBase
	predname string
	psf      Term
	args     []Term
	sort     Sort
}

func NewPredicateLookup(predname string, psf Term, args []Term) *PredicateLookup {
	Utils.AssertSort3(psf, func() string { return "predicate snap function" }, "PredicateSnapFunction", func(s Sort) bool { _, ok := s.(*PredicateSnapFunction); return ok })
	x := &PredicateLookup{predname: predname, psf: psf, args: args, sort: psf.Sort().(*PredicateSnapFunction).CodomainSort()}
	x.initCF(x, rt.Tuple3[string, Term, []Term]{F1: predname, F2: psf, F3: args})
	x.InitSelf(x)
	return x
}

func (*PredicateLookup) Is_Term()           {}
func (x *PredicateLookup) Predname() string { return x.predname }
func (x *PredicateLookup) Psf() Term        { return x.psf }
func (x *PredicateLookup) Args() []Term     { return x.args }
func (x *PredicateLookup) Sort() Sort       { return x.sort }

// PredicateLookupObjT: object PredicateLookup extends PreciseCondFlyweightFactory[(String, Term, Seq[Term]), PredicateLookup]
type PredicateLookupObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[string, Term, []Term], *PredicateLookup]
}

var PredicateLookupObj = &PredicateLookupObjT{newCondFlyweightFactoryBase[rt.Tuple3[string, Term, []Term], *PredicateLookup]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *PredicateLookupObjT) Apply(v1 rt.Tuple3[string, Term, []Term]) *PredicateLookup {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (String, Term, Seq[Term])): PredicateLookup
func (*PredicateLookupObjT) ActualCreate(args rt.Tuple3[string, Term, []Term]) *PredicateLookup {
	return NewPredicateLookup(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *PredicateLookupObjT) CreateIfNonExistent(args rt.Tuple3[string, Term, []Term]) *PredicateLookup {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// PredicatePermLookup: class PredicatePermLookup(val predname: String, val pm: Term, val args: Seq[Term]) extends Term with ConditionalFlyweight[(String, Term, Seq[Term]), PredicatePermLookup]
type PredicatePermLookup struct {
	CondFlyweight
	TermBase
	predname string
	pm       Term
	args     []Term
}

func NewPredicatePermLookup(predname string, pm Term, args []Term) *PredicatePermLookup {
	Utils.AssertSort3(pm, func() string { return "predicate perm function" }, "PredicatePermFunction", func(s Sort) bool { _, ok := s.(*PredicatePermFunction); return ok })
	x := &PredicatePermLookup{predname: predname, pm: pm, args: args}
	x.initCF(x, rt.Tuple3[string, Term, []Term]{F1: predname, F2: pm, F3: args})
	x.InitSelf(x)
	return x
}

func (*PredicatePermLookup) Is_Term()           {}
func (x *PredicatePermLookup) Predname() string { return x.predname }
func (x *PredicatePermLookup) Pm() Term         { return x.pm }
func (x *PredicatePermLookup) Args() []Term     { return x.args }
func (*PredicatePermLookup) Sort() Sort         { return Perm }

// PredicatePermLookupObjT: object PredicatePermLookup extends PreciseCondFlyweightFactory[(String, Term, Seq[Term]), PredicatePermLookup]
type PredicatePermLookupObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[string, Term, []Term], *PredicatePermLookup]
}

var PredicatePermLookupObj = &PredicatePermLookupObjT{newCondFlyweightFactoryBase[rt.Tuple3[string, Term, []Term], *PredicatePermLookup]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *PredicatePermLookupObjT) Apply(v1 rt.Tuple3[string, Term, []Term]) *PredicatePermLookup {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (String, Term, Seq[Term])): PredicatePermLookup
func (*PredicatePermLookupObjT) ActualCreate(args rt.Tuple3[string, Term, []Term]) *PredicatePermLookup {
	return NewPredicatePermLookup(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *PredicatePermLookupObjT) CreateIfNonExistent(args rt.Tuple3[string, Term, []Term]) *PredicatePermLookup {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// PredicateDomain: class PredicateDomain(val predname: String, val psf: Term) extends SetTerm with ConditionalFlyweight[(String, Term), PredicateDomain]
type PredicateDomain struct {
	CondFlyweight
	TermBase
	predname     string
	psf          Term
	elementsSort Sort
	sort         *Set
}

func NewPredicateDomain(predname string, psf Term) *PredicateDomain {
	Utils.AssertSort3(psf, func() string { return "predicate snap function" }, "PredicateSnapFunction", func(s Sort) bool { _, ok := s.(*PredicateSnapFunction); return ok })
	x := &PredicateDomain{predname: predname, psf: psf, elementsSort: Snap, sort: NewSet(Snap)}
	x.initCF(x, rt.Tuple2[string, Term]{F1: predname, F2: psf})
	x.InitSelf(x)
	return x
}

func (*PredicateDomain) Is_Term()             {}
func (*PredicateDomain) Is_SetTerm()          {}
func (x *PredicateDomain) Predname() string   { return x.predname }
func (x *PredicateDomain) Psf() Term          { return x.psf }
func (x *PredicateDomain) ElementsSort() Sort { return x.elementsSort }
func (x *PredicateDomain) Sort() Sort         { return x.sort }

// PredicateDomainObjT: object PredicateDomain extends CondFlyweightTermFactory[(String, Term), PredicateDomain]
type PredicateDomainObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[string, Term], *PredicateDomain]
}

var PredicateDomainObj = &PredicateDomainObjT{newCondFlyweightFactoryBase[rt.Tuple2[string, Term], *PredicateDomain]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *PredicateDomainObjT) Apply(v1 rt.Tuple2[string, Term]) Term {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (String, Term)): PredicateDomain
func (*PredicateDomainObjT) ActualCreate(args rt.Tuple2[string, Term]) *PredicateDomain {
	return NewPredicateDomain(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *PredicateDomainObjT) CreateIfNonExistent(args rt.Tuple2[string, Term]) *PredicateDomain {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// HasPredicateDomain: class HasPredicateDomain(val predname: String, val psf: Term, val isGlobal: Boolean) extends Term with ConditionalFlyweight[(String, Term, Boolean), HasPredicateDomain]
//
// Like HasDomain, but for predicate snap functions; see comment above.
type HasPredicateDomain struct {
	CondFlyweight
	TermBase
	predname string
	psf      Term
	isGlobal bool
}

func NewHasPredicateDomain(predname string, psf Term, isGlobal bool) *HasPredicateDomain {
	Utils.AssertSort3(psf, func() string { return "predicate snap function" }, "PredicateSnapFunction", func(s Sort) bool { _, ok := s.(*PredicateSnapFunction); return ok })
	x := &HasPredicateDomain{predname: predname, psf: psf, isGlobal: isGlobal}
	x.initCF(x, rt.Tuple3[string, Term, bool]{F1: predname, F2: psf, F3: isGlobal})
	x.InitSelf(x)
	return x
}

func (*HasPredicateDomain) Is_Term()           {}
func (x *HasPredicateDomain) Predname() string { return x.predname }
func (x *HasPredicateDomain) Psf() Term        { return x.psf }
func (x *HasPredicateDomain) IsGlobal() bool   { return x.isGlobal }
func (*HasPredicateDomain) Sort() Sort         { return Bool }

// HasPredicateDomainObjT: object HasPredicateDomain extends CondFlyweightTermFactory[(String, Term, Boolean), HasPredicateDomain]
type HasPredicateDomainObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[string, Term, bool], *HasPredicateDomain]
}

var HasPredicateDomainObj = &HasPredicateDomainObjT{newCondFlyweightFactoryBase[rt.Tuple3[string, Term, bool], *HasPredicateDomain]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *HasPredicateDomainObjT) Apply(v1 rt.Tuple3[string, Term, bool]) Term {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (String, Term, Boolean)): HasPredicateDomain
func (*HasPredicateDomainObjT) ActualCreate(args rt.Tuple3[string, Term, bool]) *HasPredicateDomain {
	return NewHasPredicateDomain(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *HasPredicateDomainObjT) CreateIfNonExistent(args rt.Tuple3[string, Term, bool]) *HasPredicateDomain {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// PredicateTrigger: class PredicateTrigger(val predname: String, val psf: Term, val args: Seq[Term]) extends Term with ConditionalFlyweight[(String, Term, Seq[Term]), PredicateTrigger]
type PredicateTrigger struct {
	CondFlyweight
	TermBase
	predname string
	psf      Term
	args     []Term
}

func NewPredicateTrigger(predname string, psf Term, args []Term) *PredicateTrigger {
	Utils.AssertSort3(psf, func() string { return "predicate snap function" }, "PredicateSnapFunction", func(s Sort) bool { _, ok := s.(*PredicateSnapFunction); return ok })
	x := &PredicateTrigger{predname: predname, psf: psf, args: args}
	x.initCF(x, rt.Tuple3[string, Term, []Term]{F1: predname, F2: psf, F3: args})
	x.InitSelf(x)
	return x
}

func (*PredicateTrigger) Is_Term()           {}
func (x *PredicateTrigger) Predname() string { return x.predname }
func (x *PredicateTrigger) Psf() Term        { return x.psf }
func (x *PredicateTrigger) Args() []Term     { return x.args }
func (*PredicateTrigger) Sort() Sort         { return Bool }

// PredicateTriggerObjT: object PredicateTrigger extends PreciseCondFlyweightFactory[(String, Term, Seq[Term]), PredicateTrigger]
type PredicateTriggerObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[string, Term, []Term], *PredicateTrigger]
}

var PredicateTriggerObj = &PredicateTriggerObjT{newCondFlyweightFactoryBase[rt.Tuple3[string, Term, []Term], *PredicateTrigger]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *PredicateTriggerObjT) Apply(v1 rt.Tuple3[string, Term, []Term]) *PredicateTrigger {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (String, Term, Seq[Term])): PredicateTrigger
func (*PredicateTriggerObjT) ActualCreate(args rt.Tuple3[string, Term, []Term]) *PredicateTrigger {
	return NewPredicateTrigger(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *PredicateTriggerObjT) CreateIfNonExistent(args rt.Tuple3[string, Term, []Term]) *PredicateTrigger {
	return cfCreate(o.pool, args, o.ActualCreate)
}

/* Magic wands */

// MagicWandSnapshot: class MagicWandSnapshot(val mwsf: Term) extends Term with ConditionalFlyweight[Term, MagicWandSnapshot]
//
// Represents a snapshot of a magic wand, which is a function from `Snap` to `Snap`.
//
// @param mwsf The function that represents the snapshot of the magic wand. It is a variable of sort [[sorts.MagicWandSnapFunction]].
//
//	In the symbolic execution when we apply a magic wand, it consumes the left-hand side
//	and uses this function and the resulting snapshot to look up which right-hand side to produce.
type MagicWandSnapshot struct {
	CondFlyweight
	TermBase
	mwsf Term
}

func NewMagicWandSnapshot(mwsf Term) *MagicWandSnapshot {
	Utils.AssertSort(mwsf, func() string { return "magic wand snap function" }, MagicWandSnapFunction)
	x := &MagicWandSnapshot{mwsf: mwsf}
	x.initCF(x, mwsf)
	x.InitSelf(x)
	return x
}

func (*MagicWandSnapshot) Is_Term()     {}
func (x *MagicWandSnapshot) Mwsf() Term { return x.mwsf }
func (*MagicWandSnapshot) Sort() Sort   { return MagicWandSnapFunction }

func (x *MagicWandSnapshot) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("wandSnap(%s)", rt.Str(x.mwsf))
	})
}

// ApplyToMWSF: def applyToMWSF(snapLhs: Term): Term = MWSFLookup(mwsf, snapLhs)
//
// Apply the given snapshot of the left-hand side to the magic wand map to get the snapshot of the right-hand side
// which includes the values of the left-hand side.
//
// @param snapLhs The snapshot of the left-hand side that should be applied to the magic wand map.
// @return The snapshot of the right-hand side that preserves the values of the left-hand side.
func (x *MagicWandSnapshot) ApplyToMWSF(snapLhs Term) Term {
	return MWSFLookupObj.Apply(rt.Tuple2[Term, Term]{F1: x.mwsf, F2: snapLhs})
}

// YieldToken: def yieldToken(snapLhs: Term): Term = MagicWandToken(mwsf, snapLhs)
//
// Yield the token for the given snapshot of the left-hand side.
// Assuming the token makes the path conditions that were recorded while packaging
// the wand (in particular, the definition of the MWSF) available for that left-hand side.
//
// @param snapLhs The snapshot of the left-hand side that the wand is applied to.
// @return The token term for this wand and left-hand side.
func (x *MagicWandSnapshot) YieldToken(snapLhs Term) Term {
	return MagicWandTokenObj.Apply(rt.Tuple2[Term, Term]{F1: x.mwsf, F2: snapLhs})
}

// MagicWandSnapshotObjT: object MagicWandSnapshot extends PreciseCondFlyweightFactory[Term, MagicWandSnapshot]
type MagicWandSnapshotObjT struct {
	condFlyweightFactoryBase[Term, *MagicWandSnapshot]
}

var MagicWandSnapshotObj = &MagicWandSnapshotObjT{newCondFlyweightFactoryBase[Term, *MagicWandSnapshot]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *MagicWandSnapshotObjT) Apply(v1 Term) *MagicWandSnapshot {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(arg: Term): MagicWandSnapshot = new MagicWandSnapshot(arg)
func (*MagicWandSnapshotObjT) ActualCreate(arg Term) *MagicWandSnapshot {
	return NewMagicWandSnapshot(arg)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MagicWandSnapshotObjT) CreateIfNonExistent(args Term) *MagicWandSnapshot {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MWSFLookup: class MWSFLookup(val mwsf: Term, val snap: Term) extends Term with ConditionalFlyweightBinaryOp[MWSFLookup]
//
// Term that applies a [[sorts.MagicWandSnapFunction]] to a snapshot.
// It returns a snapshot for the RHS of a magic wand that includes that values of the given snapshot.
//
// @param mwsf Term of sort [[sorts.MagicWandSnapFunction]]. Function from `Snap` to `Snap`.
// @param snap Term of sort [[sorts.Snap]] to which the MWSF is applied to. It represents the values of the wand's LHS.
type MWSFLookup struct {
	CondFlyweight
	TermBase
	mwsf Term
	snap Term
}

func NewMWSFLookup(mwsf Term, snap Term) *MWSFLookup {
	x := &MWSFLookup{mwsf: mwsf, snap: snap}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: mwsf, F2: snap})
	x.InitSelf(x)
	return x
}

func (*MWSFLookup) Is_Term()     {}
func (*MWSFLookup) Is_BinaryOp() {}
func (x *MWSFLookup) Op() string { return BinaryOp_Op(x) }
func (x *MWSFLookup) Mwsf() Term { return x.mwsf }
func (x *MWSFLookup) Snap() Term { return x.snap }
func (x *MWSFLookup) P0() Term   { return x.mwsf }
func (x *MWSFLookup) P1() Term   { return x.snap }
func (*MWSFLookup) Sort() Sort   { return Snap }

// String: override lazy val toString = s"$mwsf[$snap]"
func (x *MWSFLookup) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("%s[%s]", rt.Str(x.mwsf), rt.Str(x.snap))
	})
}

// MWSFLookupObjT: object MWSFLookup extends PreciseCondFlyweightFactory[(Term, Term), MWSFLookup]
type MWSFLookupObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *MWSFLookup]
}

var MWSFLookupObj = &MWSFLookupObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *MWSFLookup]()}

// Apply: override def apply(pair: (Term, Term)): MWSFLookup
func (o *MWSFLookupObjT) Apply(pair rt.Tuple2[Term, Term]) *MWSFLookup {
	mwsf, snap := pair.F1, pair.F2
	Utils.AssertSort(mwsf, func() string { return "mwsf" }, MagicWandSnapFunction)
	Utils.AssertSort(snap, func() string { return "snap" }, Snap)
	return cfCreate(o.pool, pair, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): MWSFLookup
func (*MWSFLookupObjT) ActualCreate(args rt.Tuple2[Term, Term]) *MWSFLookup {
	return NewMWSFLookup(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MWSFLookupObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *MWSFLookup {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MagicWandToken: class MagicWandToken(val mwsf: Term, val snapLhs: Term) extends BooleanTerm with ConditionalFlyweightBinaryOp[MagicWandToken]
//
// Token that guards the path conditions recorded while packaging a magic wand.
// Packaging a wand assumes, for every possible snapshot `lhs` of the wand's left-hand side, that
// `MW_token(mwsf, lhs)` implies that the branch and path conditions of one of the branches taken
// while packaging hold (including the definition of `mwsf` for `lhs`). Applying the wand yields
// the token for the concrete snapshot of the consumed left-hand side.
//
// @param mwsf Term of sort [[sorts.MagicWandSnapFunction]].
// @param snapLhs Term of sort [[sorts.Snap]] that represents the values of the wand's left-hand side.
type MagicWandToken struct {
	CondFlyweight
	TermBase
	mwsf    Term
	snapLhs Term
}

func NewMagicWandToken(mwsf Term, snapLhs Term) *MagicWandToken {
	x := &MagicWandToken{mwsf: mwsf, snapLhs: snapLhs}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: mwsf, F2: snapLhs})
	x.InitSelf(x)
	return x
}

func (*MagicWandToken) Is_Term()        {}
func (*MagicWandToken) Is_BooleanTerm() {}
func (*MagicWandToken) Is_BinaryOp()    {}
func (x *MagicWandToken) Op() string    { return BinaryOp_Op(x) }
func (x *MagicWandToken) Mwsf() Term    { return x.mwsf }
func (x *MagicWandToken) SnapLhs() Term { return x.snapLhs }
func (x *MagicWandToken) P0() Term      { return x.mwsf }
func (x *MagicWandToken) P1() Term      { return x.snapLhs }
func (*MagicWandToken) Sort() Sort      { return Bool }

// String: override lazy val toString = s"MW_token($mwsf, $snapLhs)"
func (x *MagicWandToken) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("MW_token(%s, %s)", rt.Str(x.mwsf), rt.Str(x.snapLhs))
	})
}

// MagicWandTokenObjT: object MagicWandToken extends PreciseCondFlyweightFactory[(Term, Term), MagicWandToken]
type MagicWandTokenObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *MagicWandToken]
}

var MagicWandTokenObj = &MagicWandTokenObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *MagicWandToken]()}

// Apply: override def apply(pair: (Term, Term)): MagicWandToken
func (o *MagicWandTokenObjT) Apply(pair rt.Tuple2[Term, Term]) *MagicWandToken {
	mwsf, snapLhs := pair.F1, pair.F2
	Utils.AssertSort(mwsf, func() string { return "mwsf" }, MagicWandSnapFunction)
	Utils.AssertSort(snapLhs, func() string { return "snap" }, Snap)
	return cfCreate(o.pool, pair, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): MagicWandToken
func (*MagicWandTokenObjT) ActualCreate(args rt.Tuple2[Term, Term]) *MagicWandToken {
	return NewMagicWandToken(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MagicWandTokenObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *MagicWandToken {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MagicWandChunkTerm: class MagicWandChunkTerm(val chunk: MagicWandChunk) extends Term with ConditionalFlyweight[MagicWandChunk, MagicWandChunkTerm]
type MagicWandChunkTerm struct {
	CondFlyweight
	TermBase
	chunk *MagicWandChunk
}

func NewMagicWandChunkTerm(chunk *MagicWandChunk) *MagicWandChunkTerm {
	x := &MagicWandChunkTerm{chunk: chunk}
	x.initCF(x, chunk)
	x.InitSelf(x)
	return x
}

func (*MagicWandChunkTerm) Is_Term()                 {}
func (x *MagicWandChunkTerm) Chunk() *MagicWandChunk { return x.chunk }
func (*MagicWandChunkTerm) Sort() Sort               { return Unit }
func (x *MagicWandChunkTerm) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("wand@%s", rt.Str(x.chunk.Id().(*MagicWandIdentifier).GhostFreeWand().Pos()))
	})
}

// MagicWandChunkTermObjT: object MagicWandChunkTerm extends CondFlyweightTermFactory[MagicWandChunk, MagicWandChunkTerm]
type MagicWandChunkTermObjT struct {
	condFlyweightFactoryBase[*MagicWandChunk, *MagicWandChunkTerm]
}

var MagicWandChunkTermObj = &MagicWandChunkTermObjT{newCondFlyweightFactoryBase[*MagicWandChunk, *MagicWandChunkTerm]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *MagicWandChunkTermObjT) Apply(v1 *MagicWandChunk) Term {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: MagicWandChunk): MagicWandChunkTerm
func (*MagicWandChunkTermObjT) ActualCreate(args *MagicWandChunk) *MagicWandChunkTerm {
	return NewMagicWandChunkTerm(args)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MagicWandChunkTermObjT) CreateIfNonExistent(args *MagicWandChunk) *MagicWandChunkTerm {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// HasVarRepr: trait HasVarRepr { var varRepr: Option[App] = None }
type HasVarRepr interface {
	Is_HasVarRepr()
	VarRepr() rt.Option[*App]
	SetVarRepr(v rt.Option[*App])
}

// varReprHolder implements the HasVarRepr var.
type varReprHolder struct {
	varRepr rt.Option[*App]
}

func (*varReprHolder) Is_HasVarRepr()                 {}
func (h *varReprHolder) VarRepr() rt.Option[*App]     { return h.varRepr }
func (h *varReprHolder) SetVarRepr(v rt.Option[*App]) { h.varRepr = v }

// HeapLookup: class HeapLookup(val heap: Term, val at: Term) extends Term with ConditionalFlyweight[(Term, Term), HeapLookup]
type HeapLookup struct {
	CondFlyweight
	TermBase
	heap Term
	at   Term
	sort Sort
}

func NewHeapLookup(heap Term, at Term) *HeapLookup {
	var sort Sort
	switch heap.Sort().(type) {
	case *PredHeapSortT:
		sort = Snap
	case *PredMaskSortT:
		sort = Perm
	case HeapSort:
		sort = heap.Sort().(HeapSort).ValueSort()
	case *WandHeapSortT:
		sort = MagicWandSnapFunction
	default:
		panic(rt.NewMatchError(heap.Sort()))
	}
	x := &HeapLookup{heap: heap, at: at, sort: sort}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: heap, F2: at})
	x.InitSelf(x)
	return x
}

func (*HeapLookup) Is_Term()     {}
func (x *HeapLookup) Heap() Term { return x.heap }
func (x *HeapLookup) At() Term   { return x.at }
func (x *HeapLookup) Sort() Sort { return x.sort }

// HeapLookupObjT: object HeapLookup extends CondFlyweightTermFactory[(Term, Term), HeapLookup]
type HeapLookupObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *HeapLookup]
}

var HeapLookupObj = &HeapLookupObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *HeapLookup]()}

// Apply: override def apply(v0: (Term, Term))
func (o *HeapLookupObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	if rt.Equal(v0.F1, ZeroMask) || rt.Equal(v0.F1, PredZeroMask) {
		return NoPerm
	}
	if hs, ok := v0.F1.(*HeapSingleton); ok && rt.Equal(hs.At(), v0.F2) {
		return hs.Value()
	}
	if hu, ok := v0.F1.(*HeapUpdate); ok && rt.Equal(hu.At(), v0.F2) {
		return hu.Value()
	}
	if ms, ok := v0.F1.(*MergeSingle); ok && rt.Equal(ms.Location(), v0.F2) && (rt.Equal(ms.Mask(), ZeroMask) || rt.Equal(ms.Mask(), PredZeroMask)) {
		// incomplete for anything but zeromasks, ignores info from merged heap
		return ms.Value()
	}
	if ma, ok := v0.F1.(*MaskAdd); ok && rt.Equal(ma.At(), v0.F2) && rt.Equal(ma.Mask(), ZeroMask) {
		return ma.Addition()
	}
	if ma, ok := v0.F1.(*MaskAdd); ok && rt.Equal(ma.At(), v0.F2) && rt.Equal(ma.Mask(), PredZeroMask) {
		return ma.Addition()
	}
	// TODO: this seems to be (usually) bad because a) it won't trigger some things, and b) Z3 won't be able to
	//  remember a simple equality between the lookup term and its result outside of lots of case splits.
	// case (MaskAdd(m2, r1, v), r2) => PermPlus(HeapLookup(m2, r2), Ite(r1 === r2, v, NoPerm))
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): HeapLookup
func (*HeapLookupObjT) ActualCreate(args rt.Tuple2[Term, Term]) *HeapLookup {
	return NewHeapLookup(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *HeapLookupObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *HeapLookup {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// HeapToSnap: class HeapToSnap(val heap: Term, val mask: Term, val r: Any) extends Term with HasVarRepr with ConditionalFlyweight[(Term, Term, Any), HeapToSnap]
type HeapToSnap struct {
	CondFlyweight
	TermBase
	varReprHolder
	heap Term
	mask Term
	r    any
}

func NewHeapToSnap(heap Term, mask Term, r any) *HeapToSnap {
	x := &HeapToSnap{heap: heap, mask: mask, r: r}
	x.initCF(x, rt.Tuple3[Term, Term, any]{F1: heap, F2: mask, F3: r})
	x.InitSelf(x)
	return x
}

func (*HeapToSnap) Is_Term()     {}
func (x *HeapToSnap) Heap() Term { return x.heap }
func (x *HeapToSnap) Mask() Term { return x.mask }
func (x *HeapToSnap) R() any     { return x.r }
func (*HeapToSnap) Sort() Sort   { return Snap }

// HeapToSnapObjT: object HeapToSnap extends CondFlyweightTermFactory[(Term, Term, Any), HeapToSnap]
type HeapToSnapObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[Term, Term, any], *HeapToSnap]
}

var HeapToSnapObj = &HeapToSnapObjT{newCondFlyweightFactoryBase[rt.Tuple3[Term, Term, any], *HeapToSnap]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *HeapToSnapObjT) Apply(v1 rt.Tuple3[Term, Term, any]) Term {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term, Any)): HeapToSnap
func (*HeapToSnapObjT) ActualCreate(args rt.Tuple3[Term, Term, any]) *HeapToSnap {
	return NewHeapToSnap(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *HeapToSnapObjT) CreateIfNonExistent(args rt.Tuple3[Term, Term, any]) *HeapToSnap {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// SnapToHeap: class SnapToHeap(val snap: Term, val r: Any, val sort: Sort) extends Term with HasVarRepr with ConditionalFlyweight[(Term, Any, Sort), SnapToHeap]
type SnapToHeap struct {
	CondFlyweight
	TermBase
	varReprHolder
	snap Term
	r    any
	sort Sort
}

func NewSnapToHeap(snap Term, r any, sort Sort) *SnapToHeap {
	x := &SnapToHeap{snap: snap, r: r, sort: sort}
	x.initCF(x, rt.Tuple3[Term, any, Sort]{F1: snap, F2: r, F3: sort})
	x.InitSelf(x)
	return x
}

func (*SnapToHeap) Is_Term()     {}
func (x *SnapToHeap) Snap() Term { return x.snap }
func (x *SnapToHeap) R() any     { return x.r }
func (x *SnapToHeap) Sort() Sort { return x.sort }

// SnapToHeapObjT: object SnapToHeap extends CondFlyweightTermFactory[(Term, Any, Sort), SnapToHeap]
type SnapToHeapObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[Term, any, Sort], *SnapToHeap]
}

var SnapToHeapObj = &SnapToHeapObjT{newCondFlyweightFactoryBase[rt.Tuple3[Term, any, Sort], *SnapToHeap]()}

// Apply: override def apply(v0: (Term, Any, Sort))
func (o *SnapToHeapObjT) Apply(v0 rt.Tuple3[Term, any, Sort]) Term {
	if hts, ok := v0.F1.(*HeapToSnap); ok {
		r2 := hts.R()
		rt.Assert(rt.Equal(v0.F2, r2), nil)
		return hts.Heap()
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Any, Sort)): SnapToHeap
func (*SnapToHeapObjT) ActualCreate(args rt.Tuple3[Term, any, Sort]) *SnapToHeap {
	return NewSnapToHeap(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SnapToHeapObjT) CreateIfNonExistent(args rt.Tuple3[Term, any, Sort]) *SnapToHeap {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// HeapUpdate: class HeapUpdate(val heap: Term, val at: Term, val value: Term) extends Term with HasVarRepr with ConditionalFlyweight[(Term, Term, Term), HeapUpdate]
type HeapUpdate struct {
	CondFlyweight
	TermBase
	varReprHolder
	heap  Term
	at    Term
	value Term
	sort  Sort
}

func NewHeapUpdate(heap Term, at Term, value Term) *HeapUpdate {
	x := &HeapUpdate{heap: heap, at: at, value: value, sort: heap.Sort()}
	x.initCF(x, rt.Tuple3[Term, Term, Term]{F1: heap, F2: at, F3: value})
	x.InitSelf(x)
	return x
}

func (*HeapUpdate) Is_Term()      {}
func (x *HeapUpdate) Heap() Term  { return x.heap }
func (x *HeapUpdate) At() Term    { return x.at }
func (x *HeapUpdate) Value() Term { return x.value }
func (x *HeapUpdate) Sort() Sort  { return x.sort }

// HeapUpdateObjT: object HeapUpdate extends CondFlyweightTermFactory[(Term, Term, Term), HeapUpdate]
type HeapUpdateObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[Term, Term, Term], *HeapUpdate]
}

var HeapUpdateObj = &HeapUpdateObjT{newCondFlyweightFactoryBase[rt.Tuple3[Term, Term, Term], *HeapUpdate]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *HeapUpdateObjT) Apply(v1 rt.Tuple3[Term, Term, Term]) Term {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term, Term)): HeapUpdate
func (*HeapUpdateObjT) ActualCreate(args rt.Tuple3[Term, Term, Term]) *HeapUpdate {
	return NewHeapUpdate(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *HeapUpdateObjT) CreateIfNonExistent(args rt.Tuple3[Term, Term, Term]) *HeapUpdate {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MaskAdd: class MaskAdd(val mask: Term, val at: Term, val addition: Term) extends Term with HasVarRepr with ConditionalFlyweight[(Term, Term, Term), MaskAdd]
type MaskAdd struct {
	CondFlyweight
	TermBase
	varReprHolder
	mask     Term
	at       Term
	addition Term
	sort     Sort
}

// Scala: if (mask.sort == sorts.PredMaskSort) utils.assertSort(at, "at", sorts.Snap) else utils.assertSort(at, "at", sorts.Ref)
func NewMaskAdd(mask Term, at Term, addition Term) *MaskAdd {
	if rt.Equal(mask.Sort(), PredMaskSort) {
		Utils.AssertSort(at, func() string { return "at" }, Snap)
	} else {
		Utils.AssertSort(at, func() string { return "at" }, Ref)
	}
	Utils.AssertSort(addition, func() string { return "addition" }, Perm)
	x := &MaskAdd{mask: mask, at: at, addition: addition, sort: mask.Sort()}
	x.initCF(x, rt.Tuple3[Term, Term, Term]{F1: mask, F2: at, F3: addition})
	x.InitSelf(x)
	return x
}

func (*MaskAdd) Is_Term()         {}
func (x *MaskAdd) Mask() Term     { return x.mask }
func (x *MaskAdd) At() Term       { return x.at }
func (x *MaskAdd) Addition() Term { return x.addition }
func (x *MaskAdd) Sort() Sort     { return x.sort }

// MaskAddObjT: object MaskAdd extends CondFlyweightTermFactory[(Term, Term, Term), MaskAdd]
type MaskAddObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[Term, Term, Term], *MaskAdd]
}

var MaskAddObj = &MaskAddObjT{newCondFlyweightFactoryBase[rt.Tuple3[Term, Term, Term], *MaskAdd]()}

// Apply: override def apply(v0: (Term, Term, Term)): Term
func (o *MaskAddObjT) Apply(v0 rt.Tuple3[Term, Term, Term]) Term {
	mask, at, addition := v0.F1, v0.F2, v0.F3
	if rt.Equal(addition, NoPerm) {
		return mask
	}
	if m2, ok := mask.(*MaskAdd); ok && rt.Equal(m2.At(), at) {
		return MaskAddObj.Apply(rt.Tuple3[Term, Term, Term]{
			F1: m2.Mask(),
			F2: at,
			F3: PermPlusObj.Apply(rt.Tuple2[Term, Term]{F1: addition, F2: m2.Addition()}),
		})
	}
	if m2, ok := mask.(*MaskAdd); ok {
		if m1, ok := m2.Mask().(*MaskAdd); ok {
			if sub, ok := addition.(*PermNegation); ok && rt.Equal(at, m1.At()) {
				return MaskAddObj.Apply(rt.Tuple3[Term, Term, Term]{
					F1: MaskAddObj.Apply(rt.Tuple3[Term, Term, Term]{
						F1: m1.Mask(),
						F2: m1.At(),
						F3: PermMinusObj.Apply(rt.Tuple2[Term, Term]{F1: m1.Addition(), F2: sub.P()}),
					}),
					F2: m2.At(),
					F3: m2.Addition(),
				})
			}
		}
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term, Term)): MaskAdd
func (*MaskAddObjT) ActualCreate(args rt.Tuple3[Term, Term, Term]) *MaskAdd {
	return NewMaskAdd(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MaskAddObjT) CreateIfNonExistent(args rt.Tuple3[Term, Term, Term]) *MaskAdd {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// HeapSingleton: class HeapSingleton(val at: Term, val value: Term, val sort: Sort) extends Term with ConditionalFlyweight[(Term, Term, Sort), HeapSingleton]
type HeapSingleton struct {
	CondFlyweight
	TermBase
	at    Term
	value Term
	sort  Sort
}

func NewHeapSingleton(at Term, value Term, sort Sort) *HeapSingleton {
	x := &HeapSingleton{at: at, value: value, sort: sort}
	x.initCF(x, rt.Tuple3[Term, Term, Sort]{F1: at, F2: value, F3: sort})
	x.InitSelf(x)
	return x
}

func (*HeapSingleton) Is_Term()      {}
func (x *HeapSingleton) At() Term    { return x.at }
func (x *HeapSingleton) Value() Term { return x.value }
func (x *HeapSingleton) Sort() Sort  { return x.sort }

// HeapSingletonObjT: object HeapSingleton extends CondFlyweightTermFactory[(Term, Term, Sort), HeapSingleton]
type HeapSingletonObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[Term, Term, Sort], *HeapSingleton]
}

var HeapSingletonObj = &HeapSingletonObjT{newCondFlyweightFactoryBase[rt.Tuple3[Term, Term, Sort], *HeapSingleton]()}

// Apply: override def apply(v0: (Term, Term, Sort))
func (o *HeapSingletonObjT) Apply(v0 rt.Tuple3[Term, Term, Sort]) Term {
	// As in the source, the third component (a Sort) is matched, so this case never applies.
	if hl, ok := any(v0.F3).(*HeapLookup); ok && rt.Equal(v0.F1, hl.At()) {
		return hl.Heap()
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term, Sort)): HeapSingleton
func (*HeapSingletonObjT) ActualCreate(args rt.Tuple3[Term, Term, Sort]) *HeapSingleton {
	return NewHeapSingleton(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *HeapSingletonObjT) CreateIfNonExistent(args rt.Tuple3[Term, Term, Sort]) *HeapSingleton {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// IdenticalOnKnownLocations: class IdenticalOnKnownLocations(val oldHeap: Term, val newHeap: Term, val mask: Term) extends Term with ConditionalFlyweight[(Term, Term, Term), IdenticalOnKnownLocations]
type IdenticalOnKnownLocations struct {
	CondFlyweight
	TermBase
	oldHeap Term
	newHeap Term
	mask    Term
}

func NewIdenticalOnKnownLocations(oldHeap Term, newHeap Term, mask Term) *IdenticalOnKnownLocations {
	x := &IdenticalOnKnownLocations{oldHeap: oldHeap, newHeap: newHeap, mask: mask}
	x.initCF(x, rt.Tuple3[Term, Term, Term]{F1: oldHeap, F2: newHeap, F3: mask})
	x.InitSelf(x)
	return x
}

func (*IdenticalOnKnownLocations) Is_Term()        {}
func (x *IdenticalOnKnownLocations) OldHeap() Term { return x.oldHeap }
func (x *IdenticalOnKnownLocations) NewHeap() Term { return x.newHeap }
func (x *IdenticalOnKnownLocations) Mask() Term    { return x.mask }
func (*IdenticalOnKnownLocations) Sort() Sort      { return Bool }

// IdenticalOnKnownLocationsObjT: object IdenticalOnKnownLocations extends CondFlyweightTermFactory[(Term, Term, Term), IdenticalOnKnownLocations]
type IdenticalOnKnownLocationsObjT struct {
	condFlyweightFactoryBase[rt.Tuple3[Term, Term, Term], *IdenticalOnKnownLocations]
}

var IdenticalOnKnownLocationsObj = &IdenticalOnKnownLocationsObjT{newCondFlyweightFactoryBase[rt.Tuple3[Term, Term, Term], *IdenticalOnKnownLocations]()}

// Apply: override def apply(v0: (Term, Term, Term))
func (o *IdenticalOnKnownLocationsObjT) Apply(v0 rt.Tuple3[Term, Term, Term]) Term {
	if rt.Equal(v0.F3, ZeroMask) {
		return TrueObj
	}
	if rt.Equal(v0.F3, PredZeroMask) {
		return TrueObj
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term, Term)): IdenticalOnKnownLocations
func (*IdenticalOnKnownLocationsObjT) ActualCreate(args rt.Tuple3[Term, Term, Term]) *IdenticalOnKnownLocations {
	return NewIdenticalOnKnownLocations(args.F1, args.F2, args.F3)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *IdenticalOnKnownLocationsObjT) CreateIfNonExistent(args rt.Tuple3[Term, Term, Term]) *IdenticalOnKnownLocations {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// GoodMask: class GoodMask(val mask: Term) extends Term with ConditionalFlyweight[Term, GoodMask]
type GoodMask struct {
	CondFlyweight
	TermBase
	mask Term
}

func NewGoodMask(mask Term) *GoodMask {
	x := &GoodMask{mask: mask}
	x.initCF(x, mask)
	x.InitSelf(x)
	return x
}

func (*GoodMask) Is_Term()     {}
func (x *GoodMask) Mask() Term { return x.mask }
func (*GoodMask) Sort() Sort   { return Bool }

// GoodMaskObjT: object GoodMask extends CondFlyweightTermFactory[Term, GoodMask]
type GoodMaskObjT struct {
	condFlyweightFactoryBase[Term, *GoodMask]
}

var GoodMaskObj = &GoodMaskObjT{newCondFlyweightFactoryBase[Term, *GoodMask]()}

// Apply: override def apply(v0: Term)
func (o *GoodMaskObjT) Apply(v0 Term) Term {
	if rt.Equal(v0, ZeroMask) {
		return TrueObj
	}
	if rt.Equal(v0, PredZeroMask) {
		return TrueObj
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: Term): GoodMask
func (*GoodMaskObjT) ActualCreate(args Term) *GoodMask { return NewGoodMask(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *GoodMaskObjT) CreateIfNonExistent(args Term) *GoodMask {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// GoodFieldMask: class GoodFieldMask(val mask: Term, upperBound: Boolean) extends Term with ConditionalFlyweight[(Term, Boolean), GoodFieldMask]
type GoodFieldMask struct {
	CondFlyweight
	TermBase
	mask       Term
	upperBound bool
}

func NewGoodFieldMask(mask Term, upperBound bool) *GoodFieldMask {
	x := &GoodFieldMask{mask: mask, upperBound: upperBound}
	x.initCF(x, rt.Tuple2[Term, bool]{F1: mask, F2: upperBound})
	x.InitSelf(x)
	return x
}

func (*GoodFieldMask) Is_Term()      {}
func (x *GoodFieldMask) Mask() Term  { return x.mask }
func (x *GoodFieldMask) Upper() bool { return x.upperBound }
func (*GoodFieldMask) Sort() Sort    { return Bool }

// GoodFieldMaskObjT: object GoodFieldMask extends CondFlyweightTermFactory[(Term, Boolean), GoodFieldMask]
type GoodFieldMaskObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, bool], *GoodFieldMask]
}

var GoodFieldMaskObj = &GoodFieldMaskObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, bool], *GoodFieldMask]()}

// Apply: override def apply(v0: (Term, Boolean))
func (o *GoodFieldMaskObjT) Apply(v0 rt.Tuple2[Term, bool]) Term {
	if rt.Equal(v0.F1, ZeroMask) {
		return TrueObj
	}
	if rt.Equal(v0.F1, PredZeroMask) {
		return TrueObj
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Boolean)): GoodFieldMask
func (*GoodFieldMaskObjT) ActualCreate(args rt.Tuple2[Term, bool]) *GoodFieldMask {
	return NewGoodFieldMask(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *GoodFieldMaskObjT) CreateIfNonExistent(args rt.Tuple2[Term, bool]) *GoodFieldMask {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MaskMapTerm: class MaskMapTerm(val masks: immutable.ListMap[Any, Term]) extends Term with ConditionalFlyweight[immutable.ListMap[Any, Term], MaskMapTerm]
//
// Maps resources to their consumed mask/permission terms (consume context).
type MaskMapTerm struct {
	CondFlyweight
	TermBase
	masks rt.Map[any, Term]
}

func NewMaskMapTerm(masks rt.Map[any, Term]) *MaskMapTerm {
	x := &MaskMapTerm{masks: masks}
	x.initCF(x, masks)
	x.InitSelf(x)
	return x
}

func (*MaskMapTerm) Is_Term()                   {}
func (x *MaskMapTerm) Masks() rt.Map[any, Term] { return x.masks }
func (*MaskMapTerm) Sort() Sort                 { return Snap }

// String: ConditionalFlyweight.toString; the member is a ListMap, which renders as ListMap(...).
func (x *MaskMapTerm) String() string {
	return x.toString.Get(func() string { return "MaskMapTerm(List" + rt.Str(x.masks) + ")" })
}

// MaskMapTermObjT: object MaskMapTerm extends PreciseCondFlyweightFactory[immutable.ListMap[Any, Term], MaskMapTerm]
type MaskMapTermObjT struct {
	condFlyweightFactoryBase[rt.Map[any, Term], *MaskMapTerm]
}

var MaskMapTermObj = &MaskMapTermObjT{newCondFlyweightFactoryBase[rt.Map[any, Term], *MaskMapTerm]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *MaskMapTermObjT) Apply(v1 rt.Map[any, Term]) *MaskMapTerm {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: immutable.ListMap[Any, Term]): MaskMapTerm
func (*MaskMapTermObjT) ActualCreate(args rt.Map[any, Term]) *MaskMapTerm {
	return NewMaskMapTerm(args)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MaskMapTermObjT) CreateIfNonExistent(args rt.Map[any, Term]) *MaskMapTerm {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// HeapMapTerm: class HeapMapTerm(val heaps: immutable.ListMap[Any, Term]) extends Term with ConditionalFlyweight[immutable.ListMap[Any, Term], HeapMapTerm]
//
// Maps resources to their heap value terms (produce context).
type HeapMapTerm struct {
	CondFlyweight
	TermBase
	heaps rt.Map[any, Term]
}

func NewHeapMapTerm(heaps rt.Map[any, Term]) *HeapMapTerm {
	x := &HeapMapTerm{heaps: heaps}
	x.initCF(x, heaps)
	x.InitSelf(x)
	return x
}

func (*HeapMapTerm) Is_Term()                   {}
func (x *HeapMapTerm) Heaps() rt.Map[any, Term] { return x.heaps }
func (*HeapMapTerm) Sort() Sort                 { return Snap }

// String: ConditionalFlyweight.toString; the member is a ListMap, which renders as ListMap(...).
func (x *HeapMapTerm) String() string {
	return x.toString.Get(func() string { return "HeapMapTerm(List" + rt.Str(x.heaps) + ")" })
}

// HeapMapTermObjT: object HeapMapTerm extends PreciseCondFlyweightFactory[immutable.ListMap[Any, Term], HeapMapTerm]
type HeapMapTermObjT struct {
	condFlyweightFactoryBase[rt.Map[any, Term], *HeapMapTerm]
}

var HeapMapTermObj = &HeapMapTermObjT{newCondFlyweightFactoryBase[rt.Map[any, Term], *HeapMapTerm]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *HeapMapTermObjT) Apply(v1 rt.Map[any, Term]) *HeapMapTerm {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: immutable.ListMap[Any, Term]): HeapMapTerm
func (*HeapMapTermObjT) ActualCreate(args rt.Map[any, Term]) *HeapMapTerm {
	return NewHeapMapTerm(args)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *HeapMapTermObjT) CreateIfNonExistent(args rt.Map[any, Term]) *HeapMapTerm {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MergeSingle: class MergeSingle(val heap: Term, val mask: Term, val location: Term, val value: Term) extends Term with HasVarRepr with ConditionalFlyweight[(Term, Term, Term, Term), MergeSingle]
type MergeSingle struct {
	CondFlyweight
	TermBase
	varReprHolder
	heap     Term
	mask     Term
	location Term
	value    Term
	sort     Sort
}

func NewMergeSingle(heap Term, mask Term, location Term, value Term) *MergeSingle {
	x := &MergeSingle{heap: heap, mask: mask, location: location, value: value, sort: heap.Sort()}
	x.initCF(x, rt.Tuple4[Term, Term, Term, Term]{F1: heap, F2: mask, F3: location, F4: value})
	x.InitSelf(x)
	return x
}

func (*MergeSingle) Is_Term()         {}
func (x *MergeSingle) Heap() Term     { return x.heap }
func (x *MergeSingle) Mask() Term     { return x.mask }
func (x *MergeSingle) Location() Term { return x.location }
func (x *MergeSingle) Value() Term    { return x.value }
func (x *MergeSingle) Sort() Sort     { return x.sort }

// MergeSingleObjT: object MergeSingle extends CondFlyweightTermFactory[(Term, Term, Term, Term), MergeSingle]
type MergeSingleObjT struct {
	condFlyweightFactoryBase[rt.Tuple4[Term, Term, Term, Term], *MergeSingle]
}

var MergeSingleObj = &MergeSingleObjT{newCondFlyweightFactoryBase[rt.Tuple4[Term, Term, Term, Term], *MergeSingle]()}

// Apply: override def apply(v0: (Term, Term, Term, Term))
func (o *MergeSingleObjT) Apply(v0 rt.Tuple4[Term, Term, Term, Term]) Term {
	heap, mask, location, value := v0.F1, v0.F2, v0.F3, v0.F4
	if rt.Equal(mask, ZeroMask) {
		return HeapSingletonObj.Apply(rt.Tuple3[Term, Term, Sort]{F1: location, F2: value, F3: heap.Sort()})
	}
	if rt.Equal(mask, PredZeroMask) {
		return HeapSingletonObj.Apply(rt.Tuple3[Term, Term, Sort]{F1: location, F2: value, F3: heap.Sort()})
	}
	if hl, ok := value.(*HeapLookup); ok && rt.Equal(heap, hl.Heap()) && rt.Equal(hl.At(), location) {
		return heap
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term, Term, Term)): MergeSingle
func (*MergeSingleObjT) ActualCreate(args rt.Tuple4[Term, Term, Term, Term]) *MergeSingle {
	return NewMergeSingle(args.F1, args.F2, args.F3, args.F4)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MergeSingleObjT) CreateIfNonExistent(args rt.Tuple4[Term, Term, Term, Term]) *MergeSingle {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MergeHeaps: class MergeHeaps(val h1: Term, val m1: Term, val h2: Term, val m2: Term) extends Term with HasVarRepr with ConditionalFlyweight[(Term, Term, Term, Term), MergeHeaps]
type MergeHeaps struct {
	CondFlyweight
	TermBase
	varReprHolder
	h1   Term
	m1   Term
	h2   Term
	m2   Term
	sort Sort
}

func NewMergeHeaps(h1 Term, m1 Term, h2 Term, m2 Term) *MergeHeaps {
	x := &MergeHeaps{h1: h1, m1: m1, h2: h2, m2: m2, sort: h1.Sort()}
	x.initCF(x, rt.Tuple4[Term, Term, Term, Term]{F1: h1, F2: m1, F3: h2, F4: m2})
	x.InitSelf(x)
	return x
}

func (*MergeHeaps) Is_Term()     {}
func (x *MergeHeaps) H1() Term   { return x.h1 }
func (x *MergeHeaps) M1() Term   { return x.m1 }
func (x *MergeHeaps) H2() Term   { return x.h2 }
func (x *MergeHeaps) M2() Term   { return x.m2 }
func (x *MergeHeaps) Sort() Sort { return x.sort }

// MergeHeapsObjT: object MergeHeaps extends CondFlyweightTermFactory[(Term, Term, Term, Term), MergeHeaps]
type MergeHeapsObjT struct {
	condFlyweightFactoryBase[rt.Tuple4[Term, Term, Term, Term], *MergeHeaps]
}

var MergeHeapsObj = &MergeHeapsObjT{newCondFlyweightFactoryBase[rt.Tuple4[Term, Term, Term, Term], *MergeHeaps]()}

// Apply: override def apply(v0: (Term, Term, Term, Term))
func (o *MergeHeapsObjT) Apply(v0 rt.Tuple4[Term, Term, Term, Term]) Term {
	h1, m1, h2, m2 := v0.F1, v0.F2, v0.F3, v0.F4
	if rt.Equal(m1, ZeroMask) {
		return h2
	}
	if rt.Equal(m1, PredZeroMask) {
		return h2
	}
	if rt.Equal(m2, ZeroMask) {
		return h1
	}
	if rt.Equal(m2, PredZeroMask) {
		return h1
	}
	if rt.Equal(h1, h2) {
		return h1
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term, Term, Term)): MergeHeaps
func (*MergeHeapsObjT) ActualCreate(args rt.Tuple4[Term, Term, Term, Term]) *MergeHeaps {
	return NewMergeHeaps(args.F1, args.F2, args.F3, args.F4)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MergeHeapsObjT) CreateIfNonExistent(args rt.Tuple4[Term, Term, Term, Term]) *MergeHeaps {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// HeapsOverlap: class HeapsOverlap(val h1: Term, val m1: Term, val h2: Term, val m2: Term) extends Term with ConditionalFlyweight[(Term, Term, Term, Term), HeapsOverlap]
type HeapsOverlap struct {
	CondFlyweight
	TermBase
	h1   Term
	m1   Term
	h2   Term
	m2   Term
	sort Sort
}

func NewHeapsOverlap(h1 Term, m1 Term, h2 Term, m2 Term) *HeapsOverlap {
	x := &HeapsOverlap{h1: h1, m1: m1, h2: h2, m2: m2, sort: h1.Sort()}
	x.initCF(x, rt.Tuple4[Term, Term, Term, Term]{F1: h1, F2: m1, F3: h2, F4: m2})
	x.InitSelf(x)
	return x
}

func (*HeapsOverlap) Is_Term()     {}
func (x *HeapsOverlap) H1() Term   { return x.h1 }
func (x *HeapsOverlap) M1() Term   { return x.m1 }
func (x *HeapsOverlap) H2() Term   { return x.h2 }
func (x *HeapsOverlap) M2() Term   { return x.m2 }
func (x *HeapsOverlap) Sort() Sort { return x.sort }

// HeapsOverlapObjT: object HeapsOverlap extends CondFlyweightTermFactory[(Term, Term, Term, Term), HeapsOverlap]
type HeapsOverlapObjT struct {
	condFlyweightFactoryBase[rt.Tuple4[Term, Term, Term, Term], *HeapsOverlap]
}

var HeapsOverlapObj = &HeapsOverlapObjT{newCondFlyweightFactoryBase[rt.Tuple4[Term, Term, Term, Term], *HeapsOverlap]()}

// Apply: override def apply(v0: (Term, Term, Term, Term))
func (o *HeapsOverlapObjT) Apply(v0 rt.Tuple4[Term, Term, Term, Term]) Term {
	h1, m1, h2, m2 := v0.F1, v0.F2, v0.F3, v0.F4
	if rt.Equal(m1, ZeroMask) {
		return h2
	}
	if rt.Equal(m1, PredZeroMask) {
		return h2
	}
	if rt.Equal(m2, ZeroMask) {
		return h1
	}
	if rt.Equal(m2, PredZeroMask) {
		return h1
	}
	if rt.Equal(h1, h2) {
		return TrueObj
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term, Term, Term)): HeapsOverlap
func (*HeapsOverlapObjT) ActualCreate(args rt.Tuple4[Term, Term, Term, Term]) *HeapsOverlap {
	return NewHeapsOverlap(args.F1, args.F2, args.F3, args.F4)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *HeapsOverlapObjT) CreateIfNonExistent(args rt.Tuple4[Term, Term, Term, Term]) *HeapsOverlap {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MaskEq: class MaskEq(val m1: Term, val m2: Term) extends Term with ConditionalFlyweight[(Term, Term), MaskEq]
type MaskEq struct {
	CondFlyweight
	TermBase
	m1 Term
	m2 Term
}

func NewMaskEq(m1 Term, m2 Term) *MaskEq {
	x := &MaskEq{m1: m1, m2: m2}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: m1, F2: m2})
	x.InitSelf(x)
	return x
}

func (*MaskEq) Is_Term()   {}
func (x *MaskEq) M1() Term { return x.m1 }
func (x *MaskEq) M2() Term { return x.m2 }
func (*MaskEq) Sort() Sort { return Bool }

// MaskEqObjT: object MaskEq extends CondFlyweightTermFactory[(Term, Term), MaskEq]
type MaskEqObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *MaskEq]
}

var MaskEqObj = &MaskEqObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *MaskEq]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *MaskEqObjT) Apply(v1 rt.Tuple2[Term, Term]) Term {
	return cfCreate(o.pool, v1, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): MaskEq
func (*MaskEqObjT) ActualCreate(args rt.Tuple2[Term, Term]) *MaskEq {
	return NewMaskEq(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MaskEqObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *MaskEq {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MaskSum: class MaskSum(val m1: Term, val m2: Term) extends Term with ConditionalFlyweight[(Term, Term), MaskSum]
type MaskSum struct {
	CondFlyweight
	TermBase
	m1   Term
	m2   Term
	sort Sort
}

func NewMaskSum(m1 Term, m2 Term) *MaskSum {
	x := &MaskSum{m1: m1, m2: m2, sort: m1.Sort()}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: m1, F2: m2})
	x.InitSelf(x)
	return x
}

func (*MaskSum) Is_Term()     {}
func (x *MaskSum) M1() Term   { return x.m1 }
func (x *MaskSum) M2() Term   { return x.m2 }
func (x *MaskSum) Sort() Sort { return x.sort }

// MaskSumObjT: object MaskSum extends CondFlyweightTermFactory[(Term, Term), MaskSum]
type MaskSumObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *MaskSum]
}

var MaskSumObj = &MaskSumObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *MaskSum]()}

// Apply: override def apply(v0: (Term, Term))
func (o *MaskSumObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	m1, m2 := v0.F1, v0.F2
	if rt.Equal(m1, ZeroMask) {
		return m2
	}
	if rt.Equal(m1, PredZeroMask) {
		return m2
	}
	if rt.Equal(m2, ZeroMask) {
		return m1
	}
	if rt.Equal(m2, PredZeroMask) {
		return m1
	}
	if md, ok := m1.(*MaskDiff); ok && rt.Equal(md.M1(), ZeroMask) {
		return MaskDiffObj.Apply(rt.Tuple2[Term, Term]{F1: m2, F2: md.M2()})
	}
	if md, ok := m1.(*MaskDiff); ok && rt.Equal(md.M1(), PredZeroMask) {
		return MaskDiffObj.Apply(rt.Tuple2[Term, Term]{F1: m2, F2: md.M2()})
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): MaskSum
func (*MaskSumObjT) ActualCreate(args rt.Tuple2[Term, Term]) *MaskSum {
	return NewMaskSum(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MaskSumObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *MaskSum {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// MaskDiff: class MaskDiff(val m1: Term, val m2: Term) extends Term with ConditionalFlyweight[(Term, Term), MaskDiff]
type MaskDiff struct {
	CondFlyweight
	TermBase
	m1   Term
	m2   Term
	sort Sort
}

func NewMaskDiff(m1 Term, m2 Term) *MaskDiff {
	x := &MaskDiff{m1: m1, m2: m2, sort: m1.Sort()}
	x.initCF(x, rt.Tuple2[Term, Term]{F1: m1, F2: m2})
	x.InitSelf(x)
	return x
}

func (*MaskDiff) Is_Term()     {}
func (x *MaskDiff) M1() Term   { return x.m1 }
func (x *MaskDiff) M2() Term   { return x.m2 }
func (x *MaskDiff) Sort() Sort { return x.sort }

// MaskDiffObjT: object MaskDiff extends CondFlyweightTermFactory[(Term, Term), MaskDiff]
type MaskDiffObjT struct {
	condFlyweightFactoryBase[rt.Tuple2[Term, Term], *MaskDiff]
}

var MaskDiffObj = &MaskDiffObjT{newCondFlyweightFactoryBase[rt.Tuple2[Term, Term], *MaskDiff]()}

// Apply: override def apply(v0: (Term, Term))
func (o *MaskDiffObjT) Apply(v0 rt.Tuple2[Term, Term]) Term {
	m1, m2 := v0.F1, v0.F2
	if rt.Equal(m2, ZeroMask) {
		return m1
	}
	if rt.Equal(m2, PredZeroMask) {
		return m1
	}
	if ms, ok := m1.(*MaskSum); ok && rt.Equal(ms.M2(), m2) {
		return ms.M1()
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Term)): MaskDiff
func (*MaskDiffObjT) ActualCreate(args rt.Tuple2[Term, Term]) *MaskDiff {
	return NewMaskDiff(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *MaskDiffObjT) CreateIfNonExistent(args rt.Tuple2[Term, Term]) *MaskDiff {
	return cfCreate(o.pool, args, o.ActualCreate)
}

// DummyHeap: class DummyHeap(val sort: Sort) extends Term with ConditionalFlyweight[Sort, DummyHeap]
type DummyHeap struct {
	CondFlyweight
	TermBase
	sort Sort
}

func NewDummyHeap(sort Sort) *DummyHeap {
	x := &DummyHeap{sort: sort}
	x.initCF(x, sort)
	x.InitSelf(x)
	return x
}

func (*DummyHeap) Is_Term()     {}
func (x *DummyHeap) Sort() Sort { return x.sort }

// DummyHeapObjT: object DummyHeap extends CondFlyweightTermFactory[Sort, DummyHeap]
type DummyHeapObjT struct {
	condFlyweightFactoryBase[Sort, *DummyHeap]
}

var DummyHeapObj = &DummyHeapObjT{newCondFlyweightFactoryBase[Sort, *DummyHeap]()}

// Apply: CondFlyweightFactory.apply(v1: T) = createIfNonExistent(v1)
func (o *DummyHeapObjT) Apply(v1 Sort) Term { return cfCreate(o.pool, v1, o.ActualCreate) }

// ActualCreate: override def actualCreate(args: Sort): DummyHeap
func (*DummyHeapObjT) ActualCreate(args Sort) *DummyHeap { return NewDummyHeap(args) }

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *DummyHeapObjT) CreateIfNonExistent(args Sort) *DummyHeap {
	return cfCreate(o.pool, args, o.ActualCreate)
}

/* Factory methods for all resources */

// ToSnapTreeT: object toSnapTree extends (Seq[Term] => Term)
type ToSnapTreeT struct{ _ byte }

var ToSnapTree = &ToSnapTreeT{}

// binaryCombine: private def binaryCombine(t0: Term, t1: Term) = Combine(t0, t1)
func (*ToSnapTreeT) binaryCombine(t0 Term, t1 Term) Term {
	return CombineObj.Apply(rt.Tuple2[Term, Term]{F1: t0, F2: t1})
}

// Apply: @inline def apply(args: Seq[Term]): Term
func (o *ToSnapTreeT) Apply(args []Term) Term {
	if len(args) == 0 {
		return UnitObj
	}
	mapped := rt.Map1(args, func(t Term) Term { return t.Convert(Snap) })
	res := mapped[0]
	for _, t := range mapped[1:] {
		res = o.binaryCombine(res, t)
	}
	return res
}

// FromSnapTreeT: object fromSnapTree extends ((Term, Int) => Seq[Term])
type FromSnapTreeT struct{ _ byte }

var FromSnapTree = &FromSnapTreeT{}

// Apply: def apply(snap: Term, targets: Seq[Term]): Seq[Term]
func (o *FromSnapTreeT) Apply(snap Term, targets []Term) []Term {
	ts := o.Apply2(snap, len(targets))
	out := []Term{}
	for i, s := range ts {
		if i < len(targets) {
			out = append(out, s.Convert(targets[i].Sort()))
		}
	}
	return out
}

// Apply2: def apply(snap: Term, size: Int): Seq[Term]
func (o *FromSnapTreeT) Apply2(snap Term, size int) []Term {
	if size <= 1 {
		return []Term{snap}
	}
	rest := o.Apply2(FirstObj.Apply(snap), size-1)
	return append(rest, SecondObj.Apply(snap))
}

// ResourceTriggerFunctionT: object ResourceTriggerFunction
type ResourceTriggerFunctionT struct{ _ byte }

var ResourceTriggerFunction = &ResourceTriggerFunctionT{}

// Apply: def apply(resource: ast.Resource, sm: Term, args: Seq[Term], program: ast.Program): Term
func (o *ResourceTriggerFunctionT) Apply(resource silver.Resource, sm Term, args []Term, program *silver.Program) Term {
	switch r := resource.(type) {
	case *silver.Field:
		rt.Assert(len(args) == 1, nil)
		return o.Apply2(r, sm, args[0])
	case *silver.Predicate:
		return o.Apply3(r, sm, args)
	case *silver.MagicWand:
		return o.Apply4(r, sm, args, program)
	}
	panic(rt.NewMatchError(resource))
}

// Apply2: def apply(field: ast.Field, sm: Term, rcvr: Term): FieldTrigger
func (o *ResourceTriggerFunctionT) Apply2(field *silver.Field, sm Term, rcvr Term) *FieldTrigger {
	return FieldTriggerObj.Apply(rt.Tuple3[string, Term, Term]{F1: field.Name(), F2: sm, F3: rcvr})
}

// Apply3: def apply(predicate: ast.Predicate, sm: Term, args: Seq[Term]): PredicateTrigger
func (o *ResourceTriggerFunctionT) Apply3(predicate *silver.Predicate, sm Term, args []Term) *PredicateTrigger {
	return PredicateTriggerObj.Apply(rt.Tuple3[string, Term, []Term]{F1: predicate.Name(), F2: sm, F3: args})
}

// Apply4: def apply(wand: ast.MagicWand, sm: Term, args: Seq[Term], program: ast.Program): PredicateTrigger
func (o *ResourceTriggerFunctionT) Apply4(wand *silver.MagicWand, sm Term, args []Term, program *silver.Program) *PredicateTrigger {
	wandId := MagicWandIdentifierObj.Apply(wand, program).String()
	return PredicateTriggerObj.Apply(rt.Tuple3[string, Term, []Term]{F1: wandId, F2: sm, F3: args})
}

// ResourceLookupT: object ResourceLookup
type ResourceLookupT struct{ _ byte }

var ResourceLookup = &ResourceLookupT{}

// Apply: def apply(resource: ast.Resource, sm: Term, args: Seq[Term], program: ast.Program): Term
func (o *ResourceLookupT) Apply(resource silver.Resource, sm Term, args []Term, program *silver.Program) Term {
	switch r := resource.(type) {
	case *silver.Field:
		rt.Assert(len(args) == 1, nil)
		return o.Apply2(r, sm, args[0])
	case *silver.Predicate:
		return o.Apply3(r, sm, args)
	case *silver.MagicWand:
		return o.Apply4(r, sm, args, program)
	}
	panic(rt.NewMatchError(resource))
}

// Apply2: def apply(field: ast.Field, sm: Term, rcvr: Term): Lookup
func (o *ResourceLookupT) Apply2(field *silver.Field, sm Term, rcvr Term) *Lookup {
	return LookupObj.Apply(rt.Tuple3[string, Term, Term]{F1: field.Name(), F2: sm, F3: rcvr})
}

// Apply3: def apply(predicate: ast.Predicate, sm: Term, args: Seq[Term]): PredicateLookup
func (o *ResourceLookupT) Apply3(predicate *silver.Predicate, sm Term, args []Term) *PredicateLookup {
	return PredicateLookupObj.Apply(rt.Tuple3[string, Term, []Term]{F1: predicate.Name(), F2: sm, F3: args})
}

// Apply4: def apply(wand: ast.MagicWand, sm: Term, args: Seq[Term], program: ast.Program): PredicateLookup
func (o *ResourceLookupT) Apply4(wand *silver.MagicWand, sm Term, args []Term, program *silver.Program) *PredicateLookup {
	wandId := MagicWandIdentifierObj.Apply(wand, program).String()
	return PredicateLookupObj.Apply(rt.Tuple3[string, Term, []Term]{F1: wandId, F2: sm, F3: args})
}

// ResourcePermissionLookupT: object ResourcePermissionLookup
type ResourcePermissionLookupT struct{ _ byte }

var ResourcePermissionLookup = &ResourcePermissionLookupT{}

// Apply: def apply(resource: ast.Resource, sm: Term, args: Seq[Term], program: ast.Program): Term
func (o *ResourcePermissionLookupT) Apply(resource silver.Resource, sm Term, args []Term, program *silver.Program) Term {
	switch r := resource.(type) {
	case *silver.Field:
		rt.Assert(len(args) == 1, nil)
		return o.Apply2(r, sm, args[0])
	case *silver.Predicate:
		return o.Apply3(r, sm, args)
	case *silver.MagicWand:
		return o.Apply4(r, sm, args, program)
	}
	panic(rt.NewMatchError(resource))
}

// Apply2: def apply(field: ast.Field, sm: Term, rcvr: Term): PermLookup
func (o *ResourcePermissionLookupT) Apply2(field *silver.Field, sm Term, rcvr Term) *PermLookup {
	return PermLookupObj.Apply(rt.Tuple3[string, Term, Term]{F1: field.Name(), F2: sm, F3: rcvr})
}

// Apply3: def apply(predicate: ast.Predicate, sm: Term, args: Seq[Term]): PredicatePermLookup
func (o *ResourcePermissionLookupT) Apply3(predicate *silver.Predicate, sm Term, args []Term) *PredicatePermLookup {
	return PredicatePermLookupObj.Apply(rt.Tuple3[string, Term, []Term]{F1: predicate.Name(), F2: sm, F3: args})
}

// Apply4: def apply(wand: ast.MagicWand, sm: Term, args: Seq[Term], program: ast.Program): PredicatePermLookup
func (o *ResourcePermissionLookupT) Apply4(wand *silver.MagicWand, sm Term, args []Term, program *silver.Program) *PredicatePermLookup {
	wandId := MagicWandIdentifierObj.Apply(wand, program).String()
	return PredicatePermLookupObj.Apply(rt.Tuple3[string, Term, []Term]{F1: wandId, F2: sm, F3: args})
}

/* Sort wrappers */

// SortWrapper: class SortWrapper(val t: Term, val to: Sort) extends Term with ConditionalFlyweight[(Term, Sort), SortWrapper]
//
// Note: Sort wrappers should probably not be used as (outermost) triggers
// because they are optimised away if wrapped `t` already has sort `to`.
type SortWrapper struct {
	CondFlyweight
	TermBase
	t    Term
	to   Sort
	sort Sort
}

func NewSortWrapper(t Term, to Sort) *SortWrapper { sourceTermNativeGuard(t);if sourceSortMarked(to){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected SortWrapper native construction held"})};
	rt.Assert((rt.Equal(t.Sort(), Snap) || rt.Equal(to, Snap)) && !rt.Equal(t.Sort(), to), func() string {
		return fmt.Sprintf("Unexpected sort wrapping of %s from %s to %s", rt.Str(t), rt.Str(t.Sort()), rt.Str(to))
	})
	x := &SortWrapper{t: t, to: to, sort: to}
	x.initCF(x, rt.Tuple2[Term, Sort]{F1: t, F2: to})
	x.InitSelf(x)
	return x
}

func (*SortWrapper) Is_Term()     {}
func (x *SortWrapper) T() Term    { return x.t }
func (x *SortWrapper) To() Sort   { return x.to }
func (x *SortWrapper) Sort() Sort { return x.sort }

// String: override lazy val toString = t.toString
func (x *SortWrapper) String() string {
	return x.toString.Get(func() string {
		return rt.Str(x.t)
	})
}

// SortWrapperObjT: object SortWrapper extends CondFlyweightTermFactory[(Term, Sort), SortWrapper]
type SortWrapperObjT struct {
 sourceModule *sourceSelectedFactoryOwner
 sourceNativeWrapper bool
	condFlyweightFactoryBase[rt.Tuple2[Term, Sort], *SortWrapper]
}

var SortWrapperObj = &SortWrapperObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[rt.Tuple2[Term, Sort], *SortWrapper]()}

// Apply: override def apply(v0: (Term, Sort))
func (o *SortWrapperObjT) Apply(v0 rt.Tuple2[Term, Sort]) Term { o.requireOrdinarySortWrapperModule();sourceTermNativeGuard(v0.F1);if sourceSortMarked(v0.F2){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected SortWrapper native input held"})};
	t, to := v0.F1, v0.F2
	if rt.Equal(t.Sort(), to) {
		return t
	}
	if sw, ok := t.(*SortWrapper); ok && rt.Equal(sw.T().Sort(), to) {
		return sw.T()
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Term, Sort)): SortWrapper
func (o *SortWrapperObjT) ActualCreate(args rt.Tuple2[Term, Sort]) *SortWrapper { o.requireOrdinarySortWrapperModule();
	return NewSortWrapper(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *SortWrapperObjT) CreateIfNonExistent(args rt.Tuple2[Term, Sort]) *SortWrapper { o.requireOrdinarySortWrapperModule();sourceTermNativeGuard(args.F1);if sourceSortMarked(args.F2){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected SortWrapper native input held"})};
	return cfCreate(o.pool, args, o.ActualCreate)
}

/* Other terms */

// Distinct: class Distinct(val ts: Set[DomainFun]) extends BooleanTerm with ConditionalFlyweight[Set[DomainFun], Distinct]
type Distinct struct {
    sourceDistinct *sourceDistinctOwner
	CondFlyweight
	TermBase
	ts rt.Set[*DomainFun]
}

func NewDistinct(ts rt.Set[*DomainFun]) *Distinct {
    sourceDistinctNativeInputs(ts)
	rt.Assert(ts.Len() >= 2, func() string { return "Distinct requires at least two terms" })
	x := &Distinct{ts: ts}
	x.initCF(x, ts)
	x.InitSelf(x)
	return x
}

func (*Distinct) Is_Term()                      {}
func (*Distinct) Is_BooleanTerm()               {}
func (x *Distinct) Ts() rt.Set[*DomainFun]      { x.requireOrdinaryDistinct();return x.ts }
func (x *Distinct) Symbols() rt.Set[*DomainFun] { x.requireOrdinaryDistinct();return x.ts } // Ts, as bound by the Distinct(symbols) patterns
func (x *Distinct) Sort() Sort {if x.sourceDistinct!=nil{if !sourceDistinctKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Distinct owner"})};return x.sourceDistinct.sort};return Bool}

// String: override lazy val toString = s"Distinct($ts)"
func (x *Distinct) String() string {
    if x.sourceDistinct!=nil{v,k:=sourceDistinctString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Distinct String"})};return v}
	return x.toString.Get(func() string {
		return fmt.Sprintf("Distinct(%s)", rt.Str(x.ts))
	})
}

// DistinctObjT: object Distinct extends CondFlyweightTermFactory[Set[DomainFun], Distinct]
type DistinctObjT struct {
    sourceModule *sourceSelectedFactoryOwner
	condFlyweightFactoryBase[rt.Set[*DomainFun], *Distinct]
}

var DistinctObj = &DistinctObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[rt.Set[*DomainFun], *Distinct]()}

// Apply: override def apply(ts: Set[DomainFun]): Term
func (o *DistinctObjT) Apply(ts rt.Set[*DomainFun]) Term {
    sourceSelectedFactoryNativeGuard(o.sourceModule);sourceDistinctNativeInputs(ts)
	if ts.Len() >= 2 {
		return cfCreate(o.pool, ts, o.ActualCreate)
	}
	return TrueObj
}

// ActualCreate: override def actualCreate(args: Set[DomainFun]): Distinct
func (o *DistinctObjT) ActualCreate(args rt.Set[*DomainFun]) *Distinct {sourceSelectedFactoryNativeGuard(o.sourceModule);return NewDistinct(args)}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *DistinctObjT) CreateIfNonExistent(args rt.Set[*DomainFun]) *Distinct {
    sourceSelectedFactoryNativeGuard(o.sourceModule);sourceDistinctNativeInputs(args)
	return cfCreate(o.pool, args, o.ActualCreate)
}

// Let: class Let(val bindings: Map[Var, Term], val body: Term) extends Term with ConditionalFlyweight[(Map[Var, Term], Term), Let]
type Let struct {
 sourceLet *sourceLetOwner
	CondFlyweight
	TermBase
	bindings rt.Map[*Var, Term]
	body     Term
	sort     Sort
}

func NewLet(bindings rt.Map[*Var, Term], body Term) *Let {
 sourceTermNativeGuard(body);for _,p:=range bindings.Entries(){sourceTermNativeGuard(p.F1);sourceTermNativeGuard(p.F2)}
	rt.Assert(bindings.NonEmpty(), func() string { return "Let needs to bind at least one variable" })
	x := &Let{bindings: bindings, body: body, sort: body.Sort()}
	x.initCF(x, rt.Tuple2[rt.Map[*Var, Term], Term]{F1: bindings, F2: body})
	x.InitSelf(x)
	return x
}

func (*Let) Is_Term()                       {}
func (x *Let) Bindings() rt.Map[*Var, Term] { if x.sourceLet!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Let raw bindings held"})};return x.bindings }
func (x *Let) Body() Term                   { if x.sourceLet!=nil{x.requireSourceLet()};return x.body }
func (x *Let) Sort() Sort                   { if x.sourceLet!=nil{x.requireSourceLet()};return x.sort }

// String: override lazy val toString = s"let ${bindings.map(p => s"${p._1} = ${p._2}")} in $body"
func (x *Let) String() string {
 if x.sourceLet!=nil{v,k:=sourceLetString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Let String unavailable"})};return v}
	return x.toString.Get(func() string {
		parts := []string{}
		for _, e := range x.bindings.Entries() {
			parts = append(parts, fmt.Sprintf("%s = %s", rt.Str(e.F1), rt.Str(e.F2)))
		}
		return fmt.Sprintf("let %s in %s", rt.Str(parts), rt.Str(x.body))
	})
}

// LetObjT: object Let extends CondFlyweightTermFactory[(Map[Var, Term], Term), Let]
type LetObjT struct {
 sourceModule *sourceSelectedFactoryOwner
 sourceNativeLet bool
	condFlyweightFactoryBase[rt.Tuple2[rt.Map[*Var, Term], Term], *Let]
}

var LetObj = &LetObjT{condFlyweightFactoryBase:newCondFlyweightFactoryBase[rt.Tuple2[rt.Map[*Var, Term], Term], *Let]()}

// Apply2: def apply(v: Var, t: Term, body: Term): Term = apply(Map(v -> t), body)
func (o *LetObjT) Apply2(v *Var, t Term, body Term) Term {
 o.requireOrdinaryLetFactory();sourceTermNativeGuard(v);sourceTermNativeGuard(t);sourceTermNativeGuard(body)
	return o.Apply(rt.Tuple2[rt.Map[*Var, Term], Term]{F1: rt.MapOf(rt.Tuple2[*Var, Term]{F1: v, F2: t}), F2: body})
}

// Apply3: def apply(vs: Seq[Var], ts: Seq[Term], body: Term): Term = apply(toMap(vs zip ts), body)
func (o *LetObjT) Apply3(vs []*Var, ts []Term, body Term) Term {
 o.requireOrdinaryLetFactory();sourceTermNativeGuard(body);for _,v:=range vs{sourceTermNativeGuard(v)};for _,t:=range ts{sourceTermNativeGuard(t)}
	pairs := []rt.Tuple2[*Var, Term]{}
	for i := range vs {
		if i < len(ts) {
			pairs = append(pairs, rt.Tuple2[*Var, Term]{F1: vs[i], F2: ts[i]})
		}
	}
	return o.Apply(rt.Tuple2[rt.Map[*Var, Term], Term]{F1: rt.MapOf(pairs...), F2: body})
}

// Apply: override def apply(v0: (Map[Var, Term], Term)): Term
func (o *LetObjT) Apply(v0 rt.Tuple2[rt.Map[*Var, Term], Term]) Term {
 o.requireOrdinaryLetFactory();sourceTermNativeGuard(v0.F2);for _,p:=range v0.F1.Entries(){sourceTermNativeGuard(p.F1);sourceTermNativeGuard(p.F2)}
	bindings, body := v0.F1, v0.F2
	if bindings.IsEmpty() {
		return body
	}
	return cfCreate(o.pool, v0, o.ActualCreate)
}

// ActualCreate: override def actualCreate(args: (Map[Var, Term], Term)): Let
func (o *LetObjT) ActualCreate(args rt.Tuple2[rt.Map[*Var, Term], Term]) *Let {
 o.requireOrdinaryLetFactory()
	return NewLet(args.F1, args.F2)
}

// CreateIfNonExistent: GeneralCondFlyweightFactory.createIfNonExistent(args: T): V
func (o *LetObjT) CreateIfNonExistent(args rt.Tuple2[rt.Map[*Var, Term], Term]) *Let {
 o.requireOrdinaryLetFactory();sourceTermNativeGuard(args.F2);for _,p:=range args.F1.Entries(){sourceTermNativeGuard(p.F1);sourceTermNativeGuard(p.F2)}
	return cfCreate(o.pool, args, o.ActualCreate)
}

/* Predefined terms */

// PredefT: object predef. The vals are lazy because a Scala object is initialised on first use, i.e. after the
// configuration that decides about the flyweight pools has been set; each val is one object.
type PredefT struct {
 sourcePredef *sourcePredefOwner
	qs   rt.Lazy[*Var]
	qr   rt.Lazy[*Var]
	zero rt.Lazy[*IntLiteral]
	one  rt.Lazy[*IntLiteral]
}

var Predef = &PredefT{}

// Qs: val ?s = Var(Identifier("s@$"), sorts.Snap, false) // with SnapshotTerm
func (o *PredefT) Qs() *Var {
 if o.sourcePredef!=nil{o.requireSourcePredef();return o.sourcePredef.qs}
	return o.qs.Get(func() *Var {
		return VarObj.Apply(rt.Tuple3[Identifier, Sort, bool]{F1: IdentifierObj.Apply("s@$"), F2: Snap, F3: false})
	})
}

// Qr: val ?r = Var(Identifier("r"), sorts.Ref, false)
func (o *PredefT) Qr() *Var {
 if o.sourcePredef!=nil{o.requireSourcePredef();return o.sourcePredef.qr}
	return o.qr.Get(func() *Var {
		return VarObj.Apply(rt.Tuple3[Identifier, Sort, bool]{F1: IdentifierObj.Apply("r"), F2: Ref, F3: false})
	})
}

// Zero: val Zero = IntLiteral(0)
func (o *PredefT) Zero() *IntLiteral {
 if o.sourcePredef!=nil{o.requireSourcePredef();return o.sourcePredef.zero}
	return o.zero.Get(func() *IntLiteral { return IntLiteralObj.Apply(big.NewInt(0)) })
}

// One: val One = IntLiteral(1)
func (o *PredefT) One() *IntLiteral {
 if o.sourcePredef!=nil{o.requireSourcePredef();return o.sourcePredef.one}
	return o.one.Get(func() *IntLiteral { return IntLiteralObj.Apply(big.NewInt(1)) })
}

/* Convenience functions */

// PermsT: object perms
type PermsT struct{ _ byte }

var Perms = &PermsT{}

// IsNonNegative: def IsNonNegative(p: Term): Term = Or(p === NoPerm, IsPositive(p))
// All basic static simplifications should be covered by Equals,
// IsPositive and or
func (*PermsT) IsNonNegative(p Term) Term {
	return OrObj.Apply(p.EqEqEq(NoPerm), Perms.IsPositive(p))
}

// IsNonNegative2: def IsNonNegative(e: ast.Exp)(pos, info, errT): ast.Exp = ast.GeCmp(e, ast.NoPerm()())(pos, info, errT)
func (*PermsT) IsNonNegative2(e silver.Exp, pos silver.Position, info silver.Info, errT silver.ErrorTrafo) silver.Exp {
	return silver.NewGeCmp(e, silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), pos, info, errT)
}

// IsPositive: def IsPositive(p: Term): Term
func (*PermsT) IsPositive(p Term) Term {
	if pl, ok := p.(PermLiteral); ok {
		return BooleanLiteralObj.Apply(pl.Literal().Gt(silver.Common_RationalObj.Zero()))
	}
	return PermLessObj.Apply(rt.Tuple2[Term, Term]{F1: NoPerm, F2: p})
}

// IsPositive2: def IsPositive(e: ast.Exp)(pos, info, errT): ast.Exp = ast.GtCmp(e, ast.NoPerm()())(pos, info, errT)
func (*PermsT) IsPositive2(e silver.Exp, pos silver.Position, info silver.Info, errT silver.ErrorTrafo) silver.Exp {
	return silver.NewGtCmp(e, silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), pos, info, errT)
}

// IsNonPositive: def IsNonPositive(p: Term): Term
func (*PermsT) IsNonPositive(p Term) Term {
	if pl, ok := p.(PermLiteral); ok {
		return BooleanLiteralObj.Apply(pl.Literal().Le(silver.Common_RationalObj.Zero()))
	}
	return OrObj.Apply(p.EqEqEq(NoPerm), PermLessObj.Apply(rt.Tuple2[Term, Term]{F1: p, F2: NoPerm}))
}

// IsNonPositive2: def IsNonPositive(e: ast.Exp)(pos, info, errT): ast.Exp = ast.LeCmp(e, ast.NoPerm()())(pos, info, errT)
func (*PermsT) IsNonPositive2(e silver.Exp, pos silver.Position, info silver.Info, errT silver.ErrorTrafo) silver.Exp {
	return silver.NewLeCmp(e, silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), pos, info, errT)
}

// BigPermSum: def BigPermSum(it: Iterable[Term], f: Term => Term = t => t): Term
func (*PermsT) BigPermSum(it []Term, f func(Term) Term) Term {
	binaryPermPlus := func(t0 Term, t1 Term) Term {
		return PermPlusObj.Apply(rt.Tuple2[Term, Term]{F1: t0, F2: t1})
	}
	return UtilsPkg.MapReduceLeft[Term](it, f, binaryPermPlus, NoPerm)
}

/* Utility functions */

// UtilsT: object utils
type UtilsT struct{ _ byte }

var Utils = &UtilsT{}

// ConsumeExactRead: def consumeExactRead(fp: Term, constrainableARPs: InsertionOrderedSet[Var]): Boolean
func (u *UtilsT) ConsumeExactRead(fp Term, constrainableARPs *InsertionOrderedSet[*Var]) bool {
	switch x := fp.(type) {
	case *Var:
		return !constrainableARPs.Contains(x)
	case *PermPlus:
		return u.ConsumeExactRead(x.P0(), constrainableARPs) || u.ConsumeExactRead(x.P1(), constrainableARPs)
	case *PermMinus:
		return u.ConsumeExactRead(x.P0(), constrainableARPs) || u.ConsumeExactRead(x.P1(), constrainableARPs)
	case *PermTimes:
		return u.ConsumeExactRead(x.P0(), constrainableARPs) && u.ConsumeExactRead(x.P1(), constrainableARPs)
	case *IntPermTimes:
		return u.ConsumeExactRead(x.P1(), constrainableARPs)
	case *PermIntDiv:
		return u.ConsumeExactRead(x.P0(), constrainableARPs)
	case *PermPermDiv:
		return u.ConsumeExactRead(x.P0(), constrainableARPs) && u.ConsumeExactRead(x.P1(), constrainableARPs)
	case *PermMin:
		return u.ConsumeExactRead(x.P0(), constrainableARPs) || u.ConsumeExactRead(x.P1(), constrainableARPs)
	case *Ite:
		if rt.Equal(x.T2(), NoPerm) {
			return u.ConsumeExactRead(x.T1(), constrainableARPs)
		}
		if rt.Equal(x.T1(), NoPerm) {
			return u.ConsumeExactRead(x.T2(), constrainableARPs)
		}
		return u.ConsumeExactRead(x.T1(), constrainableARPs) || u.ConsumeExactRead(x.T2(), constrainableARPs)
	default:
		return true
	}
}

// AssertSort: def assertSort(t: Term, desc: => String, s: Sort): Unit
func (u *UtilsT) AssertSort(t Term, desc func() string, s Sort) {
	rt.Assert(rt.Equal(t.Sort(), s), func() string {
		return fmt.Sprintf("Expected %s %s to be of sort %s, but found %s.", desc(), rt.Str(t), rt.Str(s), rt.Str(t.Sort()))
	})
}

// AssertSort2: def assertSort(t: Term, desc: => String, xs: Seq[Sort]): Unit
func (u *UtilsT) AssertSort2(t Term, desc func() string, xs []Sort) {
	rt.Assert(rt.Contains(xs, t.Sort()), func() string {
		return fmt.Sprintf("Expected %s %s to be one of sorts %s, but found %s.", desc(), rt.Str(t), rt.Str(xs), rt.Str(t.Sort()))
	})
}

// AssertSort3: def assertSort(t: Term, desc: => String, sortDesc: String, f: Sort => Boolean): Unit
func (u *UtilsT) AssertSort3(t Term, desc func() string, sortDesc string, f func(Sort) bool) {
	rt.Assert(f(t.Sort()), func() string {
		return fmt.Sprintf("Expected %s %s to be of sort %s, but found %s.", desc(), rt.Str(t), sortDesc, rt.Str(t.Sort()))
	})
}

// AssertSameSorts: def assertSameSorts[S <: Sort with Product : ClassTag](t0: Term, t1: Term): Unit
func (u *UtilsT) AssertSameSorts[S any](t0 Term, t1 Term) {
	s0, ok0 := any(t0.Sort()).(S)
	_, ok1 := any(t1.Sort()).(S)
	same := false
	if ok0 && ok1 {
		p0, isP0 := any(t0.Sort()).(rt.Product)
		p1, isP1 := any(t1.Sort()).(rt.Product)
		if isP0 && isP1 {
			e0, e1 := p0.ProductElements(), p1.ProductElements()
			if len(e0) == len(e1) {
				same = true
				for i := range e0 {
					if !rt.Equal(e0[i], e1[i]) {
						same = false
						break
					}
				}
			}
		}
	}
	rt.Assert(same, func() string {
		clazz := reflect.TypeOf(s0).Elem().Name()
		return fmt.Sprintf("Expected both operands to be of sort %s(S1,S2,...), "+
			"but found %s (%s) and %s (%s)", clazz, rt.Str(t0), rt.Str(t0.Sort()), rt.Str(t1), rt.Str(t1.Sort()))
	})
}

// AssertExpectedSorts: def assertExpectedSorts(applicable: Applicable, args: Seq[Term]): Unit
func (u *UtilsT) AssertExpectedSorts(applicable Applicable, args []Term) {
	rt.Assert(len(applicable.ArgSorts()) == len(args), func() string {
		return fmt.Sprintf("Expected %d arguments for %s, but got %d", len(applicable.ArgSorts()), rt.Str(applicable.Id()), len(args))
	})
	for i := range args {
		s := applicable.ArgSorts()[i]
		t := args[i]
		rt.Assert(rt.Equal(s, t.Sort()), func() string {
			return fmt.Sprintf("Expected %d-th argument of %s to be of sort %s, but got %s of sort %s", i, rt.Str(applicable.Id()), rt.Str(s), rt.Str(t), rt.Str(t.Sort()))
		})
	}
}

// CartesianProduct: def cartesianProduct[A](xs: Iterable[Iterable[A]]): Seq[Seq[A]]
//
// Taken from http://stackoverflow.com/a/8569263.
// Computes the cartesian product of `xs`.
func (u *UtilsT) CartesianProduct[A any](xs [][]A) [][]A {
	acc := [][]A{{}}
	for _, y := range xs {
		next := [][]A{}
		for _, a := range acc {
			for _, b := range y {
				row := append([]A{}, a...)
				row = append(row, b)
				next = append(next, row)
			}
		}
		acc = next
	}
	return acc
}

// ImplicitsObjT: object implicits
type ImplicitsObjT struct{ _ byte }

var ImplicitsObj = &ImplicitsObjT{}

// IntToTerm: implicit def intToTerm(i: Int): IntLiteral
func (*ImplicitsObjT) IntToTerm(i int) *IntLiteral {
	return IntLiteralObj.Apply(big.NewInt(int64(i)))
}

// BoolToTerm: implicit def boolToTerm(b: Boolean): BooleanLiteral
func (*ImplicitsObjT) BoolToTerm(b bool) BooleanLiteral { return BooleanLiteralObj.Apply(b) }

func(o *IntLiteralObjT) Unapply(v *IntLiteral) rt.Option[*big.Int]{sourceSelectedFactoryNativeGuard(o.sourceModule);return o.condFlyweightFactoryBase.Unapply(v)}

func(o *AppObjT) Unapply(v *App) rt.Option[rt.Tuple2[Applicable,[]Term]]{sourceSelectedFactoryNativeGuard(o.sourceModule);return o.condFlyweightFactoryBase.Unapply(v)}
