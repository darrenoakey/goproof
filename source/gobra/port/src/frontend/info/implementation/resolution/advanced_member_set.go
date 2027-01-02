// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/resolution/AdvancedMemberSet.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package resolution

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// Record mirrors `type Record = (M, Vector[MemberPath], Int)`.
type Record[M st.TypeMember] struct {
	Member M
	Path   []MemberPath
	Length int
	sourceRecord *sourceMemberRecordOwner[M]
}

// AdvancedMemberSet mirrors `class AdvancedMemberSet[M <: TypeMember] private (internal, duplicates)`.
// The constructor is private in Scala; use AdvancedMemberSetInit or AdvancedMemberSetEmpty.
// Scala maps iterate in unspecified order, and so does Go; the order of results from
// Collect, Map and FlatMap is therefore unspecified in both, as upstream.
type AdvancedMemberSet[M st.TypeMember] struct {
	internal   map[string]Record[M]
	duplicates map[string]struct{}
}

// Rank mirrors `path.count { case _: Next | _: EmbeddedInterface => true; case _ => false }`.
func Rank(path []MemberPath) int {
	count := 0
	for _, p := range path {
		switch p.(type) {
		case *Next, *EmbeddedInterface:
			count++
		}
	}
	return count
}

// Rank is the method form on a set, mirroring `def rank(path)` (it does not depend on the set).
func (s *AdvancedMemberSet[M]) Rank(path []MemberPath) int { return Rank(path) }

func (s *AdvancedMemberSet[M]) keys() map[string]struct{} {
	keys := make(map[string]struct{}, len(s.internal))
	for k := range s.internal {
		keys[k] = struct{}{}
	}
	return keys
}

// Union mirrors `union(other)`: for keys in both, the record with the smaller length wins;
// equal lengths mark the key as duplicated.
func (s *AdvancedMemberSet[M]) Union(other *AdvancedMemberSet[M]) *AdvancedMemberSet[M] {
	keys := s.keys()
	for k := range other.internal {
		keys[k] = struct{}{}
	}
	newMap := make(map[string]Record[M], len(keys))
	var newDups []string
	for k := range keys {
		l, lok := s.internal[k]
		r, rok := other.internal[k]
		switch {
		case lok && rok:
			if l.Length < r.Length {
				newMap[k] = l
			} else {
				newMap[k] = r
			}
			if l.Length == r.Length {
				newDups = append(newDups, k)
			}
		case lok:
			newMap[k] = l
		case rok:
			newMap[k] = r
		default:
			util.Violation("Key not used by operand of union")
		}
	}
	dups := make(map[string]struct{}, len(s.duplicates)+len(other.duplicates)+len(newDups))
	for k := range s.duplicates {
		dups[k] = struct{}{}
	}
	for k := range other.duplicates {
		dups[k] = struct{}{}
	}
	for _, k := range newDups {
		dups[k] = struct{}{}
	}
	return &AdvancedMemberSet[M]{internal: newMap, duplicates: dups}
}

// updatePath mirrors the private helper: applies f to every record.
func (s *AdvancedMemberSet[M]) updatePath(f func(Record[M]) Record[M]) *AdvancedMemberSet[M] {
	newMap := make(map[string]Record[M], len(s.internal))
	for k, v := range s.internal {
		newMap[k] = f(v)
	}
	return &AdvancedMemberSet[M]{internal: newMap, duplicates: s.duplicates}
}

func prepend[M st.TypeMember](head MemberPath) func(Record[M]) Record[M] {
	return func(r Record[M]) Record[M] {
		path := make([]MemberPath, 0, len(r.Path)+1)
		path = append(path, head)
		path = append(path, r.Path...)
		r.Path = path
		return r
	}
}

func bump[M st.TypeMember](f func(Record[M]) Record[M]) func(Record[M]) Record[M] {
	return func(r Record[M]) Record[M] {
		r = f(r)
		r.Length++
		return r
	}
}

// Surface mirrors `surface = updatePath { (m, Underlying +: p, l) }`.
func (s *AdvancedMemberSet[M]) Surface() *AdvancedMemberSet[M] {
	return s.updatePath(prepend[M](&Underlying{}))
}

// Promote mirrors `promote(f: Embbed) = updatePath { (m, Next(f) +: p, l + 1) }`.
func (s *AdvancedMemberSet[M]) Promote(f *st.Embbed) *AdvancedMemberSet[M] {
	return s.updatePath(bump(prepend[M](NewNext(f))))
}

// PromoteItf mirrors `promoteItf(id) = updatePath { (m, EmbeddedInterface(id) +: p, l + 1) }`.
func (s *AdvancedMemberSet[M]) PromoteItf(id string) *AdvancedMemberSet[M] {
	return s.updatePath(bump(prepend[M](NewEmbeddedInterface(id))))
}

// Ref mirrors `ref = updatePath { (m, Deref +: p, l) }`.
func (s *AdvancedMemberSet[M]) Ref() *AdvancedMemberSet[M] {
	return s.updatePath(prepend[M](&Deref{}))
}

// Deref mirrors `deref = updatePath { (m, Ref +: p, l) }`.
func (s *AdvancedMemberSet[M]) Deref() *AdvancedMemberSet[M] {
	return s.updatePath(prepend[M](&Ref{}))
}

// Lookup mirrors `lookup(key) = internal.get(key).map(_._1)`.
func (s *AdvancedMemberSet[M]) Lookup(key string) (M, bool) {
	r, ok := s.internal[key]
	return r.Member, ok
}

// LookupWithPath mirrors `lookupWithPath(key) = internal.get(key).map(r => (r._1, r._2))`.
func (s *AdvancedMemberSet[M]) LookupWithPath(key string) (M, []MemberPath, bool) {
	r, ok := s.internal[key]
	return r.Member, r.Path, ok
}

// Filter mirrors `filter(f) = new AdvancedMemberSet(internal.filter((key, _) => f(internal(key)._1)), duplicates)`.
func (s *AdvancedMemberSet[M]) Filter(f func(M) bool) *AdvancedMemberSet[M] {
	newMap := make(map[string]Record[M], len(s.internal))
	for k, v := range s.internal {
		if f(v.Member) {
			newMap[k] = v
		}
	}
	return &AdvancedMemberSet[M]{internal: newMap, duplicates: s.duplicates}
}

// Collect mirrors `collect(f: (String, M) ==> T)`: f is a partial function, passed as a
// function returning (value, defined).
func Collect[T any, M st.TypeMember](s *AdvancedMemberSet[M], f func(string, M) (T, bool)) []T {
	var out []T
	for n, r := range s.internal {
		if v, defined := f(n, r.Member); defined {
			out = append(out, v)
		}
	}
	return out
}

// Forall mirrors `forall(f: (String, (M, Vector[MemberPath])) => Boolean)`.
func (s *AdvancedMemberSet[M]) Forall(f func(string, M, []MemberPath) bool) bool {
	for key, r := range s.internal {
		if !f(key, r.Member, r.Path) {
			return false
		}
	}
	return true
}

// Exists mirrors `exists(f)`.
func (s *AdvancedMemberSet[M]) Exists(f func(string, M, []MemberPath) bool) bool {
	for key, r := range s.internal {
		if f(key, r.Member, r.Path) {
			return true
		}
	}
	return false
}

// Map mirrors `map[T](f: (String, (M, Vector[MemberPath])) => T)`.
func Map[T any, M st.TypeMember](s *AdvancedMemberSet[M], f func(string, M, []MemberPath) T) []T {
	out := make([]T, 0, len(s.internal))
	for key, r := range s.internal {
		out = append(out, f(key, r.Member, r.Path))
	}
	return out
}

// FlatMap mirrors `flatMap[T](f: ... => Vector[T])`.
func FlatMap[T any, M st.TypeMember](s *AdvancedMemberSet[M], f func(string, M, []MemberPath) []T) []T {
	var out []T
	for key, r := range s.internal {
		out = append(out, f(key, r.Member, r.Path)...)
	}
	return out
}

// ContainsAll mirrors `containsAll(other) = other.internal.keySet.forall(internal.contains)`.
func (s *AdvancedMemberSet[M]) ContainsAll(other *AdvancedMemberSet[M]) bool {
	for k := range other.internal {
		if _, ok := s.internal[k]; !ok {
			return false
		}
	}
	return true
}

// ToMap mirrors `toMap = internal.transform((_, value) => value._1)`.
func (s *AdvancedMemberSet[M]) ToMap() map[string]M {
	out := make(map[string]M, len(s.internal))
	for k, v := range s.internal {
		out[k] = v.Member
	}
	return out
}

// Valid mirrors `valid = duplicates.isEmpty`.
func (s *AdvancedMemberSet[M]) Valid() bool { return len(s.duplicates) == 0 }

// Errors mirrors `errors(src) = duplicates.flatMap(n => message(src, s"type $src has member $n more than once")).toVector`.
func (s *AdvancedMemberSet[M]) Errors(src ast.PType) []sourcebase.Message {
	var out []sourcebase.Message
	for n := range s.duplicates {
		out = append(out, sourcebase.ErrorMessage(src, fmt.Sprintf("type %s has member %s more than once", src, n), true)...)
	}
	return out
}

// extractMemberName mirrors the local def in `init`.
func extractMemberName(tm st.TypeMember) string {
	switch t := tm.(type) {
	case *st.MethodImpl:
		return t.Decl.Id.Name
	case *st.MethodSpec:
		return t.Spec.Id.Name
	case *st.MPredicateImpl:
		return t.Decl.Id.Name
	case *st.MPredicateSpec:
		return t.Decl.Id.Name
	case *st.Field:
		return t.Decl.Id.Name
	case *st.Embbed:
		return t.Decl.Id.Name
	case st.AdtMember:
		return t.GetName()
	case *st.AdtClause:
		return t.GetName()
	case st.BuiltInMethodLike:
		return t.Tag().Identifier()
	case *st.DomainFunction:
		return t.Decl.Id.Name
	}
	panic("unmatched member in AdvancedMemberSet.init extractMemberName")
}

// AdvancedMemberSetInit mirrors `init[M](s: IterableOnce[M])`.
func AdvancedMemberSetInit[M st.TypeMember](s []M) *AdvancedMemberSet[M] {
	type pair struct {
		name   string
		member M
	}
	var nmp []pair
	for _, tm := range s {
		nmp = append(nmp, pair{extractMemberName(tm), tm})
	}
	groups := make(map[string][]string)
	member := make(map[string]M)
	for _, p := range nmp {
		groups[p.name] = append(groups[p.name], p.name)
		member[p.name] = p.member
	}
	var dups []string
	for x, ys := range groups {
		if len(ys) > 1 {
			dups = append(dups, x)
		}
	}
	internal := make(map[string]Record[M], len(groups))
	for n := range groups {
		internal[n] = Record[M]{Member: member[n], Path: []MemberPath{}, Length: 0}
	}
	dupSet := make(map[string]struct{}, len(dups))
	for _, d := range dups {
		dupSet[d] = struct{}{}
	}
	return &AdvancedMemberSet[M]{internal: internal, duplicates: dupSet}
}

// AdvancedMemberSetEmpty mirrors `empty[M]`.
func AdvancedMemberSetEmpty[M st.TypeMember]() *AdvancedMemberSet[M] {
	return &AdvancedMemberSet[M]{internal: map[string]Record[M]{}, duplicates: map[string]struct{}{}}
}

// AdvancedMemberSetUnion mirrors the companion `union[M](mss: Vector[...])`:
// 0 => empty, 1 => head, else fold with the instance union.
func AdvancedMemberSetUnion[M st.TypeMember](mss []*AdvancedMemberSet[M]) *AdvancedMemberSet[M] {
	switch len(mss) {
	case 0:
		return AdvancedMemberSetEmpty[M]()
	case 1:
		return mss[0]
	default:
		result := mss[0]
		for _, r := range mss[1:] {
			result = result.Union(r)
		}
		return result
	}
}
