// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
package resolution

import (
	"math/bits"
	"unicode/utf8"

	ast "gobra-direct/ast/frontend"
)

// These are the Scala 2.13.18 collection/product hash operations, used only
// for the closed ordinary struct product cases below.
func duplicateMessageMix(h, data uint32) uint32 {
	k := data * 0xcc9e2d51
	k = bits.RotateLeft32(k, 15) * 0x1b873593
	return bits.RotateLeft32(h^k, 13)*5 + 0xe6546b64
}
func duplicateMessageAvalanche(h uint32) uint32 {
	h ^= h >> 16
	h *= 0x85ebca6b
	h ^= h >> 13
	h *= 0xc2b2ae35
	return h ^ (h >> 16)
}
func duplicateMessageProduct(prefix string, fields ...uint32) uint32 {
	h := scalaMemberStringHash(prefix)
	if len(fields) == 0 {
		return h
	}
	h = duplicateMessageMix(0xcafebabe, h)
	for _, x := range fields {
		h = duplicateMessageMix(h, x)
	}
	return duplicateMessageAvalanche(h ^ uint32(len(fields)))
}
func duplicateMessageVector(elems []uint32) uint32 {
	seed := scalaMemberStringHash("Seq")
	if len(elems) >= 2 {
		delta := elems[1] - elems[0]
		rangeHash := true
		for i := 2; i < len(elems); i++ {
			if delta == 0 || elems[i]-elems[i-1] != delta {
				rangeHash = false
				break
			}
		}
		if rangeHash {
			h := duplicateMessageMix(seed, elems[0])
			h = duplicateMessageMix(h, delta)
			return duplicateMessageAvalanche(duplicateMessageMix(h, elems[len(elems)-1]))
		}
	}
	h := seed
	for _, x := range elems {
		h = duplicateMessageMix(h, x)
	}
	return duplicateMessageAvalanche(h ^ uint32(len(elems)))
}

// Only the source-proven direct scalar clause subset. No AST traversal
// reflection, type formatting used as identity, or numeric products.
func plainStructDuplicateSubjectHash(n *ast.PStructType) (uint32, bool) {
	if n == nil {
		return 0, false
	}
	clauses := make([]uint32, 0, n.Clauses.Len())
	for _, clause := range n.Clauses.Values() {
		group, ok := clause.(*ast.PFieldDecls)
		if !ok || group == nil || group.Fields.Len() == 0 {
			return 0, false
		}
		fields := make([]uint32, 0, group.Fields.Len())
		var first string
		for _, field := range group.Fields.Values() {
			if field == nil || field.Id == nil || !utf8.ValidString(field.Id.Name) {
				return 0, false
			}
			var typ string
			switch x := field.Typ.(type) {
			case *ast.PIntType:
				if x != nil { typ = "PIntType" }
			case *ast.PBoolType:
				if x != nil { typ = "PBoolType" }
			case *ast.PStringType:
				if x != nil { typ = "PStringType" }
			}
			// The pinned pretty-printer's grouped clause requires same type.
			if typ == "" || (first != "" && first != typ) {
				return 0, false
			}
			first = typ
			id := duplicateMessageProduct("PIdnDef", scalaMemberStringHash(field.Id.Name))
			fields = append(fields, duplicateMessageProduct("PFieldDecl", id, duplicateMessageProduct(typ)))
		}
		clauses = append(clauses, duplicateMessageProduct("PFieldDecls", duplicateMessageVector(fields)))
	}
	return duplicateMessageProduct("PStructType", duplicateMessageVector(clauses)), true
}

type duplicateMessageKey struct {
	name string
	hash uint32
}

func plainStructDuplicateCHAMP(keys []duplicateMessageKey, shift uint, out *[]string) {
	// At full-hash collision, the pinned builders keep first input
	// order in the collision node's Vector (all keys here are distinct).
	if shift >= 32 {
		for _, k := range keys {
			*out = append(*out, k.name)
		}
		return
	}
	var slots [32][]duplicateMessageKey
	for _, k := range keys {
		i := (k.hash >> shift) & 31
		slots[i] = append(slots[i], k)
	}
	for _, b := range slots {
		if len(b) == 1 { *out = append(*out, b[0].name) }
	}
	for _, b := range slots {
		if len(b) > 1 { plainStructDuplicateCHAMP(b, shift+5, out) }
	}
}

// PinnedPlainStructDuplicateMessageKeys recovers exact final Set[Message]
// order when this actual struct has a closed scalar product and every
// complete improved Message hash is distinct. It applies only above four:
// small Set representations and tied hashes need original history.
func (s *AdvancedMemberSet[M]) PinnedPlainStructDuplicateMessageKeys(n *ast.PStructType) ([]string, bool) {
	return s.pinnedPlainStructMessages(n, nil)
}

// PinnedDirectPlainStructDuplicateMessageKeys is only for the result of
// structMemberSet on the same direct struct node. For a plain struct, both
// embedded and promoted sets are empty; it rebuilds the original field
// init nmp name vector from the same unprojected ordered Fields() producer.
func (s *AdvancedMemberSet[M]) PinnedDirectPlainStructDuplicateMessageKeys(n *ast.PStructType) ([]string, bool) {
	if len(s.duplicates) <= 4 {
		return nil, false
	}
	if _, known := plainStructDuplicateSubjectHash(n); !known {
		return nil, false // also rules out embeds and ghost wrappers
	}
	fields := n.Fields().Values()
	names := make([]string, 0, len(fields))
	count := make(map[string]int, len(fields))
	for _, field := range fields {
		name := field.Id.Name
		names = append(names, name)
		count[name]++
	}
	var groupOrder []string
	scalaMemberChampOrder(scalaMemberDistinct(names, nil), 0, &groupOrder)
	duplicates := make([]string, 0, len(s.duplicates))
	for _, name := range groupOrder {
		if count[name] <= 1 {
			continue
		}
		if _, inSet := s.duplicates[name]; !inSet {
			return nil, false
		}
		duplicates = append(duplicates, name)
	}
	if len(duplicates) != len(s.duplicates) {
		return nil, false
	}
	// AdvancedMemberSet.init: groups.collect(...).toSet converts the
	// group traversal subsequence to a second CHAMP, this time a Set.
	var duplicateOrder []string
	scalaMemberChampOrder(duplicates, 0, &duplicateOrder)
	return s.pinnedPlainStructMessages(n, duplicateOrder)
}

func (s *AdvancedMemberSet[M]) pinnedPlainStructMessages(n *ast.PStructType, duplicateOrder []string) ([]string, bool) {
	if len(s.duplicates) <= 4 {
		return nil, false
	}
	subject, known := plainStructDuplicateSubjectHash(n)
	if !known {
		return nil, false
	}
	subjectText := n.String()
	if !utf8.ValidString(subjectText) {
		return nil, false
	}
	keys := make([]duplicateMessageKey, 0, len(s.duplicates))
	seen := make(map[uint32]struct{}, len(s.duplicates))
	hasHistory := duplicateOrder != nil
	if !hasHistory {
		duplicateOrder = make([]string, 0, len(s.duplicates))
		for name := range s.duplicates {
			duplicateOrder = append(duplicateOrder, name)
		}
	}
	for _, name := range duplicateOrder {
		if !utf8.ValidString(name) {
			return nil, false
		}
		label := "type " + subjectText + " has member " + name + " more than once"
		h := scalaMemberChampSignal(duplicateMessageProduct("Message", subject, scalaMemberStringHash(label)))
		if _, collision := seen[h]; !hasHistory && collision {
			return nil, false
		}
		seen[h] = struct{}{}
		keys = append(keys, duplicateMessageKey{name, h})
	}
	out := make([]string, 0, len(keys))
	plainStructDuplicateCHAMP(keys, 0, &out)
	return out, true
}
