// Scala (https://www.scala-lang.org)
// Copyright EPFL and Lightbend, Inc. dba Akka
// Licensed under Apache License 2.0
// (http://www.apache.org/licenses/LICENSE-2.0).
//
// Source: Scala 2.13.18 collection/mutable/HashMap.scala, the default
// mutable.Map.empty table used by collection/Iterable.scala groupBy.
// This is the insertion-only, final-iteration subset for Gobra's typed
// receiver grouping. It is dormant: no existing map, lazy owner or receiver
// computation calls it. Exact Scala Type ## and == callbacks are required;
// the immutable HashMap builder and its transform are separate providers.
package implementation

import (
	st "gobra-direct/frontend/info/base"
	"gobra-direct/viper/rt"
)

type receiverMutableVector[M st.TypeMember] struct {
	members []M
}

type receiverMutableNode[M st.TypeMember] struct {
	key st.Type
	hash int32
	group *receiverMutableVector[M]
	next *receiverMutableNode[M]
}

type receiverMutableGroups[M st.TypeMember] struct {
	table []*receiverMutableNode[M]
	threshold int
	size int
	hash func(st.Type) int32
	equal func(st.Type, st.Type) bool
}

// newReceiverMutableGroups is mutable.Map.empty (the default exact HashMap
// class, not a subclass). Its default capacity is 16 and load factor is .75.
func newReceiverMutableGroups[M st.TypeMember](hash func(st.Type) int32, equal func(st.Type, st.Type) bool) *receiverMutableGroups[M] {
	return &receiverMutableGroups[M]{
		table: make([]*receiverMutableNode[M], 16),
		threshold: 12,
		hash: hash,
		equal: equal,
	}
}

// Scala mutable.HashMap.improveHash uses a logical 16-bit shift. Nodes sort
// their improved hashes as signed Java Int values.
func receiverImproveHash(raw int32) int32 {
	return raw ^ int32(uint32(raw)>>16)
}

func (m *receiverMutableGroups[M]) index(hash int32) int {
	return int(uint32(hash) & uint32(len(m.table)-1))
}

// findNode mirrors Node.findNode: equality is asked in key-to-stored-key
// direction only on a hash match, and the sorted bucket bounds the search.
func (m *receiverMutableGroups[M]) findNode(key st.Type, hash int32, idx int) *receiverMutableNode[M] {
	for n := m.table[idx]; n != nil; n = n.next {
		if n.hash == hash && m.equal(key, n.key) {
			return n
		}
		if n.hash > hash {
			return nil
		}
	}
	return nil
}

// put0 is the final getOrElseUpdate insertion scan (with getOld = false).
// It preserves the stored key on an equal key and places a new collision after
// earlier nodes with the same improved hash.
func (m *receiverMutableGroups[M]) put0(key st.Type, group *receiverMutableVector[M], hash int32, idx int) {
	var prev *receiverMutableNode[M]
	n := m.table[idx]
	for n != nil && n.hash <= hash {
		if n.hash == hash && m.equal(key, n.key) {
			n.group = group
			return
		}
		prev, n = n, n.next
	}
	entry := &receiverMutableNode[M]{key: key, hash: hash, group: group, next: n}
	if prev == nil {
		m.table[idx] = entry
	} else {
		prev.next = entry
	}
	m.size++
}

// growDouble mirrors growTable(table.length * 2): stable low/high partition
// of each bucket at the old length bit, without invoking hash or equality.
// Only the default getOrElseUpdate doubling call is needed for groupBy.
func (m *receiverMutableGroups[M]) growDouble() {
	oldLen := len(m.table)
	// JVM Int multiplication wraps at the largest representable table.
	if oldLen == 1<<30 {
		panic(rt.NewRuntimeException("new HashMap table size -2147483648 exceeds maximum"))
	}
	newLen := oldLen * 2
	m.threshold = newLen - newLen/4
	table := make([]*receiverMutableNode[M], newLen)
	if m.size == 0 {
		m.table = table
		return
	}
	copy(table, m.table)
	m.table = table
	for i := 0; i < oldLen; i++ {
		var low, lowTail, high, highTail *receiverMutableNode[M]
		for n := m.table[i]; n != nil; {
			next := n.next
			if uint32(n.hash)&uint32(oldLen) == 0 {
				if lowTail == nil {
					low = n
				} else {
					lowTail.next = n
				}
				lowTail = n
			} else {
				if highTail == nil {
					high = n
				} else {
					highTail.next = n
				}
				highTail = n
			}
			n = next
		}
		if lowTail != nil {
			lowTail.next = nil
		}
		if highTail != nil {
			highTail.next = nil
		}
		m.table[i] = low
		m.table[i+oldLen] = high
	}
}

// Insert is groupBy's exact getOrElseUpdate(key, newSpecificBuilder) followed
// by builder += member. The fresh Vector builder cannot reference this
// mutable map; a miss allocates it before a threshold-triggered table grow.
// put0 deliberately searches again, even if no growth happened.
func (m *receiverMutableGroups[M]) Insert(key st.Type, member M) {
	hash := receiverImproveHash(m.hash(key))
	idx := m.index(hash)
	if n := m.findNode(key, hash, idx); n != nil {
		n.group.members = append(n.group.members, member)
		return
	}
	group := &receiverMutableVector[M]{}
	if m.size+1 >= m.threshold {
		m.growDouble()
		idx = m.index(hash)
	}
	m.put0(key, group, hash, idx)
	group.members = append(group.members, member)
}

// Emit is the final mutable.HashMap iterator of Iterable.groupBy. The
// caller performs immutable.HashMap.updated(key, builder.result()) for every
// entry in this order; it must use that immutable map's actual hash/equality
// provider, rather than reusing an assumed original hash. Each group is
// emitted as an independent immutable Vector value represented by an owned
// slice. The receiver grouping operation makes no further Insert calls.
func (m *receiverMutableGroups[M]) Emit(put func(st.Type, []M)) {
	tableLen := len(m.table)
	for i := 0; i < tableLen; i++ {
		for n := m.table[i]; n != nil; {
			key := n.key
			group := n.group
			// Iterator.next advances before the groupBy result.updated call.
			n = n.next
			members := append([]M(nil), group.members...)
			put(key, members)
		}
	}
}
