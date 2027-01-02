// Package resolution. Source-only exact traversal metadata for members of
// Scala 2.13.18 Map1..Map4 / Set1..Set4 size. None means the source order
// has not yet been reconstructed; it is never replaced by sorted Go keys.
package resolution

import (
	"sort"
	"unicode/utf16"
)

type scalaSmallMemberOrder struct {
	keys, duplicates []string
	keysKnown, duplicatesKnown bool
}

func scalaMemberStringHash(s string) uint32 {
	var out uint32
	for _,u:=range utf16.Encode([]rune(s)) { out=31*out+uint32(u) }
	return out
}
func scalaMemberChampSignal(h uint32) uint32 {
	h+=^(h<<9)
	h^=h>>14
	h+=h<<4
	return h^(h>>10)
}
func scalaMemberChampOrder(keys []string,shift uint,out *[]string) {
	if shift>=32 { *out=append(*out,keys...); return }
	var buckets [32][]string
	for _,key:=range keys {
		p:=(scalaMemberChampSignal(scalaMemberStringHash(key))>>shift)&31
		buckets[p]=append(buckets[p],key)
	}
	for _,b:=range buckets { if len(b)==1 { *out=append(*out,b[0]) } }
	for _,b:=range buckets { if len(b)>1 { scalaMemberChampOrder(b,shift+5,out) } }
}

func scalaMemberDistinct(left,right []string) []string {
	out:=make([]string,0,len(left)+len(right))
	seen:=map[string]bool{}
	add:=func(xs []string) {
		for _,x:=range xs { if !seen[x] { seen[x]=true; out=append(out,x) } }
	}
	add(left)
	add(right)
	return out
}

func scalaSmallMemberInit(names []string) scalaSmallMemberOrder {
	keys:=scalaMemberDistinct(names,nil)
	if len(keys)>4 {
		// groupBy's immutable string map is different from init's final
		// record map. Its full-hash collision order still follows first
		// source occurrence: mutable insertion and growth are stable for
		// equal hashes, then immutable insertion appends collisions.
		counts:=map[string]int{}
		duplicateCount:=0
		for _,name:=range names {
			counts[name]++
			if counts[name]==2 { duplicateCount++ }
		}
		if duplicateCount>4 { return scalaSmallMemberOrder{} }
		var groupKeys, duplicates []string
		if duplicateCount!=0 {
			scalaMemberChampOrder(keys,0,&groupKeys)
			for _,name:=range groupKeys {
				if counts[name]>1 { duplicates=append(duplicates,name) }
			}
		}
		// collect(...).toSet and flatMap(message).toVector remain
		// compact at this size; the final record Map is still unknown.
		return scalaSmallMemberOrder{duplicates:duplicates,duplicatesKnown:true}
	}
	// Vector.groupBy first uses the default mutable HashMap (16 buckets; no
	// resize for <=4 distinct keys, even when input names repeat). Buckets
	// are visited in ascending order, entries sorted by signed improved hash;
	// exact collisions retain first-insertion order.
	mutableHash:=func(k string) uint32 { h:=scalaMemberStringHash(k); return h^(h>>16) }
	sort.SliceStable(keys,func(i,j int) bool {
		l,r:=mutableHash(keys[i]),mutableHash(keys[j])
		if l&15!=r&15 { return l&15<r&15 }
		return int32(l)<int32(r)
	})
	// groupBy then inserts into immutable.HashMap even for 1..4 groups.
	// HashKeySet.iterator supplies this order to Set.map and Map.toMap.
	var order []string
	scalaMemberChampOrder(keys,0,&order)
	counts:=map[string]int{}
	for _,n:=range names { counts[n]++ }
	var duplicates []string
	for _,k:=range order { if counts[k]>1 { duplicates=append(duplicates,k) } }
	return scalaSmallMemberOrder{keys:order,duplicates:duplicates,keysKnown:true,duplicatesKnown:true}
}

func scalaSmallMemberUnion(left,right scalaSmallMemberOrder,size,dupSize int,equalRank map[string]bool) scalaSmallMemberOrder {
	var out scalaSmallMemberOrder
	if left.keysKnown && right.keysKnown && size<=4 {
		out.keys=scalaMemberDistinct(left.keys,right.keys)
		out.keysKnown=true
	}
	if left.duplicatesKnown && right.duplicatesKnown && dupSize<=4 {
		var newDups []string
		if len(equalRank)<=1 {
			// Unknown member order cannot reorder an empty/singleton
			// new duplicate set. The two operands are proven compact.
			for k:=range equalRank { newDups=append(newDups,k) }
		} else if out.keysKnown {
			for _,k:=range out.keys { if equalRank[k] { newDups=append(newDups,k) } }
		} else {
			return out
		}
		out.duplicates=scalaMemberDistinct(scalaMemberDistinct(left.duplicates,right.duplicates),newDups)
		out.duplicatesKnown=true
	}
	return out
}
