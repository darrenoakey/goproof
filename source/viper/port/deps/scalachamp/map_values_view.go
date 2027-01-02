// Source: Scala 2.13.18 MapView.scala:106-111,
// IterableOnce.scala:1484-1485, immutable Map.scala:210-236,664-711.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
// Dormant MapView.mapValues(...).toMap source operation, not Map.transform.
package scalachamp

// SmallMapEmptyWithSameOps is the source generic Map.empty with the same
// admitted key and value reference laws as this typed source map. The source
// factory is always compact Map0, even for an empty HashMap input.
func SmallMapEmptyWithSameOps[K, V any](src Map[K, V]) (Map[K, V], bool) {
	if !src.Valid() {
		return Map[K, V]{}, false
	}
	return EmptyMap(src.ops, SmallMapFactory)
}

// MapValuesViewToMap implements precisely the same-value-type use of source
// immutable Map.from(MapView.MapValues(...)). View.isEmpty delegates to its
// underlying map without calling f. Otherwise the source iterator calls
// f(value) before the generic Map builder adds the entry, in actual iterator
// order. The view is not a known immutable map, so it cannot preserve the
// old factory/shape or reuse the original hash payloads. Map0-4 and promotion
// follow the existing MapBuilderImpl law. Failure publishes no map.
func MapValuesViewToMap[K, V any](src Map[K, V], f func(V) (V, bool)) (Map[K, V], bool) {
	var zero Map[K, V]
	if !src.Valid() || f == nil {
		return zero, false
	}
	if src.Len() == 0 {
		return SmallMapEmptyWithSameOps(src)
	}
	builder, known := NewMapBuilder(src.ops, SmallMapFactory)
	if !known {
		return zero, false
	}
	if !src.Each(func(entry MapEntry[K, V]) bool {
		value, known := f(entry.Value)
		if !known {
			return false
		}
		return builder.Add(entry.Key, value)
	}) {
		return zero, false
	}
	return builder.Result(), true
}
