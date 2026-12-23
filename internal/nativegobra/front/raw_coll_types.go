package front

// The collection type algebra of lane collections, over the feType of
// raw_fe_types.go. Written against docs/parity-lanes/collections/OPERATIONS.md
// and not compiled.
//
// Gobra v26.09 reduces a named type before it relates two collection types
// (TypeMerging.scala:17-58, Assignability.scala:130-133). feUnder does that.

const (
	collSeq    = "seq"
	collSet    = "set"
	collMset   = "mset"
	collDict   = "dict"
	collOption = "option"
)

// collOf returns the collection type of t after reducing named types, or nil
// when t is not one of the five. The returned type is the reduced one: what
// the rules relate, not what the source wrote.
func collOf(t *feType) *feType {
	u := feUnder(t)
	if u == nil {
		return nil
	}
	switch u.Kind {
	case collSeq, collSet, collMset, collOption:
		if u.Elem == nil {
			return nil
		}
		return u
	case collDict:
		if u.Key == nil || u.Elem == nil {
			return nil
		}
		return u
	}
	return nil
}

func collIs(t *feType, kind string) bool {
	c := collOf(t)
	return c != nil && c.Kind == kind
}

// collIsUnordered is Gobra's GhostUnorderedCollectionType: set, mset and
// dict. (The typing handler for the four operators is collUnordered.)
func collIsUnordered(t *feType) bool {
	c := collOf(t)
	return c != nil && (c.Kind == collSet || c.Kind == collMset || c.Kind == collDict)
}

// collMerge is typeMerge of two collection types: feMergeType, which reduces
// named types and merges the elements, or nil.
func collMerge(l, r *feType) *feType { return feMergeType(l, r) }

// collInt is Gobra's IntT(_): Go's integer types and the mathematical
// integer, which raw_fe_types.go types as untypedint.
func collInt(t *feType) bool { return feIsInt(t) }

// collUntypedInt is IntT(UntypedConst), the type of len(c), of a range's
// elements and of x # m. One value: a type is compared with feSame, never
// with ==, and this one is handed around a lot.
var collUntypedInt = &feType{Kind: "untypedint"}

// collDictIndexType is the type of d[k] for a dict: Gobra gives
// InternalSingleMulti(elem, (elem, bool)), the single value or the comma-ok
// pair (ExprTyping.scala, PIndexedExp).
func collDictIndexType(d *feType) *feType {
	c := collOf(d)
	if c == nil || c.Kind != collDict {
		return nil
	}
	return &feType{Kind: "single", Elem: c.Elem, Args: []*feType{c.Elem, {Kind: "bool"}}}
}
