package logic

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"strings"
)

// Value is an immutable concrete value. The zero value is invalid. Equal
// values of one sort have equal keys, and only they do.
type Value struct {
	sort    *Sort
	truth   bool
	num     *big.Rat
	index   int        // Opaque
	items   []Value    // Seq in order; Set, Bag, Array and Dict keys sorted; Option 0 or 1
	counts  []*big.Int // Bag
	entries []Value    // Array and Dict
	other   *Value     // Array: the value at every key not listed
	con     string     // Data; items are its parts
	key     string
}

// ErrUndecided means that replay cannot evaluate a term completely. It never
// means that a model is wrong.
var ErrUndecided = errors.New("replay cannot evaluate this term")

// Sort is the sort of the value.
func (v Value) Sort() *Sort { return v.sort }

// Key identifies the value within its sort.
func (v Value) Key() string { return v.key }

func (v Value) String() string {
	if v.sort == nil {
		return "<invalid>"
	}
	return v.key
}

// Bool returns a truth value.
func (v Value) Bool() (bool, bool) { return v.truth, v.sort.Kind() == KindBool }

// Int returns a copy of an integer.
func (v Value) Int() (*big.Int, bool) {
	if v.sort.Kind() != KindInt {
		return nil, false
	}
	return new(big.Int).Set(v.num.Num()), true
}

// Rat returns a copy of a rational.
func (v Value) Rat() (*big.Rat, bool) {
	if v.sort.Kind() != KindRat {
		return nil, false
	}
	return new(big.Rat).Set(v.num), true
}

// Items returns the elements of a sequence in order, or of a set by key.
func (v Value) Items() ([]Value, bool) {
	if k := v.sort.Kind(); k != KindSeq && k != KindSet {
		return nil, false
	}
	return slices.Clone(v.items), true
}

// BoolValue makes a truth value.
func BoolValue(t bool) Value {
	return Value{sort: boolSort, truth: t, key: strconv.FormatBool(t)}
}

// NumberValue makes an Int or Rat value; an Int must be integral.
func NumberValue(s *Sort, r *big.Rat) (Value, error) {
	if !s.Numeric() || r == nil || s.kind == KindInt && !r.IsInt() {
		return Value{}, fmt.Errorf("not a value of sort %s", s)
	}
	return Value{sort: s, num: new(big.Rat).Set(r), key: r.RatString()}, nil
}

func intValue(i *big.Int) Value {
	return Value{sort: intSort, num: new(big.Rat).SetInt(i), key: i.String()}
}

// OpaqueValue is element number i of an uninterpreted sort.
func OpaqueValue(s *Sort, i int) Value {
	return Value{sort: s, index: i, key: "#" + strconv.Itoa(i)}
}

func keysOf(vs []Value) []string {
	ks := make([]string, len(vs))
	for i, v := range vs {
		ks[i] = v.key
	}
	return ks
}

// SeqValue makes a sequence.
func SeqValue(elem *Sort, items []Value) Value {
	return Value{sort: SeqOf(elem), items: slices.Clone(items), key: "[" + strings.Join(keysOf(items), ",") + "]"}
}

func compareValues(x, y Value) int { return strings.Compare(x.key, y.key) }

// SetValue makes a set; repeated items count once.
func SetValue(elem *Sort, items []Value) Value {
	xs := slices.Clone(items)
	slices.SortFunc(xs, compareValues)
	xs = slices.CompactFunc(xs, func(x, y Value) bool { return x.key == y.key })
	return Value{sort: SetOf(elem), items: xs, key: "{" + strings.Join(keysOf(xs), ",") + "}"}
}

// BagValue makes a multiset. Counts of repeated items add up, and items whose
// count is not positive are absent.
func BagValue(elem *Sort, items []Value, counts []*big.Int) Value {
	total := make(map[string]*big.Int)
	first := make(map[string]Value)
	for i, x := range items {
		if total[x.key] == nil {
			total[x.key], first[x.key] = new(big.Int), x
		}
		total[x.key].Add(total[x.key], counts[i])
	}
	v := Value{sort: MultisetOf(elem)}
	for k, n := range total {
		if n.Sign() > 0 {
			v.items = append(v.items, first[k])
		}
	}
	slices.SortFunc(v.items, compareValues)
	parts := make([]string, len(v.items))
	for i, x := range v.items {
		v.counts = append(v.counts, total[x.key])
		parts[i] = x.key + "*" + total[x.key].String()
	}
	v.key = "{|" + strings.Join(parts, ",") + "|}"
	return v
}

func (v Value) count(x Value) *big.Int {
	if i, ok := slices.BinarySearchFunc(v.items, x, compareValues); ok {
		return v.counts[i]
	}
	return new(big.Int)
}

func (v Value) has(x Value) bool {
	if v.sort.kind == KindSeq {
		return slices.ContainsFunc(v.items, func(y Value) bool { return x.key == y.key })
	}
	_, ok := slices.BinarySearchFunc(v.items, x, compareValues)
	return ok
}

// OptionValue is none for a nil content.
func OptionValue(elem *Sort, content *Value) Value {
	if content == nil {
		return Value{sort: OptionOf(elem), key: "none"}
	}
	return Value{sort: OptionOf(elem), items: []Value{*content}, key: "some(" + content.key + ")"}
}

func sortEntries(keys, values []Value) ([]Value, []Value) {
	last := make(map[string]int, len(keys))
	for i, k := range keys {
		last[k.key] = i
	}
	ks := make([]Value, 0, len(last))
	for _, i := range last {
		ks = append(ks, keys[i])
	}
	slices.SortFunc(ks, compareValues)
	vs := make([]Value, len(ks))
	for i, k := range ks {
		vs[i] = values[last[k.key]]
	}
	return ks, vs
}

func entryText(keys, values []Value) string {
	parts := make([]string, len(keys))
	for i, k := range keys {
		parts[i] = k.key + ":" + values[i].key
	}
	return strings.Join(parts, ",")
}

// DictValue makes a dictionary; a later entry replaces an earlier one.
func DictValue(key, value *Sort, keys, values []Value) Value {
	ks, vs := sortEntries(keys, values)
	return Value{sort: DictOf(key, value), items: ks, entries: vs, key: "<" + entryText(ks, vs) + ">"}
}

// ArrayValue makes a total map; a later entry replaces an earlier one. Keys of
// a finite sort other than Bool are refused, because the canonical form needed
// to compare such arrays would list every key.
func ArrayValue(key, value *Sort, keys, values []Value, other Value) (Value, error) {
	if key.finite() {
		if key.kind != KindBool {
			return Value{}, fmt.Errorf("array indexed by %s: %w", key, ErrUndecided)
		}
		keys = append([]Value{BoolValue(false), BoolValue(true)}, keys...)
		values = append([]Value{other, other}, values...)
		other = Default(value)
	}
	ks, vs := sortEntries(keys, values)
	v := Value{sort: ArrayOf(key, value), other: &other}
	for i, k := range ks {
		if vs[i].key != other.key {
			v.items, v.entries = append(v.items, k), append(v.entries, vs[i])
		}
	}
	v.key = "(" + entryText(v.items, v.entries) + ";" + other.key + ")"
	return v, nil
}

func (v Value) entry(k Value) (Value, bool) {
	if i, ok := slices.BinarySearchFunc(v.items, k, compareValues); ok {
		return v.entries[i], true
	}
	return Value{}, false
}

// Default is a fixed value of the sort.
func Default(s *Sort) Value {
	switch s.kind {
	case KindBool:
		return BoolValue(false)
	case KindInt, KindRat:
		return Value{sort: s, num: new(big.Rat), key: "0"}
	case KindSeq:
		return SeqValue(s.a, nil)
	case KindSet:
		return SetValue(s.a, nil)
	case KindBag:
		return BagValue(s.a, nil, nil)
	case KindOption:
		return OptionValue(s.a, nil)
	case KindDict:
		return DictValue(s.a, s.b, nil, nil)
	case KindData:
		return defaultData(s)
	case KindArray:
		// The constant array over a default is canonical for every key sort.
		other := Default(s.b)
		return Value{sort: s, other: &other, key: "(;" + other.key + ")"}
	}
	return OpaqueValue(s, 0)
}
