// Package logic defines the sorts, terms and concrete values shared by the
// decision procedure and its callers, and replays a model against a query by
// evaluating every term from its definition.
package logic

import (
	"slices"
	"strconv"
)

// Kind classifies a sort. The zero value is invalid.
type Kind uint8

const (
	KindInvalid Kind = iota
	KindBool
	KindInt
	KindRat
	KindOpaque
	KindSeq
	KindSet
	KindBag
	KindOption
	KindArray
	KindDict
	KindData
)

// Sort is an immutable type of terms. Compare sorts with Equal, not ==.
type Sort struct {
	kind Kind
	a, b *Sort
	text string
	data *datatype // KindData
}

var (
	invalidSort = &Sort{text: "invalid"}
	boolSort    = &Sort{kind: KindBool, text: "Bool"}
	intSort     = &Sort{kind: KindInt, text: "Int"}
	ratSort     = &Sort{kind: KindRat, text: "Rat"}
)

// BoolSort is the sort of truth values.
func BoolSort() *Sort { return boolSort }

// IntSort is the sort of mathematical, unbounded integers.
func IntSort() *Sort { return intSort }

// RatSort is the sort of exact rationals, used for permission amounts.
func RatSort() *Sort { return ratSort }

// Opaque is an uninterpreted, non-empty sort with no bound on its size.
func Opaque(name string) *Sort {
	return &Sort{kind: KindOpaque, text: "Opaque(" + strconv.Quote(name) + ")"}
}

// SeqOf is the sort of finite sequences.
func SeqOf(elem *Sort) *Sort { return compose(KindSeq, "Seq", elem, nil) }

// SetOf is the sort of finite sets.
func SetOf(elem *Sort) *Sort { return compose(KindSet, "Set", elem, nil) }

// MultisetOf is the sort of finite multisets.
func MultisetOf(elem *Sort) *Sort { return compose(KindBag, "Multiset", elem, nil) }

// OptionOf is the sort of optional values.
func OptionOf(elem *Sort) *Sort { return compose(KindOption, "Option", elem, nil) }

// ArrayOf is the sort of total maps.
func ArrayOf(key, value *Sort) *Sort {
	if value == nil {
		return invalidSort
	}
	return compose(KindArray, "Array", key, value)
}

// DictOf is the sort of maps with a finite set of keys.
func DictOf(key, value *Sort) *Sort {
	if value == nil {
		return invalidSort
	}
	return compose(KindDict, "Dict", key, value)
}

func compose(k Kind, name string, a, b *Sort) *Sort {
	if a == nil || a.kind == KindInvalid || b != nil && b.kind == KindInvalid {
		return invalidSort
	}
	text := name + "(" + a.text
	if b != nil {
		text += "," + b.text
	}
	return &Sort{kind: k, a: a, b: b, text: text + ")"}
}

// Kind reports the outermost constructor.
func (s *Sort) Kind() Kind {
	if s == nil {
		return KindInvalid
	}
	return s.kind
}

// Elem is the element sort of a sequence, set, multiset or option, and the
// key sort of an array or dictionary. It is nil for other sorts.
func (s *Sort) Elem() *Sort { return s.a }

// Value is the value sort of an array or dictionary, and nil otherwise.
func (s *Sort) Value() *Sort { return s.b }

// Numeric reports whether the sort is Int or Rat.
func (s *Sort) Numeric() bool { return s.Kind() == KindInt || s.Kind() == KindRat }

func (s *Sort) String() string {
	if s == nil {
		return invalidSort.text
	}
	return s.text
}

// Equal reports whether two valid sorts are the same.
func (s *Sort) Equal(t *Sort) bool {
	return s.Kind() != KindInvalid && t.Kind() != KindInvalid && (s == t || s.text == t.text)
}

// finite reports whether the sort has finitely many values.
func (s *Sort) finite() bool { return s.finiteWithin(nil) }

func (s *Sort) finiteWithin(open []*datatype) bool {
	switch s.kind {
	case KindData:
		// A type that contains itself has values of every depth.
		if slices.Contains(open, s.data) {
			return false
		}
		open = append(slices.Clip(open), s.data)
		for _, c := range s.data.cons {
			for _, f := range c.Fields {
				if !f.Sort.finiteWithin(open) {
					return false
				}
			}
		}
		return true
	case KindBool:
		return true
	case KindSet, KindOption:
		return s.a.finiteWithin(open)
	case KindArray, KindDict:
		return s.a.finiteWithin(open) && s.b.finiteWithin(open)
	}
	return false
}
