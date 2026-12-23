package front

import (
	"errors"
	"fmt"
	"go/ast"
	"math/big"
	"slices"
	"strings"
)

// Gobra's types and the relations between them, after Type.scala and the files
// of info/implementation/property in v26.09.

// feType is a type. Compare two with feSame, never with ==. The kinds are
//
//	bool string perm assertion nil type
//	int int8 int16 int32 int64 rune uint uint8 byte uint16 uint32 uint64 uintptr
//	untypedint             a constant without a type, len(s) of a mathematical
//	                       collection, and Gobra's integer: upstream has one type
//	float32 float64 untypedfloat
//	array (Len, Elem)  slice ghostslice variadic pointer gpointer chan (Elem)
//	seq set mset option (Elem)  dict gomap (Key, Elem)
//	struct (Fields, Ghost)  named (Decl)
//	func (Args, Elem: the result)  tuple (Args)  pred (Args)
//	interface (Itf)
//	single (Elem, Args)    one value, or the tuple Args where two are wanted
//
// Other lanes may add kinds. A relation that would have to know a kind it does
// not know refuses the file with feOutside.
type feType struct {
	Kind   string
	Elem   *feType
	Key    *feType
	Len    *big.Int
	Decl   *feDecl
	Args   []*feType
	Fields []feFieldType
	Ghost  bool
	Dir    ast.ChanDir
	Itf    feInterface // for the kind interface
}

// feInterface is an interface type as the lane that types interfaces keeps it.
type feInterface interface {
	same(other feInterface) bool
	implemented(t *feType) bool // also records that a proof is needed
}

type feFieldType struct {
	Name     string
	Type     *feType
	Ghost    bool
	Embedded bool
}

// feDecl is the declaration of a named type.
type feDecl struct {
	Name    *ast.Ident
	Under   *feType // the right side, which may be named itself
	Ghost   bool
	Methods map[string]*feEntity
}

// feInvalid is the type of what has a reported error, or depends on such a
// thing. feUnknown is the type of what no lane types. Both silence all that
// depends on them; with the second the file is refused in any case.
var (
	feInvalid = &feType{Kind: "invalid"}
	feUnknown = &feType{Kind: "unknown"}

	feBool     = &feType{Kind: "bool"}
	feString   = &feType{Kind: "string"}
	feInt      = &feType{Kind: "int"}
	feUntyped  = &feType{Kind: "untypedint"}
	feFloat    = &feType{Kind: "untypedfloat"}
	fePerm     = &feType{Kind: "perm"}
	feAssert   = &feType{Kind: "assertion"}
	feNil      = &feType{Kind: "nil"}
	feSort     = &feType{Kind: "type"}
	feNoResult = &feType{Kind: "tuple"}
)

// feIntBits is the width of each integer kind, negative if signed. int has 64
// bits, as without --int32.
var feIntBits = map[string]int{
	"int": -64, "int8": -8, "int16": -16, "int32": -32, "int64": -64, "rune": -32,
	"uint": 64, "uint8": 8, "byte": 8, "uint16": 16, "uint32": 32, "uint64": 64, "uintptr": 64,
}

// feBasic is a type with a predeclared name, or nil.
func feBasic(name string) *feType {
	switch name {
	case "bool":
		return feBool
	case "string":
		return feString
	case "perm":
		return fePerm
	case "integer":
		return feUntyped
	case "int":
		return feInt
	case "float32", "float64":
		return &feType{Kind: name}
	}
	if _, ok := feIntBits[name]; ok {
		return &feType{Kind: name}
	}
	return nil
}

// feOutside refuses the file from a place that has no position. The checker adds
// the position of the node at hand.
func feOutside(format string, a ...any) {
	panic(feStop{errors.New("native front: " + fmt.Sprintf(format, a...))})
}

func (t *feType) String() string {
	list := func(ts []*feType) string {
		var out []string
		for _, x := range ts {
			out = append(out, x.String())
		}
		return "(" + strings.Join(out, ", ") + ")"
	}
	switch t.Kind {
	case "untypedint":
		return "integer"
	case "untypedfloat":
		return "untyped float"
	case "named":
		return t.Decl.Name.Name
	case "array":
		return "[" + t.Len.String() + "]" + t.Elem.String()
	case "slice":
		return "[]" + t.Elem.String()
	case "ghostslice":
		return "ghost []" + t.Elem.String()
	case "variadic":
		return "..." + t.Elem.String()
	case "pointer":
		return "*" + t.Elem.String()
	case "chan":
		return "chan " + t.Elem.String()
	case "gpointer", "seq", "set", "mset", "option":
		return t.Kind + "[" + t.Elem.String() + "]"
	case "dict":
		return "dict[" + t.Key.String() + "]" + t.Elem.String()
	case "gomap":
		return "map[" + t.Key.String() + "]" + t.Elem.String()
	case "func":
		return "func" + list(t.Args) + " " + t.Elem.String()
	case "tuple":
		return list(t.Args)
	case "pred":
		return "pred" + list(t.Args)
	case "single":
		return t.Elem.String()
	case "struct":
		var out []string
		for _, f := range t.Fields {
			out = append(out, f.Name+" "+f.Type.String())
		}
		text := "struct{" + strings.Join(out, "; ") + "}"
		if t.Ghost {
			return "ghost " + text
		}
		return text
	}
	return t.Kind
}

// feSingle is the one value of t, or nil if t is no single value.
func feSingle(t *feType) *feType {
	switch {
	case t == nil || t == feInvalid || t == feUnknown || t.Kind == "tuple":
		return nil
	case t.Kind == "single":
		return t.Elem
	}
	return t
}

// feMulti is the tuple that t is where several values are wanted, or nil.
func feMulti(t *feType) []*feType {
	if t != nil && (t.Kind == "tuple" || t.Kind == "single") {
		return t.Args
	}
	return nil
}

// feUnder reduces a named type to what it stands for.
func feUnder(t *feType) *feType {
	for n := 0; ; n++ {
		x := t
		if x != nil && x.Kind == "single" {
			x = x.Elem
		}
		if x == nil || x.Kind != "named" {
			return t
		}
		if t = x.Decl.Under; t == nil || n > 100 {
			return feInvalid
		}
	}
}

func feIsInt(t *feType) bool {
	if t == nil {
		return false
	}
	_, ok := feIntBits[t.Kind]
	return ok || t.Kind == "untypedint"
}

func feIsFloat(t *feType) bool {
	return t != nil && (t.Kind == "float32" || t.Kind == "float64" || t.Kind == "untypedfloat")
}

func feIsPointer(t *feType) bool { return t.Kind == "pointer" || t.Kind == "gpointer" }

// feNilable is isPointerType: the types that nil belongs to.
func feNilable(t *feType) bool {
	switch feUnder(t).Kind {
	case "nil", "pointer", "gpointer", "slice", "ghostslice", "gomap", "chan", "func", "interface":
		return true
	}
	return false
}

// feCanonical joins the two names of one integer type.
func feCanonical(kind string) string {
	switch kind {
	case "rune":
		return "int32"
	case "byte":
		return "uint8"
	}
	return kind
}

func feSameAll(a, b []*feType) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !feSame(a[i], b[i]) {
			return false
		}
	}
	return true
}

// feSame is identicalTypes.
func feSame(a, b *feType) bool {
	if a == nil || b == nil || a == feInvalid || b == feInvalid || a == feUnknown || b == feUnknown {
		return false
	}
	if a.Kind == "tuple" || b.Kind == "tuple" {
		return a.Kind == b.Kind && feSameAll(a.Args, b.Args)
	}
	a, b = feSingle(a), feSingle(b)
	if feCanonical(a.Kind) != feCanonical(b.Kind) {
		return false
	}
	switch a.Kind {
	case "bool", "string", "perm", "assertion", "type", "untypedint", "float32", "float64":
		return true
	case "nil", "untypedfloat":
		return false // upstream's relation has no case for them
	case "named":
		return a.Decl == b.Decl
	case "array":
		return a.Len.Cmp(b.Len) == 0 && feSame(a.Elem, b.Elem)
	case "slice", "ghostslice", "variadic", "pointer", "gpointer", "seq", "set", "mset", "option":
		return feSame(a.Elem, b.Elem)
	case "chan":
		return a.Dir == b.Dir && feSame(a.Elem, b.Elem)
	case "dict", "gomap":
		return feSame(a.Key, b.Key) && feSame(a.Elem, b.Elem)
	case "interface":
		if a.Itf != nil && b.Itf != nil {
			return a.Itf.same(b.Itf)
		}
	case "func":
		return feSameAll(a.Args, b.Args) && feSame(a.Elem, b.Elem)
	case "pred":
		return feSameAll(a.Args, b.Args)
	case "struct":
		if a.Ghost != b.Ghost || len(a.Fields) != len(b.Fields) {
			return false
		}
		for i, f := range a.Fields {
			g := b.Fields[i]
			if f.Name != g.Name || f.Ghost != g.Ghost || f.Embedded != g.Embedded || !feSame(f.Type, g.Type) {
				return false
			}
		}
		return true
	}
	if feIsInt(a) {
		return true
	}
	feOutside("identity of %s types is not modelled", a.Kind)
	return false
}

// feMergeType is typeMerge: the one type that both can have, or nil.
func feMergeType(l, r *feType) *feType {
	if l != nil && r != nil && l.Kind == "tuple" && r.Kind == "tuple" {
		out := &feType{Kind: "tuple"}
		for i := range min(len(l.Args), len(r.Args)) {
			m := feMergeType(l.Args[i], r.Args[i])
			if m == nil {
				return nil
			}
			out.Args = append(out.Args, m)
		}
		return out
	}
	a, b := feSingle(l), feSingle(r)
	if a == nil || b == nil {
		return nil
	}
	ua, ub := feUnder(a), feUnder(b)
	inner := func(kind string) *feType {
		if m := feMergeType(a.Elem, b.Elem); m != nil {
			return &feType{Kind: kind, Elem: m, Len: a.Len, Dir: a.Dir}
		}
		return nil
	}
	switch {
	case feSame(a, b), feSame(ua, b):
		return a
	case feSame(a, ub):
		return b
	case b.Kind == "untypedint" && (feIsInt(ua) || feIsFloat(ua)), b.Kind == "untypedfloat" && feIsFloat(ua):
		return a
	case a.Kind == "untypedint" && (feIsInt(ub) || feIsFloat(ub)), a.Kind == "untypedfloat" && feIsFloat(ub):
		return b
	case a.Kind == "bool" && b.Kind == "assertion", a.Kind == "assertion" && b.Kind == "bool":
		return feAssert
	case feIsInt(a) && b.Kind == "perm", a.Kind == "perm" && feIsInt(b):
		return fePerm
	case a.Kind != b.Kind:
		return nil
	}
	switch a.Kind {
	case "seq", "set", "mset", "slice", "ghostslice", "pointer", "gpointer":
		return inner(a.Kind)
	case "array":
		if a.Len.Cmp(b.Len) == 0 {
			return inner(a.Kind)
		}
	case "chan":
		if a.Dir == b.Dir {
			return inner(a.Kind)
		}
	case "gomap":
		if k := feMergeType(a.Key, b.Key); k != nil {
			if m := inner(a.Kind); m != nil {
				m.Key = k
				return m
			}
		}
	}
	return nil
}

// feAssignable is assignableTo(source, target) outside initialization code.
func feAssignable(source, target *feType) bool {
	l, r := feSingle(source), feSingle(target)
	if l == nil || r == nil {
		return false
	}
	ul, ur := feUnder(l), feUnder(r)
	defined := func(t *feType) bool {
		return feIsInt(t) || t.Kind == "bool" || t.Kind == "string" || t.Kind == "named"
	}
	switch {
	case l.Kind == "untypedint" && (feIsInt(ur) || feIsFloat(ur)), feIsInt(ul) && r.Kind == "untypedint", l.Kind == "untypedfloat" && feIsFloat(ur):
		return true
	case feSame(l, r):
		return true
	case !(defined(l) && defined(r)) && feSame(ul, ur):
		return true
	case ur.Kind == "interface" && ur.Itf != nil:
		return ur.Itf.implemented(l)
	case ur.Kind == "interface":
		feOutside("whether a type implements an interface is not modelled")
	case l.Kind == "chan" && r.Kind == "chan" && l.Dir == ast.SEND|ast.RECV && feSame(l.Elem, r.Elem):
		return true
	case l.Kind == "nil" && feNilable(r):
		return true
	case l.Kind == "variadic" && r.Kind == "variadic":
		return feAssignable(l.Elem, r.Elem)
	case r.Kind == "variadic":
		return feAssignable(l, r.Elem)
	case l.Kind == "variadic" && r.Kind == "slice" && feSame(l.Elem, r.Elem):
		return true
	case l.Kind == "bool" && r.Kind == "assertion":
		return true
	case l.Kind == r.Kind && (l.Kind == "seq" || l.Kind == "set" || l.Kind == "mset" || l.Kind == "option"):
		return feAssignable(l.Elem, r.Elem)
	case feIsInt(l) && r.Kind == "perm":
		return true
	}
	return false
}

// feAssignableAll is multiAssignableTo: values to variables or parameters.
func feAssignableAll(right, left []*feType) bool {
	n := len(left)
	switch {
	case n > 0 && n == len(right):
		if n == 1 && left[0].Kind == "variadic" && right[0].Kind == "tuple" {
			return feAssignableAll(right[0].Args, left)
		}
		for i := range left {
			if !feAssignable(right[i], left[i]) {
				return false
			}
		}
		return true
	case n > len(right) && len(right) == 1:
		if ts := feMulti(right[0]); ts != nil {
			return feAssignableAll(ts, left)
		}
		return n == 2 && left[1].Kind == "variadic" && feAssignableAll(right, left[:1])
	case n > 0 && n-1 <= len(right) && left[n-1].Kind == "variadic":
		for i, r := range right {
			to := left[n-1].Elem
			if i < n-1 {
				to = left[i]
			}
			if !feAssignable(r, to) {
				return false
			}
		}
		return true
	}
	return false
}

// feComparableType is comparableType: whether == is defined on a type. For a struct,
// Gobra asks for every field that it has, also those from an embedded pointer, where Go
// is content with the pointer.
func feComparableType(t *feType) bool { return feComparableIn(t, map[*feDecl]bool{}) }

// feComparableIn is feComparableType without the named types in asked. Each is looked at
// once: one that is not comparable has ended the search already.
func feComparableIn(t *feType, asked map[*feDecl]bool) bool {
	if t = feSingle(t); t == nil {
		return false
	}
	if t.Kind == "named" {
		if asked[t.Decl] {
			return true
		}
		asked[t.Decl] = true
	}
	switch feUnder(t).Kind {
	case "struct":
		for _, member := range feStructMembers(t) {
			if !feComparableIn(member, asked) {
				return false
			}
		}
	case "slice", "ghostslice", "gomap", "func":
		return false
	}
	return true
}

// feStructMembers is structMemberSet: the types of the fields and embedded fields of a
// struct by name, with those that it has from embedded ones, also behind a pointer. The
// one that is least deep hides the others. Two at the same depth are an error of the
// declaration; upstream then goes on with the last, and so does this.
func feStructMembers(t *feType) map[string]*feType {
	out, seen := map[string]*feType{}, map[*feDecl]bool{}
	for level := []*feType{t}; len(level) != 0; {
		var next []*feType
		for _, s := range level { // the last one of each depth comes first
			if s = feSingle(s); s != nil && feIsPointer(feUnder(s)) {
				s = feSingle(feUnder(s).Elem) // one pointer, as upstream
			}
			if s == nil || s.Kind == "named" && seen[s.Decl] {
				continue
			}
			if s.Kind == "named" {
				seen[s.Decl] = true
			}
			u := feUnder(s)
			if u.Kind != "struct" {
				continue
			}
			for _, f := range slices.Backward(u.Fields) {
				name := f.Name
				if name == "_" { // upstream makes a name of its own for each
					name = fmt.Sprintf("_ %d", len(out))
				}
				if out[name] == nil {
					out[name] = f.Type
				}
				if f.Embedded {
					next = append(next, f.Type)
				}
			}
		}
		level = next
	}
	return out
}

// feGhostComparable is ghostComparableTypes, the rule of === and elem.
func feGhostComparable(l, r *feType) bool {
	l, r = feSingle(l), feSingle(r)
	return l != nil && r != nil && (feAssignable(l, r) || feAssignable(r, l))
}

// feComparable is comparableTypes, the rule of ==.
func feComparable(l, r *feType) bool {
	if !feGhostComparable(l, r) {
		return false
	}
	l, r = feSingle(l), feSingle(r)
	return feComparableType(l) && feComparableType(r) || l.Kind == "nil" && feNilable(r) || r.Kind == "nil" && feNilable(l)
}

// feConvertible is convertibleTo.
func feConvertible(from, to *feType) bool {
	l, r := feSingle(from), feSingle(to)
	if l == nil || r == nil {
		return false
	}
	bytes := func(t *feType) bool { return t.Kind == "slice" && feCanonical(t.Elem.Kind) == "uint8" }
	switch {
	case feAssignable(l, r):
		return true
	case feIsInt(l) && (r.Kind == "float32" || r.Kind == "float64"), feIsFloat(l) && feIsInt(r),
		bytes(l) && r.Kind == "string", l.Kind == "string" && bytes(r):
		return true
	}
	ul, ur := feUnder(l), feUnder(r)
	switch {
	case feSame(ul, ur), feIsInt(ul) && feIsInt(ur):
		return true
	case ul.Kind == ur.Kind && feIsPointer(ul):
		return feSame(feUnder(ul.Elem), feUnder(ur.Elem)) && !(l.Kind == "named" && r.Kind == "named")
	}
	return false
}
