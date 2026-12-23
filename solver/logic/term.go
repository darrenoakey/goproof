package logic

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"strings"
)

// Op is the outermost operation of a term.
type Op uint8

const (
	OpInvalid Op = iota
	OpTrue
	OpFalse
	OpConst  // free constant
	OpVar    // bound variable
	OpApp    // application of a declared function
	OpNot    //
	OpAnd    //
	OpOr     //
	OpForall // one argument, the body
	OpIte    // never of sort Bool
	OpEq     // never between Bools
	OpNum    // numeral
	OpLin    // Num + sum of Coef[i]*Args[i]
	OpToRat  // of a term which is neither OpNum nor OpLin
	OpLe     // Args[0] <= 0
	OpLt     // Args[0] < 0, only of sort Rat
	OpMul    // product of two or more factors, none of them a numeral
	OpTruncDiv
	OpTruncMod
	OpRatDiv
	OpSeqLit
	OpSeqRange
	OpSeqLen
	OpSeqAt
	OpSeqConcat
	OpSeqTake
	OpSeqDrop
	OpSeqUpdate
	OpSeqHas
	OpSetLit
	OpSetUnion
	OpSetInter
	OpSetMinus
	OpSetSubset
	OpSetHas
	OpSetCard
	OpSeqToSet
	OpBagToSet
	OpBagLit
	OpBagUnion
	OpBagInter
	OpBagMinus
	OpBagSubset
	OpBagCount
	OpBagCard
	OpSeqToBag
	OpSetToBag
	OpNone
	OpSome
	OpIsSome
	OpGet
	OpDictEmpty
	OpDictPut
	OpDictKeys
	OpDictGet
	OpArrayFill
	OpSelect
	OpStore
	OpData  // constructor application
	OpIs    // made by constructor Con
	OpField // field Part of constructor Con
	OpRank
)

// Func is a declared total function.
type Func struct {
	owner *Builder
	name  string
	in    []*Sort
	out   *Sort
}

// Term is an immutable expression. Within one builder, equal terms are the
// same pointer. Slices returned by its methods must not be modified.
type Term struct {
	owner    *Builder
	id       int
	op       Op
	sort     *Sort
	args     []*Term
	name     string
	fn       *Func
	con      string // OpData, OpIs, OpField
	part     int    // OpField
	num      *big.Rat
	coef     []*big.Rat
	vars     []*Term
	triggers [][]*Term
	free     []*Term // free bound variables, by key
	key      string
}

// Key identifies the term by its structure: equal keys mean the same term, in
// this builder, another builder or another run of the same version. It is the
// SHA-256 of the term's canonical form, in hexadecimal. The one exception to
// comparing across builders is a constant from Fresh, whose name depends on
// how many were made before it.
func (t *Term) Key() string { return t.key }

// ID is a number unique within the builder, increasing with creation.
func (t *Term) ID() int { return t.id }

// Op is the outermost operation.
func (t *Term) Op() Op { return t.op }

// Sort is the sort of the term.
func (t *Term) Sort() *Sort { return t.sort }

// Args are the operands.
func (t *Term) Args() []*Term { return t.args }

// Name is the name of a constant, variable or applied function.
func (t *Term) Name() string { return t.name }

// Number is a numeral's value, or the constant part of an OpLin term. The
// caller must not modify it.
func (t *Term) Number() *big.Rat { return t.num }

// Coefs are the factors of the operands of an OpLin term.
func (t *Term) Coefs() []*big.Rat { return t.coef }

// Bound are the variables of a quantifier, and Triggers its pattern groups.
func (t *Term) Bound() []*Term { return t.vars }

// Triggers are the alternative pattern groups of a quantifier.
func (t *Term) Triggers() [][]*Term { return t.triggers }

// Closed reports whether the term has no free bound variable.
func (t *Term) Closed() bool { return len(t.free) == 0 }

// Free lists the free bound variables, including those which occur only in a
// trigger.
func (t *Term) Free() []*Term { return t.free }

// String renders a term for diagnostics; it is not a stable format.
func (t *Term) String() string {
	switch t.op {
	case OpInvalid:
		return "<invalid>"
	case OpTrue:
		return "true"
	case OpFalse:
		return "false"
	case OpConst, OpVar:
		return t.name
	case OpNum:
		return t.num.RatString()
	}
	var parts []string
	for i, a := range t.args {
		s := a.String()
		if t.op == OpLin {
			s = t.coef[i].RatString() + "*" + s
		}
		parts = append(parts, s)
	}
	head := t.name
	if t.op == OpLin {
		head = "sum"
		parts = append(parts, t.num.RatString())
	} else if head == "" {
		head = "op" + strconv.Itoa(int(t.op))
	}
	return head + "(" + strings.Join(parts, ", ") + ")"
}

// Builder creates terms. It is not safe for concurrent use.
type Builder struct {
	err    error
	table  map[string]*Term
	consts map[string]*Term
	bound  map[string]*Term
	funcs  map[string]*Func
	datas  map[string]*Sort
	bad    *Term
	yes    *Term
	no     *Term
	fresh  int
}

// NewBuilder returns an empty builder.
func NewBuilder() *Builder {
	b := &Builder{
		table:  make(map[string]*Term),
		consts: make(map[string]*Term),
		bound:  make(map[string]*Term),
		funcs:  make(map[string]*Func),
		datas:  make(map[string]*Sort),
	}
	b.bad = &Term{owner: b, op: OpInvalid, sort: invalidSort}
	b.yes = b.mk(Term{op: OpTrue, sort: boolSort})
	b.no = b.mk(Term{op: OpFalse, sort: boolSort})
	return b
}

// Err returns the first construction error.
func (b *Builder) Err() error { return b.err }

// Size is the number of distinct terms created so far.
func (b *Builder) Size() int { return len(b.table) }

func (b *Builder) fail(format string, args ...any) *Term {
	if b.err == nil {
		b.err = fmt.Errorf(format, args...)
	}
	return b.bad
}

// usable reports whether all terms are valid and belong to this builder.
func (b *Builder) usable(ts ...*Term) bool {
	for _, t := range ts {
		if t == nil {
			b.fail("nil term")
			return false
		}
		if t.owner != b {
			b.fail("term %s belongs to another builder", t)
			return false
		}
		if t.op == OpInvalid {
			b.fail("invalid term")
			return false
		}
	}
	return true
}

func (b *Builder) mk(t Term) *Term {
	k := sha256.New()
	fmt.Fprintf(k, "%d|%s|%q", t.op, t.sort, t.name)
	for i, a := range t.args {
		fmt.Fprintf(k, "|a%s", a.key)
		if t.op == OpLin {
			fmt.Fprintf(k, "*%s", t.coef[i].RatString())
		}
	}
	if t.num != nil {
		fmt.Fprintf(k, "|n%s", t.num.RatString())
	}
	for _, v := range t.vars {
		fmt.Fprintf(k, "|v%s", v.key)
	}
	for _, g := range t.triggers {
		fmt.Fprint(k, "|g")
		for _, p := range g {
			fmt.Fprintf(k, ",%s", p.key)
		}
	}
	key := hex.EncodeToString(k.Sum(nil))
	if old, ok := b.table[key]; ok {
		return old
	}
	n := new(Term)
	*n = t
	n.owner, n.id, n.key = b, len(b.table)+1, key
	if t.op == OpVar {
		n.free = []*Term{n}
	} else {
		seen := make(map[*Term]bool)
		for _, a := range slices.Concat(append(slices.Clone(t.triggers), t.args)...) {
			for _, v := range a.free {
				if !seen[v] && !slices.Contains(t.vars, v) {
					seen[v] = true
					n.free = append(n.free, v)
				}
			}
		}
		slices.SortFunc(n.free, byKey)
	}
	b.table[key] = n
	return n
}

// byKey orders operands independently of when they were created.
func byKey(x, y *Term) int { return strings.Compare(x.key, y.key) }

// Const returns the free constant of that name. A name has one sort. Names
// beginning with "!" are reserved for Fresh.
func (b *Builder) Const(name string, s *Sort) *Term {
	if strings.HasPrefix(name, "!") {
		return b.fail("constant name %q is reserved", name)
	}
	return b.named(b.consts, OpConst, name, s)
}

// Fresh returns a constant whose name is used nowhere else. The counter comes
// first and ends at the colon, so no hint can complete another call's name.
func (b *Builder) Fresh(hint string, s *Sort) *Term {
	b.fresh++
	return b.named(b.consts, OpConst, "!"+strconv.Itoa(b.fresh)+":"+hint, s)
}

// Var returns the bound variable of that name. A name has one sort.
func (b *Builder) Var(name string, s *Sort) *Term { return b.named(b.bound, OpVar, name, s) }

func (b *Builder) named(m map[string]*Term, op Op, name string, s *Sort) *Term {
	if s.Kind() == KindInvalid {
		return b.fail("%q has an invalid sort", name)
	}
	if old, ok := m[name]; ok {
		if !old.sort.Equal(s) {
			return b.fail("%q used with sorts %s and %s", name, old.sort, s)
		}
		return old
	}
	m[name] = b.mk(Term{op: op, sort: s, name: name})
	return m[name]
}

// Func declares a total function. A name has one signature.
func (b *Builder) Func(name string, in []*Sort, out *Sort) *Func {
	f := &Func{owner: b, name: name, in: slices.Clone(in), out: out}
	if out.Kind() == KindInvalid || len(in) == 0 {
		b.fail("function %q needs at least one input and a valid output", name)
		f.out = invalidSort
	}
	for _, s := range in {
		if s.Kind() == KindInvalid {
			b.fail("function %q has an invalid input sort", name)
		}
	}
	if old, ok := b.funcs[name]; ok {
		if !old.out.Equal(out) || !slices.EqualFunc(old.in, in, (*Sort).Equal) {
			b.fail("function %q declared with two signatures", name)
			f.out = invalidSort // so that no term is built from it
			return f
		}
		return old
	}
	b.funcs[name] = f
	return f
}

// Apply applies a declared function.
func (b *Builder) Apply(f *Func, args ...*Term) *Term {
	if !b.usable(args...) {
		return b.bad
	}
	if f == nil || f.owner != b || len(args) != len(f.in) || f.out.Kind() == KindInvalid {
		return b.fail("bad function application")
	}
	for i, a := range args {
		if !a.sort.Equal(f.in[i]) {
			return b.fail("argument %d of %q has sort %s, not %s", i, f.name, a.sort, f.in[i])
		}
	}
	return b.mk(Term{op: OpApp, sort: f.out, name: f.name, fn: f, args: slices.Clone(args)})
}

// Owns reports whether the term is valid and was made by this builder.
func (b *Builder) Owns(t *Term) bool { return t != nil && t.owner == b && t.op != OpInvalid }
