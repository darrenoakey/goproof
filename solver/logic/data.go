package logic

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strconv"
)

// Constructor is one form of the values of a datatype.
type Constructor struct {
	Name   string
	Fields []Field
}

// Field is one part of a constructor. Its sort may be any datatype of the same
// builder, also one whose constructors are not declared yet.
type Field struct {
	Name string
	Sort *Sort
}

type datatype struct {
	name string
	cons []Constructor
}

// Datatype is the sort of finite trees made by constructors. A name has one
// sort in a builder; Constructors says what its values are.
func (b *Builder) Datatype(name string) *Sort {
	if s := b.datas[name]; s != nil {
		return s
	}
	s := &Sort{kind: KindData, text: "Data(" + strconv.Quote(name) + ")", data: &datatype{name: name}}
	b.datas[name] = s
	return s
}

// Constructors declares, once, the constructors of a datatype. Complete says
// whether all declarations together make sense.
func (b *Builder) Constructors(s *Sort, cons ...Constructor) {
	if s.Kind() != KindData || b.datas[s.data.name] != s {
		b.fail("%s is no datatype of this builder", s)
		return
	}
	if len(s.data.cons) != 0 || len(cons) == 0 {
		b.fail("%s needs its constructors exactly once", s)
		return
	}
	names := map[string]bool{}
	for _, c := range cons {
		if names[c.Name] {
			b.fail("%s has two constructors %q", s, c.Name)
		}
		names[c.Name] = true
		fields := map[string]bool{}
		for _, f := range c.Fields {
			if fields[f.Name] || f.Sort.Kind() == KindInvalid {
				b.fail("bad or repeated field %q of constructor %q", f.Name, c.Name)
			}
			fields[f.Name] = true
		}
		s.data.cons = append(s.data.cons, Constructor{c.Name, slices.Clone(c.Fields)})
	}
}

// Constructors lists the constructors of a datatype. They must not be modified.
func (s *Sort) Constructors() []Constructor {
	if s.Kind() != KindData {
		return nil
	}
	return s.data.cons
}

// Complete returns an error if a datatype has no constructors, or no value:
// one whose every constructor needs another value of it has none, and then
// anything would follow.
func (b *Builder) Complete() error {
	for _, s := range b.datas {
		if len(s.data.cons) == 0 {
			return fmt.Errorf("%s has no constructors", s)
		}
	}
	for _, s := range b.datas {
		if _, ok := grounded(s)[s.data]; !ok {
			return fmt.Errorf("%s has no finite value", s)
		}
	}
	return nil
}

// grounded gives each datatype that s needs a constructor whose fields have
// values already found, so that taking these constructors ends.
func grounded(s *Sort) map[*datatype]int {
	var all []*datatype
	var collect func(s *Sort)
	collect = func(s *Sort) {
		switch s.kind {
		case KindArray:
			collect(s.b) // the default array has a default value
		case KindData:
			if slices.Contains(all, s.data) {
				return
			}
			all = append(all, s.data)
			for _, c := range s.data.cons {
				for _, f := range c.Fields {
					collect(f.Sort)
				}
			}
		}
	}
	collect(s)
	found := map[*datatype]int{}
	var has func(s *Sort) bool
	has = func(s *Sort) bool {
		switch s.kind {
		case KindArray:
			return has(s.b)
		case KindData:
			_, ok := found[s.data]
			return ok
		}
		return true
	}
	for more := true; more; {
		more = false
		for _, d := range all {
			if _, ok := found[d]; ok {
				continue
			}
			i := slices.IndexFunc(d.cons, func(c Constructor) bool {
				return !slices.ContainsFunc(c.Fields, func(f Field) bool { return !has(f.Sort) })
			})
			if i >= 0 {
				found[d], more = i, true
			}
		}
	}
	return found
}

func defaultData(s *Sort) Value {
	i, ok := grounded(s)[s.data]
	if !ok {
		return Value{} // Complete reports it
	}
	c := s.data.cons[i]
	items := make([]Value, len(c.Fields))
	for k, f := range c.Fields {
		items[k] = Default(f.Sort)
	}
	return DataValue(s, c.Name, items)
}

// DataValue is the value of a constructor applied to parts of the right sorts.
func DataValue(s *Sort, con string, parts []Value) Value {
	return Value{sort: s, con: con, items: slices.Clone(parts), key: strconv.Quote(con) + "(" + ArgKey(parts...) + ")"}
}

// Data returns the constructor and the parts of a value of a datatype.
func (v Value) Data() (con string, parts []Value, ok bool) {
	return v.con, slices.Clone(v.items), v.sort.Kind() == KindData
}

// rank is the value of Rank. The model may choose it, as long as a function
// with the two properties of Rank still exists: each choice must be above the
// rank of every part, and a value without a choice gets the least that is.
func (e *evaluator) rank(t *Term, v Value) (*big.Int, error) {
	least := new(big.Int)
	for _, x := range v.items {
		if x.sort.kind != KindData {
			continue
		}
		if e.left--; e.left < 0 {
			return nil, fmt.Errorf("too many steps: %w", ErrUndecided)
		}
		r, err := e.rank(t, x)
		if err != nil {
			return nil, err
		}
		if r.Add(r, big.NewInt(1)); r.Cmp(least) > 0 {
			least = r
		}
	}
	chosen, ok := e.m.Partial[AccessKey(t, v)]
	if !ok {
		return least, nil
	}
	r, ok := chosen.Int()
	if !ok || r.Cmp(least) < 0 {
		return nil, fmt.Errorf("the model ranks %s below one of its parts", v)
	}
	return r, nil
}

func (b *Builder) constructor(s *Sort, name string) (Constructor, bool) {
	for _, c := range s.Constructors() {
		if c.Name == name {
			return c, true
		}
	}
	b.fail("%s has no constructor %q", s, name)
	return Constructor{}, false
}

// Construct applies a constructor to all of its fields.
func (b *Builder) Construct(s *Sort, con string, args ...*Term) *Term {
	c, ok := b.constructor(s, con)
	if !ok || !b.usable(args...) {
		return b.bad
	}
	if b.datas[s.data.name] != s || len(args) != len(c.Fields) {
		return b.fail("constructor %q of %s needs %d fields", con, s, len(c.Fields))
	}
	for i, a := range args {
		if !b.sorted(a, c.Fields[i].Sort) {
			return b.bad
		}
	}
	return b.mk(Term{op: OpData, sort: s, name: con, con: con, args: slices.Clone(args)})
}

// Is says that a value was made by that constructor.
func (b *Builder) Is(t *Term, con string) *Term {
	if !b.kinded(t, KindData) {
		return b.bad
	}
	if _, ok := b.constructor(t.sort, con); !ok {
		return b.bad
	}
	if t.op == OpData {
		return b.Bool(t.con == con)
	}
	return b.mk(Term{op: OpIs, sort: boolSort, name: con, con: con, args: []*Term{t}})
}

// Field is a part of a value, unspecified when another constructor made it.
func (b *Builder) Field(t *Term, con, field string) *Term {
	if !b.kinded(t, KindData) {
		return b.bad
	}
	c, ok := b.constructor(t.sort, con)
	if !ok {
		return b.bad
	}
	i := slices.IndexFunc(c.Fields, func(f Field) bool { return f.Name == field })
	if i < 0 {
		return b.fail("constructor %q has no field %q", con, field)
	}
	if t.op == OpData && t.con == con {
		return t.args[i]
	}
	return b.mk(Term{op: OpField, sort: c.Fields[i].Sort, name: fmt.Sprintf("%q.%q", con, field), con: con, part: i, args: []*Term{t}})
}

// Rank is an integer that is not negative and smaller for every part of a
// value that is of a datatype itself, as a termination measure needs. Proofs
// use no more than that.
func (b *Builder) Rank(t *Term) *Term {
	if !b.kinded(t, KindData) {
		return b.bad
	}
	return b.node(OpRank, intSort, t)
}

// Con is the constructor that an OpData, OpIs or OpField term names.
func (t *Term) Con() string { return t.con }

// Part is the position of the field that an OpField term names.
func (t *Term) Part() int { return t.part }

func (e *evaluator) data(t *Term, xs []Value) (Value, error) {
	switch t.op {
	case OpData:
		return DataValue(t.sort, t.con, xs), nil
	case OpIs:
		return BoolValue(xs[0].con == t.con), nil
	case OpField:
		if xs[0].con != t.con {
			return e.partial(t, xs)
		}
		if t.part >= len(xs[0].items) || !xs[0].items[t.part].sort.Equal(t.sort) {
			return Value{}, errors.New("a value of a datatype has the wrong parts")
		}
		return xs[0].items[t.part], nil
	}
	r, err := e.rank(t, xs[0])
	if err != nil {
		return Value{}, err
	}
	return intValue(r), nil
}
