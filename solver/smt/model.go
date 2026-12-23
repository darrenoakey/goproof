package smt

import (
	"math/big"

	"github.com/darrenoakey/goproof/solver/logic"
)

// observes reports whether equal operands of the term must be seen to be
// equal before a model can be read off. The simplex and the lemmas for Ite do
// that for the operations excluded here.
func observes(t *logic.Term) bool {
	switch t.Op() {
	case logic.OpLin, logic.OpIte, logic.OpToRat, logic.OpMul:
		return false
	}
	return headOf(t) != ""
}

// value is the candidate's value for a term it knows. Terms of one class have
// one value, but two classes of a collection sort may share a value; agree
// then makes the search decide whether they are equal.
func (e *engine) value(t *logic.Term) (logic.Value, error) {
	s := t.Sort()
	switch s.Kind() {
	case logic.KindBool:
		return logic.BoolValue(e.truth(t)), nil
	case logic.KindInt, logic.KindRat:
		return logic.NumberValue(s, e.number(t))
	case logic.KindOpaque:
		return logic.OpaqueValue(s, e.class(t)), nil
	}
	c := e.class(t)
	if v, ok := e.memo[c]; ok {
		return v, nil
	}
	if e.building[c] { // ranks exclude it, except through a collection
		return logic.Value{}, &stop{CauseIncomplete, "a candidate in which a value contains itself through a collection"}
	}
	e.building[c] = true
	v, err := e.build(t)
	delete(e.building, c)
	if err == nil {
		e.memo[c] = v
	}
	return v, err
}

// build makes the value of a collection from what is known of its class.
func (e *engine) build(t *logic.Term) (logic.Value, error) {
	s := t.Sort()
	elem := s.Elem()
	switch s.Kind() {
	case logic.KindSeq:
		return e.buildSeq(t)
	case logic.KindData:
		return e.buildData(t)
	case logic.KindOption:
		for _, o := range e.members(t) {
			if o.Op() == logic.OpSome {
				v, err := e.value(o.Args()[0])
				return logic.OptionValue(elem, &v), err
			}
		}
		return logic.OptionValue(elem, nil), nil
	case logic.KindSet, logic.KindBag:
		present, _, err := e.present(t)
		if err != nil {
			return logic.Value{}, err
		}
		var items []logic.Value
		var counts []*big.Int
		for _, k := range sortedText(present) {
			v, err := e.value(present[k])
			if err != nil {
				return logic.Value{}, err
			}
			n := big.NewInt(1)
			if s.Kind() == logic.KindBag {
				n = e.countOf(t, k)
			}
			items, counts = append(items, v), append(counts, n)
		}
		if s.Kind() == logic.KindSet {
			return logic.SetValue(elem, items), nil
		}
		return logic.BagValue(elem, items, counts), nil
	}
	// Arrays and dictionaries.
	var keys, values []logic.Value
	for _, o := range e.members(t) {
		for _, n := range e.cc.reads[e.node[o]] {
			r := e.terms[n]
			if r.Op() != logic.OpSelect && r.Op() != logic.OpDictGet {
				continue
			}
			k, err := e.value(r.Args()[1])
			if err != nil {
				return logic.Value{}, err
			}
			if r.Op() == logic.OpDictGet {
				if known, err := e.holds(e.b.DictKeys(o), k.Key()); err != nil {
					return logic.Value{}, err
				} else if !known {
					continue
				}
			}
			v, err := e.value(r)
			if err != nil {
				return logic.Value{}, err
			}
			keys, values = append(keys, k), append(values, v)
		}
	}
	if s.Kind() == logic.KindDict {
		return logic.DictValue(elem, s.Value(), keys, values), nil
	}
	other, err := e.elsewhere(t)
	if err != nil {
		return logic.Value{}, err
	}
	v, err := logic.ArrayValue(elem, s.Value(), keys, values, other)
	if err != nil {
		return v, &stop{CauseUnsupported, "a model with an array indexed by " + elem.String()}
	}
	return v, nil
}

func (e *engine) buildSeq(t *logic.Term) (logic.Value, error) {
	elem := t.Sort().Elem()
	n := e.number(e.b.SeqLen(t))
	if n.Cmp(big.NewRat(int64(e.lim.Elements), 1)) > 0 {
		return logic.Value{}, overLimit("Elements")
	}
	items := make([]logic.Value, n.Num().Int64())
	for i := range items {
		items[i] = logic.Default(elem)
	}
	for _, o := range e.members(t) {
		for _, r := range e.cc.reads[e.node[o]] {
			at := e.terms[r]
			if at.Op() != logic.OpSeqAt || !e.inRange(o, at.Args()[1]) {
				continue
			}
			v, err := e.value(at)
			if err != nil {
				return logic.Value{}, err
			}
			items[e.number(at.Args()[1]).Num().Int64()] = v
		}
	}
	return logic.SeqValue(elem, items), nil
}

// countOf is the count in the class of m of the element whose value has key k.
func (e *engine) countOf(m *logic.Term, k string) *big.Int {
	for _, o := range e.members(m) {
		for _, n := range e.cc.reads[e.node[o]] {
			t := e.terms[n]
			if t.Op() != logic.OpBagCount {
				continue
			}
			if v, err := e.value(t.Args()[1]); err == nil && v.Key() == k && e.number(t).Sign() > 0 {
				return new(big.Int).Set(e.number(t).Num())
			}
		}
	}
	return new(big.Int)
}

// holds reports whether the set contains the element whose value has key k.
func (e *engine) holds(set *logic.Term, k string) (bool, error) {
	present, _, err := e.present(set)
	return present[k] != nil, err
}

// elsewhere is the value of an array at the keys that no term names. Arrays
// which are equal, or differ by a Store, share it.
func (e *engine) elsewhere(t *logic.Term) (logic.Value, error) {
	seen := map[int]bool{e.class(t): true}
	work := []int{e.class(t)}
	reach := func(x *logic.Term) {
		if c := e.class(x); !seen[c] {
			seen[c] = true
			work = append(work, c)
		}
	}
	for len(work) > 0 {
		c := work[len(work)-1]
		work = work[:len(work)-1]
		for _, n := range e.cc.members[c] {
			o := e.terms[n]
			switch o.Op() {
			case logic.OpArrayFill:
				return e.value(o.Args()[0])
			case logic.OpStore:
				reach(o.Args()[0])
			}
			for _, r := range e.cc.reads[n] {
				if e.terms[r].Op() == logic.OpStore {
					reach(e.terms[r])
				}
			}
		}
	}
	return logic.Default(t.Sort().Value()), nil
}

// model reads off an interpretation of every constant, function and
// unspecified access.
func (e *engine) model() (*logic.Model, error) {
	m := logic.NewModel()
	m.Elements = e.lim.Elements
	for _, t := range e.old() {
		op := t.Op()
		if names := e.refuters[t]; names != nil && !e.truth(t) {
			values := make([]logic.Value, len(names))
			for i, x := range names {
				v, err := e.value(x)
				if err != nil {
					return nil, err
				}
				values[i] = v
			}
			m.SetWitness(t, values)
		}
		switch op {
		case logic.OpConst, logic.OpApp, logic.OpSeqAt, logic.OpGet, logic.OpDictGet,
			logic.OpTruncDiv, logic.OpTruncMod, logic.OpRatDiv, logic.OpField, logic.OpRank:
		default:
			continue
		}
		v, err := e.value(t)
		if err != nil {
			return nil, err
		}
		if op == logic.OpConst {
			m.Consts[t.Name()] = v
			continue
		}
		args := make([]logic.Value, len(t.Args()))
		for i, a := range t.Args() {
			if args[i], err = e.value(a); err != nil {
				return nil, err
			}
		}
		if op != logic.OpApp {
			m.Partial[logic.AccessKey(t, args...)] = v
			continue
		}
		if m.Funcs[t.Name()] == nil {
			m.Funcs[t.Name()] = make(map[string]logic.Value)
		}
		m.Funcs[t.Name()][logic.ArgKey(args...)] = v
	}
	return m, nil
}
