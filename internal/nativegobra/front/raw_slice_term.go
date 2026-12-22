package front

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Terms of the slice lane. An integer is a linear form over named atoms. An
// atom is a variable or the value of one array version at one index.

type sliceInt struct {
	c *big.Int
	t map[string]*big.Int
}

func sliceNum(n int64) sliceInt { return sliceInt{c: big.NewInt(n)} }

func sliceAtom(name string) sliceInt {
	return sliceInt{c: new(big.Int), t: map[string]*big.Int{name: big.NewInt(1)}}
}

// plus is a + k*b.
func (a sliceInt) plus(b sliceInt, k int64) sliceInt {
	f := big.NewInt(k)
	out := sliceInt{c: new(big.Int).Add(a.c, new(big.Int).Mul(f, b.c)), t: map[string]*big.Int{}}
	for n, c := range a.t {
		out.t[n] = c
	}
	for n, c := range b.t {
		sum := new(big.Int).Mul(f, c)
		if had := out.t[n]; had != nil {
			sum.Add(sum, had)
		}
		if out.t[n] = sum; sum.Sign() == 0 {
			delete(out.t, n)
		}
	}
	return out
}

func (a sliceInt) minus(b sliceInt) sliceInt { return a.plus(b, -1) }
func (a sliceInt) add(n int64) sliceInt      { return a.plus(sliceNum(n), 1) }

func (a sliceInt) names() []string {
	out := make([]string, 0, len(a.t))
	for n := range a.t {
		out = append(out, n)
	}
	slices.Sort(out)
	return out
}

// known returns the value of a constant form.
func (a sliceInt) known() (int64, bool) { return a.c.Int64(), len(a.t) == 0 && a.c.IsInt64() }

func (a sliceInt) String() string {
	var b strings.Builder
	for _, n := range a.names() {
		switch c := a.t[n]; {
		case c.IsInt64() && c.Int64() == 1:
			b.WriteString("+" + n)
		case c.IsInt64() && c.Int64() == -1:
			b.WriteString("-" + n)
		default:
			fmt.Fprintf(&b, "%+d*%s", c, n)
		}
	}
	if a.c.Sign() != 0 || b.Len() == 0 {
		fmt.Fprintf(&b, "%+d", a.c)
	}
	return strings.TrimPrefix(b.String(), "+")
}

// sliceBool is a condition: a constant, a comparison of x with 0, or a
// combination. Constant comparisons are decided when they are built.
type sliceBool struct {
	op   string // true, false, eq, ne, le, and, or, term, not-term
	x    sliceInt
	args []sliceBool
	term *logic.Term // of term and not-term, which only the jump executor makes
}

var sliceTrue, sliceFalse = sliceBool{op: "true"}, sliceBool{op: "false"}

func sliceRel(op string, a, b sliceInt) sliceBool {
	d := a.minus(b)
	switch op {
	case "lt":
		op, d = "le", d.add(1)
	case "ge":
		op, d = "le", b.minus(a)
	case "gt":
		op, d = "le", b.minus(a).add(1)
	}
	if len(d.t) != 0 {
		return sliceBool{op: op, x: d}
	}
	s := d.c.Sign()
	if op == "eq" && s == 0 || op == "ne" && s != 0 || op == "le" && s <= 0 {
		return sliceTrue
	}
	return sliceFalse
}

func sliceAll(xs ...sliceBool) sliceBool { return sliceJoin("and", "true", "false", xs) }
func sliceAny(xs ...sliceBool) sliceBool { return sliceJoin("or", "false", "true", xs) }

func sliceJoin(op, unit, zero string, xs []sliceBool) sliceBool {
	var out []sliceBool
	for _, x := range xs {
		switch x.op {
		case zero:
			return x
		case unit:
		case op:
			out = append(out, x.args...)
		default:
			out = append(out, x)
		}
	}
	switch len(out) {
	case 0:
		return sliceBool{op: unit}
	case 1:
		return out[0]
	}
	return sliceBool{op: op, args: out}
}

func sliceNot(a sliceBool) sliceBool {
	switch a.op {
	case "true":
		return sliceFalse
	case "false":
		return sliceTrue
	case "eq":
		return sliceBool{op: "ne", x: a.x}
	case "ne":
		return sliceBool{op: "eq", x: a.x}
	case "le": // not x <= 0 is 1-x <= 0
		return sliceBool{op: "le", x: sliceNum(1).minus(a.x)}
	}
	switch a.op {
	case "term":
		return sliceBool{op: "not-term", term: a.term}
	case "not-term":
		return sliceBool{op: "term", term: a.term}
	}
	flipped := make([]sliceBool, len(a.args))
	for i, x := range a.args {
		flipped[i] = sliceNot(x)
	}
	if a.op == "and" {
		return sliceAny(flipped...)
	}
	return sliceAll(flipped...)
}

func sliceImplies(a, b sliceBool) sliceBool { return sliceAny(sliceNot(a), b) }

func (a sliceBool) atoms(visit func(string)) {
	for _, n := range a.x.names() {
		visit(n)
	}
	for _, x := range a.args {
		x.atoms(visit)
	}
	if a.term != nil {
		termConstants(a.term, visit)
	}
}

// sliceArray is one immutable version of an array's contents.
type sliceArray struct {
	id    string
	base  *sliceArray // set for a version made by one store
	at, v sliceInt
	cells []sliceInt // set for an array of known length
}

// sliceTerms names atoms and remembers which of them are array reads.
type sliceTerms struct {
	next  int
	reads map[string]sliceRead
}

type sliceRead struct {
	from *sliceArray
	at   sliceInt
}

func (s *sliceTerms) fresh(name string) sliceInt {
	s.next++
	return sliceAtom(fmt.Sprintf("%s#%d", name, s.next))
}

func (s *sliceTerms) array(name string) *sliceArray {
	s.next++
	return &sliceArray{id: fmt.Sprintf("%s#%d", name, s.next)}
}

func (s *sliceTerms) store(a *sliceArray, at, v sliceInt) *sliceArray {
	if n, ok := at.known(); ok && a.cells != nil {
		out := s.array("cells")
		out.cells = slices.Clone(a.cells)
		out.cells[n] = v // callers check the bounds
		return out
	}
	out := s.array("stored")
	out.base, out.at, out.v = a, at, v
	return out
}

func (s *sliceTerms) read(a *sliceArray, at sliceInt) sliceInt {
	if a.cells != nil {
		if n, ok := at.known(); ok && n >= 0 && n < int64(len(a.cells)) {
			return a.cells[n]
		}
	}
	if a.base != nil {
		d := at.minus(a.at)
		if n, ok := d.known(); ok && n == 0 {
			return a.v
		} else if ok {
			return s.read(a.base, at)
		}
	}
	name := a.id + "[" + at.String() + "]"
	s.reads[name] = sliceRead{a, at}
	return sliceAtom(name)
}

// sliceFact is assumed. A quantified fact holds at every integer index.
type sliceFact struct {
	plain sliceBool
	each  func(sliceInt) sliceBool
}

const (
	maxSliceIndices  = 24
	maxSliceFormulas = 600
)

// query states facts and not goal. With length nil a quantified fact is used
// only at the indices the query mentions, which weakens the assumptions: an
// unsatisfiable query is a proof. With a length, it is also used at every index
// of the slice, so nothing is lost and a satisfying state is a real one.
func (s *sliceTerms) query(facts []sliceFact, goal sliceBool, size sliceInt, length int64) (Query, error) {
	var formulas []sliceBool
	var indices []sliceInt
	names, seenIndex := map[string]bool{}, map[string]bool{}
	byBase := map[*sliceArray][]sliceInt{}
	var quantified []func(sliceInt) sliceBool
	var state func(sliceBool)
	var visit func(string)
	index := func(at sliceInt) {
		key := at.String()
		if seenIndex[key] || len(indices) > maxSliceIndices {
			return
		}
		seenIndex[key] = true
		indices = append(indices, at)
	}
	state = func(b sliceBool) {
		if b.op == "true" || len(formulas) > maxSliceFormulas {
			return
		}
		formulas = append(formulas, b)
		b.atoms(visit)
	}
	visit = func(name string) {
		if names[name] {
			return
		}
		names[name] = true
		r, ok := s.reads[name]
		if !ok {
			return
		}
		x := sliceAtom(name)
		index(r.at)
		for _, n := range r.at.names() {
			visit(n) // an index may itself depend on a value that was read
		}
		switch {
		case r.from.base != nil:
			same := sliceRel("eq", r.at, r.from.at)
			state(sliceImplies(same, sliceRel("eq", x, r.from.v)))
			state(sliceAny(same, sliceRel("eq", x, s.read(r.from.base, r.at))))
			index(r.from.at)
		case r.from.cells != nil:
			for i, c := range r.from.cells {
				state(sliceImplies(sliceRel("eq", r.at, sliceNum(int64(i))), sliceRel("eq", x, c)))
			}
		default:
			for _, other := range byBase[r.from] {
				state(sliceImplies(sliceRel("eq", r.at, other), sliceRel("eq", x, s.read(r.from, other))))
			}
			byBase[r.from] = append(byBase[r.from], r.at)
		}
	}
	for _, f := range facts {
		if f.each != nil {
			quantified = append(quantified, f.each)
		} else {
			state(f.plain)
		}
	}
	state(sliceNot(goal))
	if length >= 0 {
		state(sliceRel("eq", size, sliceNum(length)))
		for i := range length {
			index(sliceNum(i))
		}
	}
	for done := 0; done < len(indices); done++ {
		for _, each := range quantified {
			state(each(indices[done]))
		}
	}
	if len(indices) > maxSliceIndices || len(formulas) > maxSliceFormulas {
		return Query{}, fmt.Errorf("slice obligation is too large")
	}
	return sliceQuery(formulas)
}

// sliceQuery states all of formulas over one variable per atom.
func sliceQuery(formulas []sliceBool) (Query, error) {
	var q Query
	vars := map[string]*Expr{}
	ok := true
	var convert func(sliceBool) *Expr
	convert = func(b sliceBool) *Expr {
		switch b.op {
		case "true", "false":
			return truth(b.op == "true")
		case "and", "or":
			args := make([]*Expr, len(b.args))
			for i, a := range b.args {
				args[i] = convert(a)
			}
			return boolean(b.op, args...)
		case "term", "not-term": // not linear: nothing may be decided about it here
			ok = false
			return truth(false)
		}
		if !b.x.c.IsInt64() {
			ok = false
			return truth(false)
		}
		sum := initializerNumber(b.x.c.Int64())
		for _, n := range b.x.names() {
			c := b.x.t[n]
			if !c.IsInt64() {
				ok = false
				return truth(false)
			}
			if vars[n] == nil {
				vars[n] = initializerVariable(n)
				q.Inputs = append(q.Inputs, vars[n])
			}
			part := &Expr{Op: "mul", Width: 64, Signed: true, Exact: true, Args: []*Expr{initializerNumber(c.Int64()), vars[n]}}
			sum = &Expr{Op: "add", Width: 64, Signed: true, Exact: true, Args: []*Expr{sum, part}}
		}
		return boolean(b.op, sum, initializerNumber(0))
	}
	for _, b := range formulas {
		q.Assumptions = append(q.Assumptions, convert(b))
	}
	if !ok {
		return Query{}, fmt.Errorf("slice arithmetic exceeds the admitted size")
	}
	return q, nil
}
