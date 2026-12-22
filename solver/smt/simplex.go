package smt

import (
	"errors"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"github.com/darrenoakey/goproof/solver"
)

var (
	errPivots = errors.New("Pivots")
	errBits   = errors.New("Bits")
)

// amount is r + d*e for an arbitrarily small positive e, which represents
// strict bounds exactly.
type amount struct{ r, d *big.Rat }

func (x amount) cmp(y amount) int {
	if c := x.r.Cmp(y.r); c != 0 {
		return c
	}
	return x.d.Cmp(y.d)
}

func (x amount) plus(k *big.Rat, y amount) amount {
	return amount{
		new(big.Rat).Add(x.r, new(big.Rat).Mul(k, y.r)),
		new(big.Rat).Add(x.d, new(big.Rat).Mul(k, y.d)),
	}
}

// cause justifies a bound: a true literal, or, when lit is 0, the equality of
// the closure's nodes a and b.
type cause struct {
	lit  solver.Literal
	a, b int
}

type bound struct {
	at  amount
	why cause
}

// simplex decides conjunctions of rational bounds on linear forms. Forms and
// the basis survive from one candidate to the next; bounds do not.
type simplex struct {
	rows   []map[int]*big.Rat // of basic variables; nil for the others
	val    []amount
	lo, hi []*bound
	forms  map[string]int
	pivots int // remaining
	bits   int
	tick   func() error
}

func newSimplex(pivots, bits int, tick func() error) *simplex {
	return &simplex{forms: make(map[string]int), pivots: pivots, bits: bits, tick: tick}
}

func (s *simplex) variable() int {
	s.rows = append(s.rows, nil)
	s.val = append(s.val, amount{new(big.Rat), new(big.Rat)})
	s.lo, s.hi = append(s.lo, nil), append(s.hi, nil)
	return len(s.val) - 1
}

func (s *simplex) reset() {
	clear(s.lo)
	clear(s.hi)
}

// form returns a variable equal to the sum of coef[v]*v, and the factor by
// which that variable must be multiplied to give the sum. The sum is not empty.
func (s *simplex) form(coef map[int]*big.Rat) (int, *big.Rat) {
	vs := sortedKeys(coef)
	lead := coef[vs[0]]
	if len(vs) == 1 {
		return vs[0], lead
	}
	var key strings.Builder
	scaled := make([]*big.Rat, len(vs))
	for i, v := range vs {
		scaled[i] = new(big.Rat).Quo(coef[v], lead)
		key.WriteString(strconv.Itoa(v) + "*" + scaled[i].RatString() + "+")
	}
	if v, ok := s.forms[key.String()]; ok {
		return v, lead
	}
	row := make(map[int]*big.Rat)
	value := amount{new(big.Rat), new(big.Rat)}
	for i, v := range vs {
		value = value.plus(scaled[i], s.val[v])
		if s.rows[v] == nil {
			accumulate(row, v, scaled[i])
			continue
		}
		for w, k := range s.rows[v] {
			accumulate(row, w, new(big.Rat).Mul(scaled[i], k))
		}
	}
	n := s.variable()
	s.rows[n], s.val[n] = row, value
	s.forms[key.String()] = n
	return n, lead
}

func sortedKeys(m map[int]*big.Rat) []int {
	ks := make([]int, 0, len(m))
	for k := range m {
		ks = append(ks, k)
	}
	slices.Sort(ks)
	return ks
}

func accumulate(row map[int]*big.Rat, v int, k *big.Rat) {
	sum := new(big.Rat).Set(k)
	if old := row[v]; old != nil {
		sum.Add(sum, old)
	}
	if sum.Sign() == 0 {
		delete(row, v)
	} else {
		row[v] = sum
	}
}

// limit asserts v <= at (upper) or v >= at. It returns the reasons of a
// contradiction, or nil.
func (s *simplex) limit(v int, upper bool, at amount, why cause) []cause {
	n := &bound{at, why}
	if upper {
		if s.hi[v] == nil || at.cmp(s.hi[v].at) < 0 {
			s.hi[v] = n
		}
	} else if s.lo[v] == nil || at.cmp(s.lo[v].at) > 0 {
		s.lo[v] = n
	}
	if s.lo[v] != nil && s.hi[v] != nil && s.lo[v].at.cmp(s.hi[v].at) > 0 {
		return []cause{s.lo[v].why, s.hi[v].why}
	}
	return nil
}

func (s *simplex) below(v int) bool { return s.lo[v] != nil && s.val[v].cmp(s.lo[v].at) < 0 }
func (s *simplex) above(v int) bool { return s.hi[v] != nil && s.val[v].cmp(s.hi[v].at) > 0 }

// move shifts a non-basic variable and everything that depends on it.
func (s *simplex) move(v int, to amount) {
	step := to.plus(big.NewRat(-1, 1), s.val[v])
	s.val[v] = to
	for b, row := range s.rows {
		if k := row[v]; k != nil {
			s.val[b] = s.val[b].plus(k, step)
		}
	}
}

// check finds values within all bounds, or returns the reasons why there are
// none. Bland's rule makes it terminate.
func (s *simplex) check() ([]cause, error) {
	for v, row := range s.rows {
		if row != nil {
			continue
		}
		if s.below(v) {
			s.move(v, s.lo[v].at)
		} else if s.above(v) {
			s.move(v, s.hi[v].at)
		}
	}
	for {
		leave, low := -1, false
		for v, row := range s.rows {
			if row != nil && (s.below(v) || s.above(v)) {
				leave, low = v, s.below(v)
				break
			}
		}
		if leave < 0 {
			return nil, nil
		}
		if err := s.tick(); err != nil {
			return nil, err
		}
		if s.pivots--; s.pivots < 0 {
			return nil, errPivots
		}
		target := s.hi[leave]
		if low {
			target = s.lo[leave]
		}
		enter, reasons := -1, []cause{target.why}
		for _, v := range sortedKeys(s.rows[leave]) {
			// To raise leave, v must rise if its factor is positive.
			stop := s.lo[v]
			free := stop == nil || s.val[v].cmp(stop.at) > 0
			if (s.rows[leave][v].Sign() > 0) == low {
				stop = s.hi[v]
				free = stop == nil || s.val[v].cmp(stop.at) < 0
			}
			if free {
				enter = v
				break
			}
			reasons = append(reasons, stop.why)
		}
		if enter < 0 {
			return reasons, nil
		}
		k := s.rows[leave][enter]
		step := target.at.plus(big.NewRat(-1, 1), s.val[leave])
		s.move(enter, s.val[enter].plus(new(big.Rat).Inv(k), step))
		if err := s.pivot(leave, enter); err != nil {
			return nil, err
		}
	}
}

// pivot makes enter basic and leave non-basic, without changing any value.
func (s *simplex) pivot(leave, enter int) error {
	old := s.rows[leave]
	inv := new(big.Rat).Inv(old[enter])
	row := map[int]*big.Rat{leave: inv}
	for v, k := range old {
		if v != enter {
			row[v] = new(big.Rat).Neg(new(big.Rat).Mul(k, inv))
		}
	}
	s.rows[leave], s.rows[enter] = nil, row
	for b, other := range s.rows {
		k := other[enter]
		if b == enter || k == nil {
			continue
		}
		delete(other, enter)
		for v, f := range row {
			accumulate(other, v, new(big.Rat).Mul(k, f))
			if x := other[v]; x != nil && (x.Num().BitLen() > s.bits || x.Denom().BitLen() > s.bits) {
				return errBits
			}
		}
	}
	return nil
}

// values replaces the infinitesimal by a positive number small enough for
// every bound to hold.
func (s *simplex) values() []*big.Rat {
	e := big.NewRat(1, 1)
	fit := func(small, large amount) { // small <= large must stay true
		if small.d.Cmp(large.d) > 0 {
			gap := new(big.Rat).Sub(large.r, small.r)
			if gap.Quo(gap, new(big.Rat).Sub(small.d, large.d)); gap.Cmp(e) < 0 {
				e = gap
			}
		}
	}
	for v, x := range s.val {
		if s.lo[v] != nil {
			fit(s.lo[v].at, x)
		}
		if s.hi[v] != nil {
			fit(x, s.hi[v].at)
		}
	}
	out := make([]*big.Rat, len(s.val))
	for v, x := range s.val {
		out[v] = new(big.Rat).Add(x.r, new(big.Rat).Mul(e, x.d))
	}
	return out
}
