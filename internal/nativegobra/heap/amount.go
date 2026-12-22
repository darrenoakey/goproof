package heap

import (
	"math/big"

	"github.com/darrenoakey/goproof/internal/guard"
)

// amount is a quantity of permission: an exact fraction, plus an unknown
// positive part when some is set. acc(x, _) demands {0, some}. The unknown
// part has no lower bound, so it can never satisfy an exact demand.
type amount struct {
	exact big.Rat
	some  bool
}

func exactly(n, d int64) amount { return amount{exact: *big.NewRat(n, d)} }

func (a amount) positive() bool { return guard.PermissionPositive(a.exact.Sign(), a.some) }

// covers reports whether a satisfies one demanded amount: a fraction or `_`.
func (a amount) covers(d amount) bool {
	return guard.PermissionCovers(a.exact.Cmp(&d.exact), a.positive(), d.some)
}

func (a amount) plus(b amount) amount {
	out := amount{some: a.some || b.some}
	out.exact.Add(&a.exact, &b.exact)
	return out
}

// minus gives away one covered demand. A wildcard takes an unknown part and
// always leaves something, but nothing of known size.
func (a amount) minus(d amount) amount {
	if d.some {
		return amount{some: true}
	}
	out := amount{some: a.some}
	out.exact.Sub(&a.exact, &d.exact)
	return out
}

// possible reports whether one location can have this much permission.
func (a amount) possible() bool {
	c := a.exact.Cmp(big.NewRat(1, 1))
	return c < 0 || c == 0 && !a.some
}
