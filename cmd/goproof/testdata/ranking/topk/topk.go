// Package topk ranks candidate scores. It is the GoProof ranking example: the
// contracts below are the locked specification (goproof.spec.json pins
// their hash), and Gobra proves the implementation against them.
package topk

// MaxLen is Go's own bound on len for 64-bit int (math.MaxInt64). Gobra's
// overflow mode models len as an unbounded integer, so contracts state this
// language guarantee explicitly; GoProof refuses 32-bit targets.
const MaxLen = 9223372036854775807

// Rank returns a permutation of the indices of s whose first k entries index
// the k highest scores in non-increasing order. order[:k] is the top-k result.
// Ties keep no particular order; every index appears exactly once.
//
// goproof:obligation TOPK-RANK
// @ requires 0 <= k && k <= len(s) && len(s) <= MaxLen
// @ preserves forall i int :: { &s[i] } 0 <= i && i < len(s) ==> acc(&s[i], 1/2)
// @ ensures len(order) == len(s)
// @ ensures forall t int :: { &order[t] } 0 <= t && t < len(order) ==> acc(&order[t])
// @ ensures forall t int :: { order[t] } 0 <= t && t < len(order) ==> 0 <= order[t] && order[t] < len(s)
// @ ensures forall a, b int :: { order[a], order[b] } 0 <= a && a < b && b < len(order) ==> order[a] != order[b]
// @ ensures forall a, b int :: { order[a], order[b] } 0 <= a && a < k && a < b && b < len(order) ==> s[order[b]] <= s[order[a]]
func Rank(s []int, k int) (order []int) {
	n := len(s)
	order = make([]int, n)

	// @ invariant 0 <= i && i <= n && n == len(s) && len(order) == n
	// @ invariant forall t int :: { &order[t] } 0 <= t && t < n ==> acc(&order[t])
	// @ invariant forall t int :: { order[t] } 0 <= t && t < i ==> order[t] == t
	// @ decreases n - i
	for i := 0; i < n; i++ {
		order[i] = i
	}

	// @ invariant 0 <= r && r <= k && k <= n && n == len(s) && len(order) == n
	// @ invariant forall i int :: { &s[i] } 0 <= i && i < n ==> acc(&s[i], 1/2)
	// @ invariant forall t int :: { &order[t] } 0 <= t && t < n ==> acc(&order[t])
	// @ invariant forall t int :: { order[t] } 0 <= t && t < n ==> 0 <= order[t] && order[t] < n
	// @ invariant forall a, b int :: { order[a], order[b] } 0 <= a && a < b && b < n ==> order[a] != order[b]
	// @ invariant forall a, b int :: { order[a], order[b] } 0 <= a && a < r && a < b && b < n ==> s[order[b]] <= s[order[a]]
	// @ decreases k - r
	for r := 0; r < k; r++ {
		best := argmax(s, order, r)
		order[r], order[best] = order[best], order[r]
	}
	return order
}

// argmax returns the position in order[r:] holding the highest score. It only
// reads s and order.
//
// goproof:obligation TOPK-ARGMAX
// @ requires 0 <= r && r < len(order) && len(order) <= MaxLen
// @ preserves forall i int :: { &s[i] } 0 <= i && i < len(s) ==> acc(&s[i], 1/4)
// @ preserves forall t int :: { &order[t] } 0 <= t && t < len(order) ==> acc(&order[t], 1/2)
// @ requires forall t int :: { order[t] } 0 <= t && t < len(order) ==> 0 <= order[t] && order[t] < len(s)
// @ ensures forall t int :: { order[t] } 0 <= t && t < len(order) ==> order[t] == old(order[t])
// @ ensures r <= best && best < len(order)
// @ ensures forall t int :: { order[t] } r <= t && t < len(order) ==> s[order[t]] <= s[order[best]]
func argmax(s []int, order []int, r int) (best int) {
	best = r
	// @ invariant r < q && q <= len(order) && r <= best && best < q
	// @ invariant forall i int :: { &s[i] } 0 <= i && i < len(s) ==> acc(&s[i], 1/4)
	// @ invariant forall t int :: { &order[t] } 0 <= t && t < len(order) ==> acc(&order[t], 1/2)
	// @ invariant forall t int :: { order[t] } 0 <= t && t < len(order) ==> 0 <= order[t] && order[t] < len(s) && order[t] == old(order[t])
	// @ invariant forall t int :: { order[t] } r <= t && t < q ==> s[order[t]] <= s[order[best]]
	// @ decreases len(order) - q
	for q := r + 1; q < len(order); q++ {
		if s[order[q]] > s[order[best]] {
			best = q
		}
	}
	return best
}
