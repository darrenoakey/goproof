package topk

import (
	"math/rand"
	"sort"
	"testing"
)

// The proof covers every input; this test only shows the API in use.
func TestRankMatchesSort(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	for n := 0; n < 40; n++ {
		s := make([]int, n)
		for i := range s {
			s[i] = rng.Intn(10) - 5
		}
		for k := 0; k <= n; k++ {
			order := Rank(s, k)
			want := append([]int(nil), s...)
			sort.Sort(sort.Reverse(sort.IntSlice(want)))
			for i := 0; i < k; i++ {
				if s[order[i]] != want[i] {
					t.Fatalf("n=%d k=%d: top-%d score %d, want %d", n, k, i, s[order[i]], want[i])
				}
			}
		}
	}
}
