package idl

import (
	"context"
	"fmt"
	"math/big"

	"github.com/darrenoakey/goproof/solver"
)

type edge struct {
	from, to int
	weight   *big.Int
	proof    solver.Literal
}

// graph finds feasible integer potentials by Bellman-Ford, starting at zero
// for every vertex (equivalent to a zero edge from a virtual source). An
// update in round n witnesses a negative cycle. Independently validate the
// cycle and its exact weight before learning a clause.
func graph(ctx context.Context, n int, edges []edge, remaining *int) ([]big.Int, []solver.Literal, error) {
	potential := make([]big.Int, n)
	prev := make([]int, n)
	var via big.Int
	updated := -1
	for i := 0; i < n; i++ {
		updated = -1
		if *remaining < len(edges) {
			return nil, nil, fmt.Errorf("IDL relaxations: %w", solver.ErrLimit)
		}
		*remaining -= len(edges)
		if err := ctx.Err(); err != nil {
			return nil, nil, err
		}
		for j, e := range edges {
			via.Add(&potential[e.from], e.weight)
			if via.Cmp(&potential[e.to]) < 0 {
				potential[e.to].Set(&via)
				prev[e.to] = j + 1
				updated = e.to
			}
		}
		if updated < 0 {
			return potential, nil, nil
		}
	}
	conflict, err := cycle(updated, prev, edges)
	return nil, conflict, err
}

func cycle(v int, prev []int, edges []edge) ([]solver.Literal, error) {
	bad := fmt.Errorf("failed to recover negative IDL cycle")
	for i := 0; i < len(prev); i++ {
		idx := prev[v] - 1
		if idx < 0 || edges[idx].to != v {
			return nil, bad
		}
		v = edges[idx].from
	}
	start := v
	var weight big.Int
	var conflict []solver.Literal
	for len(conflict) < len(prev) {
		idx := prev[v] - 1
		if idx < 0 || edges[idx].to != v {
			return nil, bad
		}
		e := edges[idx]
		weight.Add(&weight, e.weight)
		conflict = append(conflict, -e.proof)
		v = e.from
		if v == start {
			if weight.Sign() < 0 {
				return conflict, nil
			}
			break
		}
	}
	return nil, bad
}
