package euf

import (
	"context"
	"fmt"
	"slices"

	"github.com/darrenoakey/goproof/solver"
)

type key struct {
	symbol int
	args   [maxArity]int
}

type classes struct {
	parent []int
	count  []int
}

func partition(size int) *classes {
	c := &classes{parent: make([]int, size), count: make([]int, size)}
	for i := range size {
		c.parent[i], c.count[i] = i, 1
	}
	return c
}

func (c *classes) root(a int) int {
	for c.parent[a] != a {
		c.parent[a] = c.parent[c.parent[a]]
		a = c.parent[a]
	}
	return a
}

func (c *classes) merge(a, b int) bool {
	x, y := c.root(a), c.root(b)
	if x == y {
		return false
	}
	if c.count[x] < c.count[y] {
		x, y = y, x
	}
	c.parent[y] = x
	c.count[x] += c.count[y]
	return true
}

func theory(ctx context.Context, f Formula, sorts []int, m solver.Model, steps *int) (Model, []solver.Literal, error) {
	p := partition(len(f.Terms))
	disequalities := make([]Atom, 0, len(f.Atoms))
	negative := make([]solver.Literal, 0, len(f.Atoms)+1)
	for _, a := range f.Atoms {
		v, ok := m.Value(a.Variable)
		if !ok {
			return Model{}, nil, fmt.Errorf("missing model valuation for equality")
		}
		if v {
			p.merge(int(a.Left), int(a.Right))
			negative = append(negative, -a.Variable)
		} else {
			disequalities = append(disequalities, a)
		}
	}
	for {
		if err := ctx.Err(); err != nil {
			return Model{}, nil, err
		}
		if *steps < len(f.Terms)+1 {
			return Model{}, nil, solver.ErrLimit
		}
		*steps -= len(f.Terms) + 1
		terms := make(map[key]int, len(f.Terms))
		changed := false
		for i, a := range f.Terms {
			k := key{symbol: a.Symbol}
			for j, arg := range a.Args {
				k.args[j] = p.root(int(arg))
			}
			if other, known := terms[k]; known {
				changed = p.merge(i, other) || changed
			} else {
				terms[k] = i
			}
		}
		if !changed {
			break
		}
	}
	for _, a := range disequalities {
		if p.root(int(a.Left)) == p.root(int(a.Right)) {
			// Congruence used only the positive equalities, same-function
			// applications, and this one conflicting disequality. The
			// negated conjunction is a valid theory lemma.
			return Model{}, append(negative, a.Variable), nil
		}
	}
	return interpretation(f, sorts, p), nil, nil
}

func interpretation(f Formula, sorts []int, p *classes) Model {
	m := Model{ground: make([]Element, len(f.Terms)), tables: make(map[key]Element), symbols: make([]Signature, len(f.Symbols)), domain: make([]int, f.Sorts)}
	for i, s := range f.Symbols {
		m.symbols[i] = Signature{Inputs: slices.Clone(s.Inputs), Output: s.Output}
	}
	for s := range m.domain {
		m.domain[s] = 1
	}
	ids := make(map[int]Element, len(f.Terms))
	for i, sort := range sorts {
		r := p.root(i)
		v, known := ids[r]
		if !known {
			v = Element{Sort: sort, Index: m.domain[sort]}
			m.domain[sort]++
			ids[r] = v
		}
		m.ground[i] = v
	}
	for i, a := range f.Terms {
		k := key{symbol: a.Symbol}
		for j, t := range a.Args {
			k.args[j] = m.ground[t].Index
		}
		m.tables[k] = m.ground[i]
	}
	return m
}

func check(ctx context.Context, f Formula, b solver.Model, m Model) error {
	for i, a := range f.Terms {
		if err := ctx.Err(); err != nil {
			return err
		}
		args := make([]Element, len(a.Args))
		for j, t := range a.Args {
			args[j] = m.ground[t]
		}
		v, ok := m.Apply(a.Symbol, args...)
		if !ok || v != m.ground[i] {
			return fmt.Errorf("ground model violates application %d", i)
		}
	}
	for _, a := range f.Atoms {
		v, ok := b.Value(a.Variable)
		if !ok || v != (m.ground[a.Left] == m.ground[a.Right]) {
			return fmt.Errorf("ground model violates equality %d", a.Variable)
		}
	}
	return ctx.Err()
}
