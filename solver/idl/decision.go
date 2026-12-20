package idl

import (
	"context"
	"fmt"
	"math/big"
	"time"

	"github.com/darrenoakey/goproof/solver"
)

const (
	maxCheck       = 5 * time.Second
	maxRefinements = 256
	maxRelaxations = 1_000_000
)

type atomKey struct {
	x, y, decimal string
	boolean       bool
}

type problem struct {
	// v=0 is the zero symbol. Its graph potential is subtracted from
	// every potential after solving, since differences are translation invariant.
	vertices map[string]int
	atoms    []Literal
	ids      map[atomKey]solver.Literal
	cnf      solver.CNF
}

// Check decides the current quantifier-free difference-logic clauses. It uses
// a cooperative default budget of five seconds, or a shorter context; it
// returns Unknown on invalid or excessive inputs, resource limits, backend
// failure, cancellation, or a model that fails independent replay.
func (s *Session) Check(ctx context.Context) (Result, error) {
	ctx, cancel := context.WithTimeout(ctx, maxCheck)
	defer cancel()
	p, err := s.encode(ctx)
	if err != nil {
		return Result{}, err
	}
	remaining := maxRelaxations
	for i := 0; i <= maxRefinements; i++ {
		a, err := solver.Solve(ctx, p.cnf)
		if err != nil {
			return Result{}, err
		}
		switch a.Status {
		case solver.UNSAT:
			return Result{Status: solver.UNSAT}, nil
		case solver.SAT:
		default:
			return Result{}, fmt.Errorf("boolean backend provided no decision")
		}
		m, conflict, err := s.refine(ctx, p, a.Model, &remaining)
		if err != nil {
			return Result{}, err
		}
		if conflict == nil {
			if err := s.checkModel(ctx, m); err != nil {
				return Result{}, err
			}
			return Result{Status: solver.SAT, Model: m}, nil
		}
		// Every edge is active only under its selected atom polarity.
		// Their negative total weight makes them jointly impossible, so
		// exclude their conjunction, not every valuation of any one atom.
		p.cnf.Clauses = append(p.cnf.Clauses, conflict)
	}
	return Result{}, fmt.Errorf("IDL refinements: %w", solver.ErrLimit)
}

func (s *Session) encode(ctx context.Context) (*problem, error) {
	p := &problem{vertices: map[string]int{"": 0}, ids: make(map[atomKey]solver.Literal)}
	for _, d := range s.decls {
		if d.sort == integerSort {
			p.vertices[d.symbol] = len(p.vertices)
		}
	}
	for _, clause := range s.clauses {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		encoded := make([]solver.Literal, 0, len(clause))
		for _, item := range clause {
			a := item
			a.negated = false
			key := keyFor(a)
			id := p.ids[key]
			if id == 0 {
				if len(p.atoms) >= maxAtoms {
					return nil, solver.ErrLimit
				}
				p.atoms = append(p.atoms, a)
				id = solver.Literal(len(p.atoms))
				p.ids[key] = id
			}
			if item.negated {
				id = -id
			}
			encoded = append(encoded, id)
		}
		p.cnf.Clauses = append(p.cnf.Clauses, encoded)
	}
	p.cnf.Variables = len(p.atoms)
	return p, ctx.Err()
}

func keyFor(a Literal) atomKey {
	k := atomKey{x: a.x, y: a.y, boolean: a.boolean}
	if !a.boolean {
		k.decimal = a.k.String()
	}
	return k
}

func (s *Session) refine(ctx context.Context, p *problem, props solver.Model, remaining *int) (Model, []solver.Literal, error) {
	m := Model{ints: make(map[string]*big.Int), bools: make(map[string]bool)}
	for _, d := range s.decls {
		if d.sort == boolSort {
			m.bools[d.symbol] = false
		}
	}
	edges := make([]edge, 0, len(p.atoms))
	one := big.NewInt(1)
	for n, a := range p.atoms {
		id := solver.Literal(n + 1)
		active, ok := props.Value(id)
		if !ok {
			return Model{}, nil, fmt.Errorf("missing boolean backend valuation")
		}
		if a.boolean {
			m.bools[a.x] = active
			continue
		}
		x, y := p.vertices[a.x], p.vertices[a.y]
		if active {
			edges = append(edges, edge{from: y, to: x, weight: a.k, proof: id})
		} else {
			// not (x-y <= k) iff y-x <= -k-1 over integers.
			k := new(big.Int).Neg(a.k)
			edges = append(edges, edge{from: x, to: y, weight: k.Sub(k, one), proof: -id})
		}
	}
	potentials, conflict, err := graph(ctx, len(p.vertices), edges, remaining)
	if err != nil || conflict != nil {
		return Model{}, conflict, err
	}
	for name, v := range p.vertices {
		m.ints[name] = new(big.Int).Sub(&potentials[v], &potentials[0])
	}
	return m, nil, nil
}

func (s *Session) checkModel(ctx context.Context, m Model) error {
	var diff big.Int
	for _, clause := range s.clauses {
		if err := ctx.Err(); err != nil {
			return err
		}
		ok := false
		for _, a := range clause {
			var value bool
			if a.boolean {
				value = m.bools[a.x]
			} else {
				value = diff.Sub(m.ints[a.x], m.ints[a.y]).Cmp(a.k) <= 0
			}
			if value != a.negated {
				ok = true
				break
			}
		}
		if !ok {
			return fmt.Errorf("IDL model violates an asserted clause")
		}
	}
	delete(m.ints, "")
	return ctx.Err()
}
