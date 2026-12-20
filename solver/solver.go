package solver

import (
	"context"
	"errors"
	"fmt"
	"time"

	"github.com/go-air/gini"
	"github.com/go-air/gini/z"
)

// Literal is a nonzero signed, one-based variable number. Negative literals
// mean negation. A zero literal is invalid, not a clause delimiter.
type Literal int32

// Status is the decision result. The zero value is Unknown.
type Status string

const (
	Unknown Status = ""
	SAT     Status = "SAT"
	UNSAT   Status = "UNSAT"
)

func (s Status) String() string {
	if s == Unknown {
		return "UNKNOWN"
	}
	return string(s)
}

// Model is an assignment to all variables, including variables unused by CNF.
type Model struct{ values []bool }

// Value returns the truth of the literal and whether it is in the model.
func (m Model) Value(l Literal) (bool, bool) {
	v := variable(l)
	if v <= 0 || v >= int64(len(m.values)) {
		return false, false
	}
	return m.values[int(v)] != (l < 0), true
}

// Result carries a model only if Status is SAT. Unknown never implies UNSAT.
type Result struct {
	Status Status
	Model  Model
}

// CNF is a conjunction of clauses (each a disjunction of literals). Zero
// clauses are true; one empty clause makes the formula false. Input must not
// be changed concurrently with Solve.
type CNF struct {
	Variables int
	Clauses   [][]Literal
}

// ErrLimit means CNF exceeds this version's fixed input-size limits.
var ErrLimit = errors.New("solver input limit exceeded")

const (
	maxVariables = 100_000
	maxClauses   = 500_000
	maxLiterals  = 1_500_000
	maxTime      = 5 * time.Second
)

// Solve uses a fresh pure-Go SAT instance. Every error has status Unknown.
// The context can impose a stricter deadline than the package's default. The
// in-process deadline is cooperative, not an OS CPU or memory sandbox.
func Solve(ctx context.Context, f CNF) (Result, error) {
	ctx, cancel := context.WithTimeout(ctx, maxTime)
	defer cancel()
	if err := ctx.Err(); err != nil {
		return Result{}, err
	}
	if f.Variables < 0 {
		return Result{}, errors.New("negative variable count")
	}
	if f.Variables > maxVariables || len(f.Clauses) > maxClauses {
		return Result{}, ErrLimit
	}
	if err := validate(ctx, f); err != nil {
		return Result{}, err
	}
	g := gini.New()
	for _, clause := range f.Clauses {
		if err := ctx.Err(); err != nil {
			return Result{}, err
		}
		for i, l := range clause {
			if i%1024 == 0 {
				if err := ctx.Err(); err != nil {
					return Result{}, err
				}
			}
			g.Add(giniLiteral(l))
		}
		g.Add(0)
	}
	decision := run(ctx, g)
	if err := ctx.Err(); err != nil {
		return Result{}, err
	}
	switch decision {
	case -1:
		return Result{Status: UNSAT}, nil
	case 1:
		model := Model{values: make([]bool, f.Variables+1)}
		for v := 1; v <= int(g.MaxVar()); v++ {
			model.values[v] = g.Value(z.Var(v).Pos())
		}
		if err := checkModel(ctx, f, model); err != nil {
			return Result{}, err
		}
		return Result{Status: SAT, Model: model}, nil
	default:
		return Result{}, errors.New("SAT backend returned no decision")
	}
}

func variable(l Literal) int64 {
	if l < 0 {
		return -int64(l)
	}
	return int64(l)
}

func giniLiteral(l Literal) z.Lit {
	p := z.Var(variable(l)).Pos()
	if l < 0 {
		return p.Not()
	}
	return p
}

func validate(ctx context.Context, f CNF) error {
	n := 0
	for i, clause := range f.Clauses {
		if err := ctx.Err(); err != nil {
			return err
		}
		if len(clause) > maxLiterals-n {
			return ErrLimit
		}
		n += len(clause)
		for j, l := range clause {
			if j%1024 == 0 {
				if err := ctx.Err(); err != nil {
					return err
				}
			}
			if v := variable(l); v == 0 || v > int64(f.Variables) {
				return fmt.Errorf("clause %d: invalid literal %d for %d variables", i, l, f.Variables)
			}
		}
	}
	return nil
}

func checkModel(ctx context.Context, f CNF, m Model) error {
	for _, clause := range f.Clauses {
		satisfied := false
		for _, l := range clause {
			if value, _ := m.Value(l); value {
				satisfied = true
				break
			}
		}
		if !satisfied {
			return errors.New("SAT backend model does not satisfy the input")
		}
	}
	return ctx.Err()
}

func run(ctx context.Context, g *gini.Gini) int {
	job := g.GoSolve()
	// Gini exposes one serialized controller, not a result channel. Test
	// and Stop must not race another controller user; Stop joins the solve.
	tick := time.NewTicker(time.Millisecond)
	defer tick.Stop()
	for {
		if r, ready := job.Test(); ready {
			return r
		}
		select {
		case <-ctx.Done():
			return job.Stop()
		case <-tick.C:
		}
	}
}
