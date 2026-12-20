// Package idl decides quantifier-free integer difference logic in CNF with
// Boolean atoms and incremental scopes. It uses mathematical integers with no
// finite cutoff. This is only QF_IDL, not a general SMT or Z3 replacement.
package idl

import (
	"fmt"
	"math/big"
	"strings"

	"github.com/darrenoakey/goproof/solver"
)

const (
	maxNames   = 512
	maxClauses = 4_096
	maxAtoms   = 8_192
	maxTerms   = 32_768
	maxBits    = 4_096
	maxScopes  = 128
)

// Literal is a Boolean atom or a constraint of the form x-y <= k, optionally
// negated. The zero value is invalid. Construct it using Bool or Le.
// A mathematical bound with more than 4096 significant bits is refused at
// Assert, not truncated and not considered unsatisfiable.
type Literal struct {
	x, y     string
	k        *big.Int
	boolean  bool
	negated  bool
	oversize bool
}

// Bool constructs a literal for a Boolean symbol declared by DeclareBool.
func Bool(name string) Literal { return Literal{x: name, boolean: true} }

// Le constructs the constraint x-y <= bound. Empty x or y denotes the
// integer zero; other names must already be declared at Assert. A nil
// bound yields an invalid literal. The supplied integer is copied.
func Le(x, y string, bound *big.Int) Literal {
	if bound == nil {
		return Literal{}
	}
	if bound.BitLen() > maxBits {
		return Literal{oversize: true}
	}
	return Literal{x: x, y: y, k: new(big.Int).Set(bound)}
}

// Not complements a literal without converting a strict integer comparison
// to a fixed-width arithmetic operation.
func (l Literal) Not() Literal {
	l.negated = !l.negated
	return l
}

type sort uint8

const (
	integerSort sort = iota + 1
	boolSort
)

type declaration struct {
	symbol string
	sort   sort
	global bool
}

type scope struct{ decls, clauses, terms int }

// Session accumulates declarations and asserted CNF clauses. Its zero value
// is ready to use. Push and Pop scope assertions and nonglobal declarations. A
// failed operation leaves the previous state intact. Do not copy after first
// use or access the same session concurrently.
//
// Each Check starts a fresh decision, so learned clauses cannot leak across
// scopes or canceled checks. Neither API input failures, solver limits nor
// context cancellation are UNSAT. The caller must handle errors from all
// operations; a previously failed Assert has not added a clause.
type Session struct {
	decls   []declaration
	symbols map[string]sort
	clauses [][]Literal
	marks   []scope
	terms   int
}

// DeclareInt adds a name for an unbounded mathematical integer.
func (s *Session) DeclareInt(name string) error { return s.declare(name, integerSort, false) }

// DeclareBool adds a name for a Boolean variable.
func (s *Session) DeclareBool(name string) error { return s.declare(name, boolSort, false) }

// DeclareGlobalInt creates a declaration that survives Pop, as used by
// SMT-LIB sessions with global declarations enabled.
func (s *Session) DeclareGlobalInt(name string) error { return s.declare(name, integerSort, true) }

// DeclareGlobalBool creates a Boolean declaration that survives Pop.
func (s *Session) DeclareGlobalBool(name string) error { return s.declare(name, boolSort, true) }

func (s *Session) declare(name string, typ sort, global bool) error {
	if name == "" || len(name) > 128 || strings.ContainsAny(name, "\x00\r\n") {
		return fmt.Errorf("invalid symbol name")
	}
	if s.symbols[name] != 0 {
		return fmt.Errorf("already declared: %q", name)
	}
	if len(s.decls) >= maxNames {
		return solver.ErrLimit
	}
	if s.symbols == nil {
		s.symbols = make(map[string]sort)
	}
	s.symbols[name] = typ
	s.decls = append(s.decls, declaration{symbol: name, sort: typ, global: global})
	return nil
}

// Assert adds a disjunction. An empty clause asserts false.
func (s *Session) Assert(clause ...Literal) error {
	if len(s.clauses) >= maxClauses || len(clause) > maxTerms-s.terms {
		return solver.ErrLimit
	}
	for _, l := range clause {
		if err := s.validate(l); err != nil {
			return err
		}
	}
	s.clauses = append(s.clauses, append([]Literal(nil), clause...))
	s.terms += len(clause)
	return nil
}

func (s *Session) validate(l Literal) error {
	if l.boolean {
		if s.symbols[l.x] != boolSort {
			return fmt.Errorf("undeclared Boolean symbol %q", l.x)
		}
		return nil
	}
	if l.oversize {
		return solver.ErrLimit
	}
	if l.k == nil {
		return fmt.Errorf("missing difference bound")
	}
	for _, name := range []string{l.x, l.y} {
		if name != "" && s.symbols[name] != integerSort {
			return fmt.Errorf("undeclared integer symbol %q", name)
		}
	}
	return nil
}

// Push starts a new scope.
func (s *Session) Push() error {
	if len(s.marks) >= maxScopes {
		return solver.ErrLimit
	}
	s.marks = append(s.marks, scope{len(s.decls), len(s.clauses), s.terms})
	return nil
}

// Pop removes the most recent scope. It fails at the initial level.
func (s *Session) Pop() error {
	if len(s.marks) == 0 {
		return fmt.Errorf("no assertion scope to pop")
	}
	last := len(s.marks) - 1
	m := s.marks[last]
	keep := m.decls
	for _, d := range s.decls[m.decls:] {
		if d.global {
			s.decls[keep] = d
			keep++
		} else {
			delete(s.symbols, d.symbol)
		}
	}
	clear(s.decls[keep:])
	clear(s.clauses[m.clauses:])
	s.decls = s.decls[:keep]
	s.clauses = s.clauses[:m.clauses]
	s.marks = s.marks[:last]
	s.terms = m.terms
	return nil
}

// Model stores immutable assignments to every declared symbol. Integer
// lookups return copies. Neither lookup changes the session.
type Model struct {
	ints  map[string]*big.Int
	bools map[string]bool
}

// Int returns a copy of a mathematical integer value if declared.
func (m Model) Int(symbol string) (*big.Int, bool) {
	v, ok := m.ints[symbol]
	if !ok {
		return nil, false
	}
	return new(big.Int).Set(v), true
}

// Bool returns a Boolean value if declared.
func (m Model) Bool(symbol string) (bool, bool) {
	v, ok := m.bools[symbol]
	return v, ok
}

// Result carries a model only on SAT; Unknown is the zero value.
type Result struct {
	Status solver.Status
	Model  Model
}
