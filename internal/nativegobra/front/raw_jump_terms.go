package front

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	"github.com/darrenoakey/goproof/solver/logic"
)

// The bridge between the linear forms of the jump executor and the terms of
// solver/logic, in which the other lanes state facts and goals. Every
// conversion is exact. docs/parity-lanes/INTEGRATION.md, section 1.

// TermQuery asks whether Prove follows from Assume. Only solver/smt decides it.
type TermQuery struct {
	Builder *logic.Builder
	Assume  []*logic.Term
	Prove   *logic.Term
	Partial bool // as for a Query: a counterexample means nothing
}

// logic is the one builder of the function being lowered.
func (r *jumpRun) logic() *logic.Builder {
	if r.builder == nil {
		r.builder = logic.NewBuilder()
	}
	return r.builder
}

// intTerm states v as a term. An atom is the constant of its name.
func (r *jumpRun) intTerm(v sliceInt) *logic.Term {
	b := r.logic()
	sum := []*logic.Term{b.BigInt(v.c)}
	for _, n := range v.names() {
		sum = append(sum, b.Scale(new(big.Rat).SetInt(v.t[n]), b.Const(n, logic.IntSort())))
	}
	return b.Add(sum...)
}

// boolTerm states v as a term.
func (r *jumpRun) boolTerm(v sliceBool) *logic.Term {
	b := r.logic()
	switch v.op {
	case "true", "false":
		return b.Bool(v.op == "true")
	case "term":
		return v.term
	case "not-term":
		return b.Not(v.term)
	case "and", "or":
		args := make([]*logic.Term, len(v.args))
		for i, a := range v.args {
			args[i] = r.boolTerm(a)
		}
		if v.op == "and" {
			return b.And(args...)
		}
		return b.Or(args...)
	case "eq":
		return b.Eq(r.intTerm(v.x), b.Int(0))
	case "ne":
		return b.Not(b.Eq(r.intTerm(v.x), b.Int(0)))
	case "le":
		return b.Le(r.intTerm(v.x), b.Int(0))
	}
	r.stop(fmt.Errorf("native front: condition %q has no term", v.op))
	return b.False()
}

// termBool is the condition t.
func termBool(t *logic.Term) sliceBool {
	switch t.Op() {
	case logic.OpTrue:
		return sliceTrue
	case logic.OpFalse:
		return sliceFalse
	}
	return sliceBool{op: "term", term: t}
}

// termInt is the integer t: a numeral as it is, anything else under a name
// whose meaning, that it equals t, joins every query that mentions it.
func (r *jumpRun) termInt(t *logic.Term) sliceInt {
	if t.Op() == logic.OpNum && t.Sort().Equal(logic.IntSort()) {
		return sliceInt{c: new(big.Int).Set(t.Number().Num())}
	}
	key := "term " + t.Key()
	if v, ok := r.quotient[key]; ok {
		return v
	}
	v := r.terms.fresh("term")
	r.quotient[key] = v
	r.meaning[v.names()[0]] = termBool(r.logic().Eq(r.intTerm(v), t)) // a wrong sort makes the builder fail
	return v
}

// define says what is known of the constant c, which the caller made with Fresh
// while it evaluated an expression. It joins every query that mentions c, so an
// evaluation needs no new state for it. Other paths may have such queries too. So
// there must be a value of c that satisfies the facts WHATEVER all other terms are:
// 0 < h ==> 0 < c && c < h is right, and 0 < c && c < h is not, since it says 0 < h.
func (r *jumpRun) define(c *logic.Term, facts ...*logic.Term) {
	if c == nil || c.Op() != logic.OpConst || !strings.HasPrefix(c.Name(), "!") {
		r.stop(fmt.Errorf("native front: only a fresh constant can be defined"))
		return
	}
	if len(facts) == 0 {
		return
	}
	known := termBool(r.logic().And(facts...))
	if old, had := r.meaning[c.Name()]; had {
		known = sliceAll(old, known)
	}
	r.meaning[c.Name()] = known
}

// always adds facts that are true in every execution, whatever the path, such as
// that the inverse of a field function gives back the struct. They join every
// query over terms.
func (r *jumpRun) always(facts ...*logic.Term) {
	for _, t := range facts {
		if f := termBool(t); f.op != "true" && !slices.ContainsFunc(r.valid, func(g sliceBool) bool { return g.term == f.term && g.op == f.op }) {
			r.valid = append(r.valid, f)
		}
	}
}

// incomplete says that queries do not have all that is known of the function of
// this name in the builder, such as a recursive one whose body is put in only once.
// Every query that mentions it, also in a definition, is then Partial.
func (r *jumpRun) incomplete(function string) {
	if r.partial == nil {
		r.partial = map[string]bool{}
	}
	r.partial[function] = true
}

// leavesOut reports whether a mentions a function that is incomplete.
func (r *jumpRun) leavesOut(a sliceBool) bool {
	if len(r.partial) == 0 {
		return false
	}
	seen := map[*logic.Term]bool{}
	var walk func(*logic.Term) bool
	walk = func(t *logic.Term) bool {
		if seen[t] {
			return false
		}
		seen[t] = true
		if (t.Op() == logic.OpApp || t.Op() == logic.OpConst) && r.partial[t.Name()] {
			return true
		}
		return slices.ContainsFunc(t.Args(), walk)
	}
	return a.term != nil && walk(a.term) || slices.ContainsFunc(a.args, r.leavesOut)
}

// termConstants visits the name of every free constant in t.
func termConstants(t *logic.Term, visit func(string)) {
	seen := map[*logic.Term]bool{}
	var walk func(*logic.Term)
	walk = func(t *logic.Term) {
		if seen[t] {
			return
		}
		seen[t] = true
		if t.Op() == logic.OpConst {
			visit(t.Name())
		}
		for _, a := range t.Args() {
			walk(a)
		}
	}
	walk(t)
}

func (a sliceBool) hasTerm() bool {
	if a.term != nil {
		return true
	}
	for _, x := range a.args {
		if x.hasTerm() {
			return true
		}
	}
	return false
}

// termQuery states assumed and goal, with nothing weakened.
func (r *jumpRun) termQuery(assumed []sliceBool, goal sliceBool) (*TermQuery, error) {
	q := &TermQuery{Builder: r.logic()}
	for _, x := range assumed {
		q.Assume = append(q.Assume, r.boolTerm(x))
	}
	q.Prove = r.boolTerm(goal)
	if r.err != nil {
		return nil, r.err
	}
	if err := q.Builder.Err(); err != nil {
		return nil, fmt.Errorf("a term is not well formed: %w", err)
	}
	return q, nil
}
