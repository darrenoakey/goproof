package smt

import (
	"strconv"
	"strings"

	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/logic"
)

// edge justifies one equality of the proof forest: a literal that is true in
// the candidate, or, when lit is 0, congruence of the applications a and b.
type edge struct {
	lit  solver.Literal
	a, b int
}

type equation struct {
	x, y int
	why  edge
}

// closure is congruence closure over the terms registered when it was built.
type closure struct {
	args    [][]int
	heads   []string // empty for terms without congruence
	root    []int
	members [][]int
	uses    [][]int
	reads   [][]int // by first operand, never changed by merging
	table   map[string]int
	next    []int // proof forest
	why     []edge
	queue   []equation
}

func newClosure(args [][]int, heads []string) *closure {
	n := len(args)
	c := &closure{
		args: args, heads: heads, root: make([]int, n), members: make([][]int, n),
		uses: make([][]int, n), reads: make([][]int, n), table: make(map[string]int, n), next: make([]int, n), why: make([]edge, n),
	}
	for i := range args {
		c.root[i], c.members[i], c.next[i] = i, []int{i}, -1
	}
	for i := range args {
		if len(args[i]) > 0 {
			c.reads[args[i][0]] = append(c.reads[args[i][0]], i)
		}
		if heads[i] == "" {
			continue
		}
		c.table[c.signature(i)] = i
		for _, a := range args[i] {
			c.uses[a] = append(c.uses[a], i)
		}
	}
	return c
}

// headOf names an operation for congruence. Operations of propositional
// structure and comparisons are left to the other procedures.
func headOf(t *logic.Term) string {
	switch t.Op() {
	case logic.OpNot, logic.OpAnd, logic.OpOr, logic.OpForall, logic.OpEq, logic.OpLe, logic.OpLt:
		return ""
	}
	if len(t.Args()) == 0 {
		return ""
	}
	var s strings.Builder
	s.WriteString(strconv.Itoa(int(t.Op())) + "|" + strconv.Quote(t.Name()) + "|" + t.Sort().String())
	if t.Op() == logic.OpLin {
		s.WriteString("|" + t.Number().RatString())
		for _, k := range t.Coefs() {
			s.WriteString("*" + k.RatString())
		}
	}
	return s.String()
}

func (c *closure) signature(i int) string {
	var s strings.Builder
	s.WriteString(c.heads[i])
	for _, a := range c.args[i] {
		s.WriteString("," + strconv.Itoa(c.root[a]))
	}
	return s.String()
}

func (c *closure) same(x, y int) bool { return c.root[x] == c.root[y] }

func (c *closure) merge(x, y int, lit solver.Literal) {
	c.queue = append(c.queue, equation{x, y, edge{lit: lit}})
	for len(c.queue) > 0 {
		e := c.queue[len(c.queue)-1]
		c.queue = c.queue[:len(c.queue)-1]
		c.join(e)
	}
}

func (c *closure) join(e equation) {
	x, y := e.x, e.y
	from, to := c.root[x], c.root[y]
	if from == to {
		return
	}
	if len(c.members[from]) > len(c.members[to]) {
		x, y, from, to = y, x, to, from
	}
	// Reverse the proof path of x so that x becomes a root, then hang it on y.
	prev, why := y, e.why
	for cur := x; cur >= 0; {
		next, old := c.next[cur], c.why[cur]
		c.next[cur], c.why[cur] = prev, why
		prev, why, cur = cur, old, next
	}
	for _, m := range c.members[from] {
		c.root[m] = to
	}
	c.members[to] = append(c.members[to], c.members[from]...)
	for _, u := range c.uses[from] {
		sig := c.signature(u)
		if v, ok := c.table[sig]; !ok {
			c.table[sig] = u
		} else if !c.same(u, v) {
			c.queue = append(c.queue, equation{u, v, edge{a: u, b: v}})
		}
	}
	c.uses[to] = append(c.uses[to], c.uses[from]...)
}

// explain adds to lits literals which together imply that x equals y.
func (c *closure) explain(x, y int, lits map[solver.Literal]bool) {
	used := make(map[int]bool)
	work := [][2]int{{x, y}}
	for len(work) > 0 {
		x, y := work[len(work)-1][0], work[len(work)-1][1]
		work = work[:len(work)-1]
		if x == y {
			continue
		}
		above := make(map[int]bool)
		for n := x; n >= 0; n = c.next[n] {
			above[n] = true
		}
		meet := y
		for !above[meet] {
			meet = c.next[meet]
		}
		for _, start := range [2]int{x, y} {
			for n := start; n != meet; n = c.next[n] {
				if used[n] {
					continue
				}
				used[n] = true
				if w := c.why[n]; w.lit != 0 {
					lits[w.lit] = true
				} else {
					for i, a := range c.args[w.a] {
						work = append(work, [2]int{a, c.args[w.b][i]})
					}
				}
			}
		}
	}
}
