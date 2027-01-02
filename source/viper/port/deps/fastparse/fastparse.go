// Pure-Go port of the used subset of Scala fastparse 2.x.
// Design and examples: API.md in this directory.

package fastparse

import (
	"fmt"
	"strings"
)

// Unit is the Go counterpart of Scala's Unit as a parser result.
type Unit struct{}

// Frame is one entry of a failure stack: a labelled parser and the index it started at.
type Frame struct {
	Name  string
	Index int
}

// Ctx is the Go counterpart of Scala's ParsingRun.
type Ctx struct {
	Input      []rune
	Index      int
	Cut        bool
	Whitespace P[Unit]

	noTrace int
	quiet   int

	// traceIndex is the failure position being explained by a traced run, or -1 (Scala ctx.traceIndex).
	traceIndex   int
	labels       []string // terminals that failed at traceIndex
	failureStack []Frame  // named parsers on the failing path, outermost first (Scala ctx.failureStack)
}

// P is a parser. On success the bool is true and c.Index has advanced.
type P[T any] func(c *Ctx) (T, bool)

// Parsed is the result of Parse.
type Parsed[T any] struct {
	ok      bool
	value   T
	index   int
	failure *Failure
}

// ParsedSuccess builds a successful result (Scala Parsed.Success).
func ParsedSuccess[T any](value T, index int) Parsed[T] {
	return Parsed[T]{ok: true, value: value, index: index}
}

// IsSuccess reports whether the parse succeeded.
func (r Parsed[T]) IsSuccess() bool { return r.ok }

// Value returns the parsed value (zero value on failure).
func (r Parsed[T]) Value() T { return r.value }

// Index returns the end index on success and the failure index on failure.
func (r Parsed[T]) Index() int { return r.index }

// Failure returns the failure, or nil on success.
func (r Parsed[T]) Failure() *Failure { return r.failure }

// Failure is Scala Parsed.Failure(label, index, extra).
type Failure struct {
	Label string
	Index int
	extra *Extra
}

// String is Parsed.Failure.toString. Scala only fills in the label when the parse
// is repeated with tracing, so an untraced failure prints position and context.
func (f *Failure) String() string {
	input := []rune(f.extra.input)
	line, col := lineCol(input, f.Index)
	return fmt.Sprintf("Parsed.Failure(Position %d:%d, found %s)", line, col, formatTrailing(input, f.Index))
}

// Extra carries the trace of a failure (Scala Parsed.Failure's extra).
type Extra struct {
	input string
	run   func() *Trace
}

// Extra returns the extra information of a failure.
func (f *Failure) Extra() *Extra { return f.extra }

// Trace parses the input again with tracing and returns the failure trace (Scala extra.trace()).
func (e *Extra) Trace() *Trace { return e.run() }

// Trace describes a failure.
type Trace struct {
	Input string
	Index int
	Label string
	Stack []Frame

	aggregate     string
	longAggregate string
}

// AggregateMsg is Scala trace.aggregateMsg.
func (t *Trace) AggregateMsg() string { return t.aggregate }

// LongAggregateMsg is Scala trace.longAggregateMsg.
func (t *Trace) LongAggregateMsg() string { return t.longAggregate }

// Parse runs p over input from startIndex. As in Scala, a failure is reported at the index where p stopped
// and carries no label; extra.Trace() parses the input a second time to collect the message, so the side
// effects of p happen again only when a trace is asked for. verboseFailures is accepted for signature parity.
func Parse[T any](input string, p P[T], ws P[Unit], verboseFailures bool, startIndex int) Parsed[T] {
	runes := []rune(input)
	c := &Ctx{Input: runes, Index: startIndex, Whitespace: ws, traceIndex: -1}
	v, ok := p(c)
	if ok {
		return Parsed[T]{ok: true, value: v, index: c.Index}
	}
	idx := c.Index
	run := func() *Trace {
		t := &Ctx{Input: runes, Index: startIndex, Whitespace: ws, traceIndex: idx}
		p(t)
		label := ""
		if len(t.failureStack) > 0 {
			label = t.failureStack[len(t.failureStack)-1].Name
		} else if len(t.labels) > 0 {
			label = t.labels[len(t.labels)-1]
		}
		tr := &Trace{Input: input, Index: idx, Label: label, Stack: t.failureStack}
		tr.aggregate = aggregateMsg(runes, idx, t.labels)
		tr.longAggregate = "Expected " + FormatStack(input, append(append([]Frame(nil), t.failureStack...), Frame{Name: groupLabels(t.labels), Index: idx})) +
			", found " + formatTrailing(runes, idx)
		return tr
	}
	return Parsed[T]{ok: false, index: idx, failure: &Failure{Index: idx, extra: &Extra{input: input, run: run}}}
}

// FormatStack is Scala Parsed.Failure.formatStack: frames as name:line:col joined by " / ".
func FormatStack(input string, stack []Frame) string {
	runes := []rune(input)
	parts := make([]string, 0, len(stack))
	for _, fr := range stack {
		line, col := lineCol(runes, fr.Index)
		parts = append(parts, fmt.Sprintf("%s:%d:%d", fr.Name, line, col))
	}
	return strings.Join(parts, " / ")
}

// lineCol gives 1-based line and column of an index.
func lineCol(input []rune, index int) (int, int) {
	line, col := 1, 1
	for i := 0; i < index && i < len(input); i++ {
		if input[i] == '\n' {
			line++
			col = 1
		} else {
			col++
		}
	}
	return line, col
}

// formatTrailing shows the next 10 runes after index, quoted.
func formatTrailing(input []rune, index int) string {
	if index >= len(input) {
		return "end-of-input"
	}
	end := index + 10
	suffix := ""
	if end < len(input) {
		suffix = "..."
	} else {
		end = len(input)
	}
	return "\"" + literalize(string(input[index:end])) + "\"" + suffix
}

func literalize(s string) string {
	r := strings.NewReplacer("\\", "\\\\", "\"", "\\\"", "\n", "\\n", "\r", "\\r", "\t", "\\t")
	return r.Replace(s)
}

func aggregateMsg(input []rune, index int, labels []string) string {
	line, col := lineCol(input, index)
	return fmt.Sprintf("Expected %s:%d:%d, found %s", groupLabels(labels), line, col, formatTrailing(input, index))
}

// groupLabels renders the aggregated expectations: one label as is, several as (a | b | c).
func groupLabels(labels []string) string {
	if len(labels) == 1 {
		return labels[0]
	}
	return "(" + strings.Join(labels, " | ") + ")"
}

// expect is a terminal failure: it starts a fresh failure and, in a traced run, records label when the
// terminal failed at the traced index. Labels are suppressed inside NoTrace, Opaque and lookahead.
func (c *Ctx) expect(label string) {
	c.freshFailure()
	if c.traceIndex < 0 || c.Index != c.traceIndex || c.noTrace > 0 || c.quiet > 0 {
		return
	}
	for _, l := range c.labels {
		if l == label {
			return
		}
	}
	c.labels = append(c.labels, label)
}

// freshFailure is Scala ctx.freshFailure(): a new failure forgets the stack of an older one.
func (c *Ctx) freshFailure() { c.failureStack = nil }

// skipWS runs the whitespace parser, if any.
func (c *Ctx) skipWS() {
	if c.Whitespace != nil {
		c.Whitespace(c)
	}
}

// attempt runs p with a fresh cut flag. It reports whether a cut was passed inside p.
func attempt[T any](c *Ctx, p P[T]) (T, bool, bool) {
	saved := c.Cut
	c.Cut = false
	v, ok := p(c)
	cut := c.Cut
	c.Cut = saved || cut
	return v, ok, cut
}
