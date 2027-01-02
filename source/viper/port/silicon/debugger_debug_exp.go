// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/debugger/DebugExp.scala

package silicon

import (
	"fmt"
	"strconv"
	"strings"
	"sync/atomic"

	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// DebugExpObjT is the companion object DebugExp.
type DebugExpObjT struct {
	idCounter atomic.Int64
}

var DebugExpObj = &DebugExpObjT{}

// CreateInstance is DebugExp.createInstance.
func (o *DebugExpObjT) CreateInstance(description rt.Option[string], originalExp rt.Option[silver.Exp],
	finalExp rt.Option[silver.Exp], term rt.Option[Term], isInternal_ bool, children *InsertionOrderedSet[DebugExp]) DebugExp {
	originalExpSimplified := originalExp.Map(func(e silver.Exp) silver.Exp { return silver.Simplifier.Simplify(e, true) })
	finalExpSimplified := finalExp.Map(func(e silver.Exp) silver.Exp { return silver.Simplifier.Simplify(e, true) })
	debugExp := NewDebugExp(int(o.idCounter.Add(1)-1), description, originalExpSimplified, finalExpSimplified, term, isInternal_, children)
	return debugExp
}

func (o *DebugExpObjT) CreateInstance2(description rt.Option[string], originalExp rt.Option[silver.Exp],
	finalExp rt.Option[silver.Exp], children *InsertionOrderedSet[DebugExp]) DebugExp {
	return o.CreateInstance(description, originalExp, finalExp, rt.None[Term](), false, children)
}

func (o *DebugExpObjT) CreateInstance3(description string, children *InsertionOrderedSet[DebugExp]) DebugExp {
	return o.CreateInstance(rt.Some(description), rt.None[silver.Exp](), rt.None[silver.Exp](), rt.None[Term](), false, children)
}

func (o *DebugExpObjT) CreateInstance4(description string) DebugExp {
	return o.CreateInstance(rt.Some(description), rt.None[silver.Exp](), rt.None[silver.Exp](), rt.None[Term](), false,
		InsertionOrderedSetObj_Apply[DebugExp]())
}

func (o *DebugExpObjT) CreateInstance5(description string, isInternal_ bool) DebugExp {
	return o.CreateInstance(rt.Some(description), rt.None[silver.Exp](), rt.None[silver.Exp](), rt.None[Term](), isInternal_,
		InsertionOrderedSetObj_Apply[DebugExp]())
}

func (o *DebugExpObjT) CreateInstance6(description string, term Term, isInternal_ bool) DebugExp {
	return o.CreateInstance(rt.Some(description), rt.None[silver.Exp](), rt.None[silver.Exp](), rt.Some(term), isInternal_,
		InsertionOrderedSetObj_Apply[DebugExp]())
}

func (o *DebugExpObjT) CreateInstance7(originalExp silver.Exp, finalExp silver.Exp) DebugExp {
	return o.CreateInstance(rt.None[string](), rt.Some(originalExp), rt.Some(finalExp), rt.None[Term](), false,
		InsertionOrderedSetObj_Apply[DebugExp]())
}

func (o *DebugExpObjT) CreateInstance8(originalExp rt.Option[silver.Exp], finalExp rt.Option[silver.Exp]) DebugExp {
	return o.CreateInstance(rt.None[string](), rt.Some(originalExp.Get()), rt.Some(finalExp.Get()), rt.None[Term](), false,
		InsertionOrderedSetObj_Apply[DebugExp]())
}

func (o *DebugExpObjT) CreateImplicationInstance(description rt.Option[string], originalExp rt.Option[silver.Exp],
	finalExp rt.Option[silver.Exp], term rt.Option[Term], isInternal_ bool, children *InsertionOrderedSet[DebugExp]) *ImplicationDebugExp {
	debugExp := NewImplicationDebugExp(int(o.idCounter.Add(1)-1), description,
		originalExp.Map(func(e silver.Exp) silver.Exp { return silver.Simplifier.Simplify(e, true) }),
		finalExp.Map(func(e silver.Exp) silver.Exp { return silver.Simplifier.Simplify(e, true) }),
		term, isInternal_, children)
	return debugExp
}

func (o *DebugExpObjT) CreateQuantifiedInstance(description rt.Option[string], isInternal_ bool,
	children *InsertionOrderedSet[DebugExp], quantifier string, qvars []silver.Exp, tQvars []*Var,
	triggers []*silver.Trigger, tTriggers []*Trigger) *QuantifiedDebugExp {
	debugExp := NewQuantifiedDebugExp(int(o.idCounter.Add(1)-1), description, isInternal_, children,
		quantifier, qvars, tQvars, triggers, tTriggers)
	return debugExp
}

// DebugExp is the class DebugExp (all its members; the DebugExpBase holds the state).
type DebugExp interface {
	Is_DebugExp()
	Id() int
	Description() rt.Option[string]
	OriginalExp() rt.Option[silver.Exp]
	FinalExp() rt.Option[silver.Exp]
	Term() rt.Option[Term]
	IsInternal_() bool
	Children() *InsertionOrderedSet[DebugExp]
	IsGlobal() bool
	WithTerm(newTerm Term) DebugExp
	GetAllTerms(visited debugExpSet) []Term
	IsInternal() bool
	RemoveChildrenById(ids []int) DebugExp
	String() string
	ChildrenToString(currDepth int, maxDepth int, config *DebugExpPrintConfiguration) string
	GetTopLevelString(currDepth int, config *DebugExpPrintConfiguration) string
	String2(currDepth int, maxDepth int, config *DebugExpPrintConfiguration) string
	GetExpWithId(id int, visited debugExpSet) rt.Option[DebugExp]
	String3(config *DebugExpPrintConfiguration) string
}

// debugExpSet is the Go stand-in for mutable.HashSet[DebugExp] (passed by reference).
type debugExpSet = map[DebugExp]bool

// DebugExpBase holds the state and overridable behaviour of DebugExp.
type DebugExpBase struct {
	rt.SelfHolder
	id           int
	description  rt.Option[string]
	originalExp  rt.Option[silver.Exp]
	finalExp     rt.Option[silver.Exp]
	term         rt.Option[Term]
	isInternal_  bool
	children     *InsertionOrderedSet[DebugExp]
	isGlobalLazy rt.Lazy[bool]
}

func (b *DebugExpBase) self() DebugExp { return b.Self().(DebugExp) }

func (b *DebugExpBase) Id() int                                  { return b.id }
func (b *DebugExpBase) Description() rt.Option[string]           { return b.description }
func (b *DebugExpBase) OriginalExp() rt.Option[silver.Exp]       { return b.originalExp }
func (b *DebugExpBase) FinalExp() rt.Option[silver.Exp]          { return b.finalExp }
func (b *DebugExpBase) Term() rt.Option[Term]                    { return b.term }
func (b *DebugExpBase) IsInternal_() bool                        { return b.isInternal_ }
func (b *DebugExpBase) Children() *InsertionOrderedSet[DebugExp] { return b.children }

// IsGlobal is the lazy val isGlobal of DebugExp.
func (b *DebugExpBase) IsGlobal() bool {
	return b.isGlobalLazy.Get(func() bool {
		thisGlobal := true
		if t, ok := b.term.Unpack(); ok {
			thisGlobal = PathConditions.IsGlobal(t)
		}
		if !thisGlobal {
			return false
		}
		for _, c := range b.children.Iterator() {
			if !c.IsGlobal() {
				return false
			}
		}
		return true
	})
}

func (b *DebugExpBase) WithTerm(newTerm Term) DebugExp {
	return NewDebugExp(b.id, b.description, b.originalExp, b.finalExp, rt.Some(newTerm), b.isInternal_, b.children)
}

func (b *DebugExpBase) GetAllTerms(visited debugExpSet) []Term {
	if visited[b.self()] {
		return []Term{}
	}
	visited[b.self()] = true
	out := make([]Term, 0)
	if t, ok := b.term.Unpack(); ok {
		out = append(out, t)
	}
	for _, c := range b.children.Iterator() {
		out = append(out, c.GetAllTerms(visited)...)
	}
	return out
}

func (b *DebugExpBase) IsInternal() bool { return b.isInternal_ }

func (b *DebugExpBase) RemoveChildrenById(ids []int) DebugExp {
	newChildren := InsertionOrderedSetObj_Apply[DebugExp]()
	for _, i := range b.children.Iterator() {
		if !rt.Contains(ids, i.Id()) {
			newChildren = newChildren.Incl(i.RemoveChildrenById(ids))
		}
	}
	return NewDebugExp(b.id, b.description, b.originalExp, b.finalExp, b.term, b.isInternal_, newChildren)
}

func (b *DebugExpBase) ChildrenToString(currDepth int, maxDepth int, config *DebugExpPrintConfiguration) string {
	nonInternalChildren := make([]DebugExp, 0)
	for _, de := range b.children.Iterator() {
		if config.IsPrintInternalEnabled() || !de.IsInternal() {
			nonInternalChildren = append(nonInternalChildren, de)
		}
	}
	if len(nonInternalChildren) == 0 {
		return ""
	}
	if maxDepth <= currDepth {
		return "[...]"
	}
	resBuilder := &strings.Builder{}
	childrenToShow := nonInternalChildren
	if config.NChildrenToShow() > 0 && config.NChildrenToShow() < len(nonInternalChildren) {
		childrenToShow = nonInternalChildren[:config.NChildrenToShow()]
	}
	for _, de := range childrenToShow {
		resBuilder.WriteString(de.String2(currDepth+1, maxDepth, config))
	}
	if len(childrenToShow) < len(nonInternalChildren) {
		resBuilder.WriteString("\n\t" + strings.Repeat("\t", currDepth+1) + "[...]")
	}
	return resBuilder.String()
}

func (b *DebugExpBase) GetTopLevelString(currDepth int, config *DebugExpPrintConfiguration) string {
	toDisplayStr := ""
	if config.PrintInternalTermRepresentation() {
		if t, ok := b.term.Unpack(); ok {
			toDisplayStr = t.String()
		}
	} else if e, ok := b.finalExp.Unpack(); ok {
		toDisplayStr = e.String()
	}
	toDisplayDefined := false
	if config.PrintInternalTermRepresentation() {
		toDisplayDefined = b.term.IsDefined()
	} else {
		toDisplayDefined = b.finalExp.IsDefined()
	}
	delimiter := ""
	if toDisplayDefined && b.description.IsDefined() {
		delimiter = ": "
	}
	desc := ""
	if d, ok := b.description.Unpack(); ok {
		desc = d
	}
	return "\n\t" + strings.Repeat("\t", currDepth) + "[" + strconv.Itoa(b.id) + "] " + desc + delimiter + toDisplayStr
}

func (b *DebugExpBase) String2(currDepth int, maxDepth int, config *DebugExpPrintConfiguration) string {
	if b.isInternal_ && !config.IsPrintInternalEnabled() {
		return ""
	}
	m := max(maxDepth, config.NodeToHierarchyLevelMap().GetOrElse(b.id, func() int { return 0 }))
	return b.self().GetTopLevelString(currDepth, config) + b.self().ChildrenToString(currDepth, m, config)
}

func (b *DebugExpBase) GetExpWithId(id int, visited debugExpSet) rt.Option[DebugExp] {
	if visited[b.self()] {
		return rt.None[DebugExp]()
	}
	visited[b.self()] = true
	if b.id == id {
		return rt.Some(b.self())
	}
	toSearch := b.children.Iterator()
	var found rt.Option[DebugExp] = rt.None[DebugExp]()
	for i := 0; found.IsEmpty() && i < len(toSearch); i++ {
		found = toSearch[i].GetExpWithId(id, visited)
	}
	return found
}

func (b *DebugExpBase) String3(config *DebugExpPrintConfiguration) string {
	return b.self().String2(0, config.PrintHierarchyLevel(), config)
}

func (b *DebugExpBase) String() string {
	return b.self().String2(0, 6, NewDebugExpPrintConfiguration())
}

// DebugExpImpl is the concrete DebugExp instance.
type DebugExpImpl struct {
	DebugExpBase
}

// NewDebugExp constructs a DebugExp.
func NewDebugExp(id int, description rt.Option[string], originalExp rt.Option[silver.Exp],
	finalExp rt.Option[silver.Exp], term rt.Option[Term], isInternal_ bool,
	children *InsertionOrderedSet[DebugExp]) *DebugExpImpl {
	x := &DebugExpImpl{DebugExpBase{id: id, description: description, originalExp: originalExp,
		finalExp: finalExp, term: term, isInternal_: isInternal_, children: children}}
	x.InitSelf(x)
	return x
}

func (*DebugExpImpl) Is_DebugExp() {}

// ImplicationDebugExp is the subclass ImplicationDebugExp of DebugExp.
type ImplicationDebugExp struct {
	DebugExpBase
}

// NewImplicationDebugExp constructs an ImplicationDebugExp.
func NewImplicationDebugExp(id int, description rt.Option[string], originalExp rt.Option[silver.Exp],
	finalExp rt.Option[silver.Exp], term rt.Option[Term], isInternal_ bool,
	children *InsertionOrderedSet[DebugExp]) *ImplicationDebugExp {
	x := &ImplicationDebugExp{DebugExpBase{id: id, description: description, originalExp: originalExp,
		finalExp: finalExp, term: term, isInternal_: isInternal_, children: children}}
	x.InitSelf(x)
	return x
}

func (*ImplicationDebugExp) Is_DebugExp() {}

func (x *ImplicationDebugExp) GetAllTerms(visited debugExpSet) []Term {
	if visited[x] {
		return []Term{}
	}
	visited[x] = true
	rt.Assert(x.term.IsDefined(), nil)
	terms := make([]Term, 0)
	for _, c := range x.children.Iterator() {
		terms = append(terms, c.GetAllTerms(visited)...)
	}
	return []Term{ImpliesObj.Apply(rt.Tuple2[Term, Term]{F1: x.term.Get(), F2: AndObj.Apply2(terms)})}
}

func (x *ImplicationDebugExp) String2(currDepth int, maxDepth int, config *DebugExpPrintConfiguration) string {
	if x.isInternal_ && !config.IsPrintInternalEnabled() {
		return ""
	}
	m := max(maxDepth, config.NodeToHierarchyLevelMap().GetOrElse(x.id, func() int { return 0 }))
	if x.children.NonEmpty() {
		return x.GetTopLevelString(currDepth, config) + " ==> " + x.ChildrenToString(currDepth, m, config)
	}
	return "true"
}

// QuantifiedDebugExp is the subclass QuantifiedDebugExp of DebugExp.
type QuantifiedDebugExp struct {
	DebugExpBase
	quantifier string
	qvars      []silver.Exp
	tQvars     []*Var
	triggers   []*silver.Trigger
	tTriggers  []*Trigger
}

// NewQuantifiedDebugExp constructs a QuantifiedDebugExp.
func NewQuantifiedDebugExp(id int, description rt.Option[string], isInternal_ bool,
	children *InsertionOrderedSet[DebugExp], quantifier string, qvars []silver.Exp, tQvars []*Var,
	triggers []*silver.Trigger, tTriggers []*Trigger) *QuantifiedDebugExp {
	x := &QuantifiedDebugExp{
		DebugExpBase: DebugExpBase{id: id, description: description, isInternal_: isInternal_, children: children},
		quantifier:   quantifier, qvars: qvars, tQvars: tQvars, triggers: triggers, tTriggers: tTriggers,
	}
	x.InitSelf(x)
	return x
}

func (*QuantifiedDebugExp) Is_DebugExp()                 {}
func (x *QuantifiedDebugExp) Quantifier() string         { return x.quantifier }
func (x *QuantifiedDebugExp) Qvars() []silver.Exp        { return x.qvars }
func (x *QuantifiedDebugExp) TQvars() []*Var             { return x.tQvars }
func (x *QuantifiedDebugExp) Triggers() []*silver.Trigger { return x.triggers }
func (x *QuantifiedDebugExp) TTriggers() []*Trigger       { return x.tTriggers }

func (x *QuantifiedDebugExp) GetAllTerms(visited debugExpSet) []Term {
	if visited[x] {
		return []Term{}
	}
	visited[x] = true
	var q Quantifier = Exists
	if x.quantifier == "QA" {
		q = Forall
	}
	terms := make([]Term, 0)
	for _, c := range x.children.Iterator() {
		terms = append(terms, c.GetAllTerms(visited)...)
	}
	return []Term{QuantificationObj.Apply2(q, x.tQvars, AndObj.Apply2(terms), x.tTriggers)}
}

func (x *QuantifiedDebugExp) String2(currDepth int, maxDepth int, config *DebugExpPrintConfiguration) string {
	if x.isInternal_ && !config.IsPrintInternalEnabled() {
		return ""
	}
	if len(x.qvars) > 0 {
		kw := "exists"
		if x.quantifier == "QA" {
			kw = "forall"
		}
		m := max(maxDepth, config.NodeToHierarchyLevelMap().GetOrElse(x.id, func() int { return 0 }))
		return "\n\t" + strings.Repeat("\t", currDepth) + "[" + strconv.Itoa(x.id) + "] " + kw + " " +
			rt.MkString(x.qvars, "", ", ", "") + " :: " + x.ChildrenToString(currDepth, m, config)
	}
	return x.GetTopLevelString(currDepth, config)
}

// DebugExpPrintConfiguration holds the flags controlling DebugExp printing.
type DebugExpPrintConfiguration struct {
	isPrintInternalEnabled          bool
	nChildrenToShow                 int
	printHierarchyLevel             int
	nodeToHierarchyLevelMap         rt.Map[int, int]
	isPrintAxiomsEnabled            bool
	printInternalTermRepresentation bool
	printOldHeaps                   bool
}

// NewDebugExpPrintConfiguration constructs a DebugExpPrintConfiguration with the Scala defaults.
func NewDebugExpPrintConfiguration() *DebugExpPrintConfiguration {
	return &DebugExpPrintConfiguration{
		isPrintInternalEnabled:  false,
		nChildrenToShow:         5,
		printHierarchyLevel:     2,
		nodeToHierarchyLevelMap: rt.EmptyMap[int, int](),
		isPrintAxiomsEnabled:    false,
	}
}

func (c *DebugExpPrintConfiguration) IsPrintInternalEnabled() bool     { return c.isPrintInternalEnabled }
func (c *DebugExpPrintConfiguration) SetIsPrintInternalEnabled(v bool) { c.isPrintInternalEnabled = v }
func (c *DebugExpPrintConfiguration) NChildrenToShow() int             { return c.nChildrenToShow }
func (c *DebugExpPrintConfiguration) SetNChildrenToShow(v int)         { c.nChildrenToShow = v }
func (c *DebugExpPrintConfiguration) PrintHierarchyLevel() int         { return c.printHierarchyLevel }
func (c *DebugExpPrintConfiguration) SetPrintHierarchyLevelVal(v int)  { c.printHierarchyLevel = v }
func (c *DebugExpPrintConfiguration) NodeToHierarchyLevelMap() rt.Map[int, int] {
	return c.nodeToHierarchyLevelMap
}
func (c *DebugExpPrintConfiguration) SetNodeToHierarchyLevelMap(v rt.Map[int, int]) {
	c.nodeToHierarchyLevelMap = v
}
func (c *DebugExpPrintConfiguration) IsPrintAxiomsEnabled() bool { return c.isPrintAxiomsEnabled }
func (c *DebugExpPrintConfiguration) SetIsPrintAxiomsEnabled(v bool) {
	c.isPrintAxiomsEnabled = v
}
func (c *DebugExpPrintConfiguration) PrintInternalTermRepresentation() bool {
	return c.printInternalTermRepresentation
}
func (c *DebugExpPrintConfiguration) SetPrintInternalTermRepresentation(v bool) {
	c.printInternalTermRepresentation = v
}
func (c *DebugExpPrintConfiguration) PrintOldHeaps() bool     { return c.printOldHeaps }
func (c *DebugExpPrintConfiguration) SetPrintOldHeaps(v bool) { c.printOldHeaps = v }

// SetPrintHierarchyLevel sets printHierarchyLevel from "full", "top" or a number.
func (c *DebugExpPrintConfiguration) SetPrintHierarchyLevel(level string) {
	switch level {
	case "full":
		c.printHierarchyLevel = 100
	case "top":
		c.printHierarchyLevel = 0
	default:
		if v, ok := debugExpParseIntOption(level); ok {
			c.printHierarchyLevel = v
		}
	}
}

func (c *DebugExpPrintConfiguration) AddHierarchyLevelForId(str string) {
	strSplit := strings.Split(str, "->")
	if len(strSplit) < 2 {
		fmt.Println("invalid input")
		return
	}
	level, ok := debugExpParseIntOption(rt.JavaTrim(strSplit[1]))
	if !ok {
		fmt.Println("invalid input")
		return
	}
	for _, sId := range strings.Split(strSplit[0], ",") {
		if value, ok := debugExpParseIntOption(rt.JavaTrim(sId)); ok {
			c.nodeToHierarchyLevelMap = c.nodeToHierarchyLevelMap.Updated(value, level)
		}
	}
}

func (c *DebugExpPrintConfiguration) String() string {
	return "  isPrintInternalEnabled = " + strconv.FormatBool(c.isPrintInternalEnabled) + "\n" +
		"  nChildrenToShow        = " + strconv.Itoa(c.nChildrenToShow) + "\n" +
		"  printHierarchyLevel    = " + strconv.Itoa(c.printHierarchyLevel) + "\n" +
		"  hierarchy per id       = " + rt.Str(c.nodeToHierarchyLevelMap) + "\n" +
		"  isPrintAxiomsEnabled   = " + strconv.FormatBool(c.isPrintAxiomsEnabled) + "\n" +
		"  printInternalTermReps  = " + strconv.FormatBool(c.printInternalTermRepresentation) + "\n" +
		"  printOldHeaps          = " + strconv.FormatBool(c.printOldHeaps) + "\n"
}

// debugExpParseIntOption is Scala's String.toIntOption.
func debugExpParseIntOption(s string) (int, bool) {
	n, err := strconv.ParseInt(s, 10, 32)
	return int(n), err == nil
}

// DebugAxiom is a description with its terms.
type DebugAxiom struct {
	description string
	terms       *InsertionOrderedSet[Term]
}

// NewDebugAxiom constructs a DebugAxiom.
func NewDebugAxiom(description string, terms *InsertionOrderedSet[Term]) *DebugAxiom {
	return &DebugAxiom{description: description, terms: terms}
}

func (a *DebugAxiom) Description() string               { return a.description }
func (a *DebugAxiom) Terms() *InsertionOrderedSet[Term] { return a.terms }
func (a *DebugAxiom) String() string {
	return a.description + ":\n\t\t" + rt.MkString(a.terms.Iterator(), "", "\n\t\t", "") + "\n"
}
