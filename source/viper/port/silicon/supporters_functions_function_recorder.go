// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/functions/FunctionRecorder.scala

package silicon

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// TODO: FunctionRecorder records Function, Var, etc., which are later on turned into corresponding
//
//	declarations (e.g. FunctionDecl), see FunctionData's field freshSymbolsAcrossAllPhases.
//	Only macros are already recorded as MacroDecls — this should be the case for Functions,
//	etc. as well.
type FunctionRecorder interface {
	Mergeable[FunctionRecorder]
	Is_FunctionRecorder()
	Arguments() rt.Option[[]rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]]
	LocToSnaps() rt.Map[rt.Tuple2[silver.LocationAccess, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]]
	LocToSnap() rt.Map[rt.Tuple2[silver.LocationAccess, []ExpContext], Term]
	FappToSnaps() rt.Map[rt.Tuple2[*silver.FuncApp, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]]
	FappToSnap() rt.Map[rt.Tuple2[*silver.FuncApp, []ExpContext], Term]
	FreshFvfsAndDomains() *InsertionOrderedSet[*SnapshotMapDefinition]
	FreshPermMaps() *InsertionOrderedSet[*PermMapDefinition]
	FreshFieldInvs() *InsertionOrderedSet[*InverseFunctions]
	FreshConstrainedVars() *InsertionOrderedSet[rt.Tuple2[*Var, Term]]
	FreshConstraints() *InsertionOrderedSet[Term]
	FreshSnapshots() *InsertionOrderedSet[Function]
	FreshPathSymbols() *InsertionOrderedSet[Function]
	FreshMacros() *InsertionOrderedSet[*MacroDecl]
	RecordSnapshot(loc silver.LocationAccess, guards []Term, snap Term) FunctionRecorder
	RecordSnapshot2(fapp *silver.FuncApp, guards []Term, snap Term) FunctionRecorder
	RecordFvfAndDomain(fvfDef *SnapshotMapDefinition) FunctionRecorder
	RecordPermMap(pmDef *PermMapDefinition) FunctionRecorder
	RecordFieldInv(inv *InverseFunctions) FunctionRecorder
	RecordConstrainedVar(v *Var, constraint Term) FunctionRecorder
	RecordConstraint(constraint Term) FunctionRecorder
	RecordFreshSnapshot(snap Function) FunctionRecorder
	RecordPathSymbol(symbol Function) FunctionRecorder
	RecordFreshMacro(decl *MacroDecl) FunctionRecorder
	Depth() int
	ChangeDepthBy(delta int) FunctionRecorder
	EnterLet(l *silver.Let) FunctionRecorder
	LeaveLet(l *silver.Let) FunctionRecorder
	EnterQuantifiedExp(q silver.QuantifiedExp) FunctionRecorder
	LeaveQuantifiedExp(q silver.QuantifiedExp) FunctionRecorder
}

type ExpContext interface {
	Is_ExpContext()
}

// LetContext is case class LetContext(l: ast.Let) extends ExpContext.
type LetContext struct {
	l *silver.Let
}

func NewLetContext(l *silver.Let) *LetContext { return &LetContext{l: l} }
func (*LetContext) Is_ExpContext()            {}
func (x *LetContext) L() *silver.Let          { return x.l }
func (x *LetContext) ProductPrefix() string   { return "LetContext" }
func (x *LetContext) ProductElements() []any  { return []any{x.l} }

// QuantifierContext is case class QuantifierContext(q: ast.QuantifiedExp) extends ExpContext.
type QuantifierContext struct {
	q silver.QuantifiedExp
}

func NewQuantifierContext(q silver.QuantifiedExp) *QuantifierContext {
	return &QuantifierContext{q: q}
}
func (*QuantifierContext) Is_ExpContext()            {}
func (x *QuantifierContext) Q() silver.QuantifiedExp { return x.q }
func (x *QuantifierContext) ProductPrefix() string   { return "QuantifierContext" }
func (x *QuantifierContext) ProductElements() []any  { return []any{x.q} }

// ActualFunctionRecorder is case class ActualFunctionRecorder(...) extends FunctionRecorder.
type ActualFunctionRecorder struct {
 sourceActualRecorder *sourceActualRecorderOwner
	data_                rt.Either[*FunctionData, rt.Tuple2[*silver.Predicate, []*Var]]
	locToSnaps           rt.Map[rt.Tuple2[silver.LocationAccess, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]]
	fappToSnaps          rt.Map[rt.Tuple2[*silver.FuncApp, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]]
	freshFvfsAndDomains  *InsertionOrderedSet[*SnapshotMapDefinition]
	freshPermMaps        *InsertionOrderedSet[*PermMapDefinition]
	freshFieldInvs       *InsertionOrderedSet[*InverseFunctions]
	freshConstrainedVars *InsertionOrderedSet[rt.Tuple2[*Var, Term]]
	freshConstraints     *InsertionOrderedSet[Term]
	freshSnapshots       *InsertionOrderedSet[Function]
	freshPathSymbols     *InsertionOrderedSet[Function]
	freshMacros          *InsertionOrderedSet[*MacroDecl]
	depth                int
	context_             []ExpContext
	toStringLazy         rt.Lazy[string]
}

// NewActualFunctionRecorder: the fields with Scala defaults are passed explicitly by the caller.
func NewActualFunctionRecorder(
	data_ rt.Either[*FunctionData, rt.Tuple2[*silver.Predicate, []*Var]],
	locToSnaps rt.Map[rt.Tuple2[silver.LocationAccess, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]],
	fappToSnaps rt.Map[rt.Tuple2[*silver.FuncApp, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]],
	freshFvfsAndDomains *InsertionOrderedSet[*SnapshotMapDefinition],
	freshPermMaps *InsertionOrderedSet[*PermMapDefinition],
	freshFieldInvs *InsertionOrderedSet[*InverseFunctions],
	freshConstrainedVars *InsertionOrderedSet[rt.Tuple2[*Var, Term]],
	freshConstraints *InsertionOrderedSet[Term],
	freshSnapshots *InsertionOrderedSet[Function],
	freshPathSymbols *InsertionOrderedSet[Function],
	freshMacros *InsertionOrderedSet[*MacroDecl],
	depth int,
	context_ []ExpContext) *ActualFunctionRecorder {
 if data_.IsLeft(){if data:=data_.LeftGet();data!=nil&&data.sourceFunctionPrefix!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source FunctionData native ActualFunctionRecorder constructor held"})}}
	return &ActualFunctionRecorder{
		data_:                data_,
		locToSnaps:           locToSnaps,
		fappToSnaps:          fappToSnaps,
		freshFvfsAndDomains:  freshFvfsAndDomains,
		freshPermMaps:        freshPermMaps,
		freshFieldInvs:       freshFieldInvs,
		freshConstrainedVars: freshConstrainedVars,
		freshConstraints:     freshConstraints,
		freshSnapshots:       freshSnapshots,
		freshPathSymbols:     freshPathSymbols,
		freshMacros:          freshMacros,
		depth:                depth,
		context_:             context_,
	}
}

func (*ActualFunctionRecorder) Is_FunctionRecorder() {}
func (*ActualFunctionRecorder) Is_Mergeable()        {}

func (*ActualFunctionRecorder) ProductPrefix() string { return "ActualFunctionRecorder" }
func (x *ActualFunctionRecorder) ProductElements() []any { x.requireOrdinaryActualRecorder();
	return []any{x.data_, x.locToSnaps, x.fappToSnaps, x.freshFvfsAndDomains, x.freshPermMaps, x.freshFieldInvs,
		x.freshConstrainedVars, x.freshConstraints, x.freshSnapshots, x.freshPathSymbols, x.freshMacros, x.depth, x.context_}
}

func (x *ActualFunctionRecorder) Data_() rt.Either[*FunctionData, rt.Tuple2[*silver.Predicate, []*Var]] { x.requireOrdinaryActualRecorder();
	return x.data_
}

func (x *ActualFunctionRecorder) LocToSnaps() rt.Map[rt.Tuple2[silver.LocationAccess, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]] { x.requireOrdinaryActualRecorder();
	return x.locToSnaps
}

func (x *ActualFunctionRecorder) FappToSnaps() rt.Map[rt.Tuple2[*silver.FuncApp, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]] { x.requireOrdinaryActualRecorder();
	return x.fappToSnaps
}
func (x *ActualFunctionRecorder) FreshFvfsAndDomains() *InsertionOrderedSet[*SnapshotMapDefinition] { x.requireOrdinaryActualRecorder();
	return x.freshFvfsAndDomains
}
func (x *ActualFunctionRecorder) FreshPermMaps() *InsertionOrderedSet[*PermMapDefinition] { x.requireOrdinaryActualRecorder();
	return x.freshPermMaps
}
func (x *ActualFunctionRecorder) FreshFieldInvs() *InsertionOrderedSet[*InverseFunctions] { x.requireOrdinaryActualRecorder();
	return x.freshFieldInvs
}
func (x *ActualFunctionRecorder) FreshConstrainedVars() *InsertionOrderedSet[rt.Tuple2[*Var, Term]] { x.requireOrdinaryActualRecorder();
	return x.freshConstrainedVars
}
func (x *ActualFunctionRecorder) FreshConstraints() *InsertionOrderedSet[Term] { x.requireOrdinaryActualRecorder();
	return x.freshConstraints
}
func (x *ActualFunctionRecorder) FreshSnapshots() *InsertionOrderedSet[Function] { x.requireOrdinaryActualRecorder();
	return x.freshSnapshots
}
func (x *ActualFunctionRecorder) FreshPathSymbols() *InsertionOrderedSet[Function] { x.requireOrdinaryActualRecorder();
	return x.freshPathSymbols
}
func (x *ActualFunctionRecorder) FreshMacros() *InsertionOrderedSet[*MacroDecl] { x.requireOrdinaryActualRecorder(); return x.freshMacros }
func (x *ActualFunctionRecorder) Depth() int                                    { x.requireOrdinaryActualRecorder(); return x.depth }
func (x *ActualFunctionRecorder) Context_() []ExpContext                        { x.requireOrdinaryActualRecorder(); return x.context_ }

// Copy builds a copy, recomputing nothing but passing the given field updates on top of the receiver's values.
func (x *ActualFunctionRecorder) Copy(set func(c *ActualFunctionRecorderFields)) *ActualFunctionRecorder { x.requireOrdinaryActualRecorder();
	c := ActualFunctionRecorderFields{
		data_:                x.data_,
		locToSnaps:           x.locToSnaps,
		fappToSnaps:          x.fappToSnaps,
		freshFvfsAndDomains:  x.freshFvfsAndDomains,
		freshPermMaps:        x.freshPermMaps,
		freshFieldInvs:       x.freshFieldInvs,
		freshConstrainedVars: x.freshConstrainedVars,
		freshConstraints:     x.freshConstraints,
		freshSnapshots:       x.freshSnapshots,
		freshPathSymbols:     x.freshPathSymbols,
		freshMacros:          x.freshMacros,
		depth:                x.depth,
		context_:             x.context_,
	}
	set(&c)
	return NewActualFunctionRecorder(c.data_, c.locToSnaps, c.fappToSnaps, c.freshFvfsAndDomains, c.freshPermMaps,
		c.freshFieldInvs, c.freshConstrainedVars, c.freshConstraints, c.freshSnapshots, c.freshPathSymbols,
		c.freshMacros, c.depth, c.context_)
}

type ActualFunctionRecorderFields struct {
	data_                rt.Either[*FunctionData, rt.Tuple2[*silver.Predicate, []*Var]]
	locToSnaps           rt.Map[rt.Tuple2[silver.LocationAccess, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]]
	fappToSnaps          rt.Map[rt.Tuple2[*silver.FuncApp, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]]
	freshFvfsAndDomains  *InsertionOrderedSet[*SnapshotMapDefinition]
	freshPermMaps        *InsertionOrderedSet[*PermMapDefinition]
	freshFieldInvs       *InsertionOrderedSet[*InverseFunctions]
	freshConstrainedVars *InsertionOrderedSet[rt.Tuple2[*Var, Term]]
	freshConstraints     *InsertionOrderedSet[Term]
	freshSnapshots       *InsertionOrderedSet[Function]
	freshPathSymbols     *InsertionOrderedSet[Function]
	freshMacros          *InsertionOrderedSet[*MacroDecl]
	depth                int
	context_             []ExpContext
}

/* Depth is intended to reflect how often a nested function application or unfolding expression
 * has been entered, where entered means, that a function application's precondition is consumed
 * or that an unfolded preciate's body is produced (and similar for applying a magic wand).
 * On depth 0, mappings from heap-dependent expressions to snapshots need to be recorded, but not
 * on higher levels, since expressions encountered do not (directly) occur in the function for
 * whose axiomatisation we currently record information.
 * On depths 0 and 1, newly declared symbols, e.g. summarising snapshot maps, need to be recorded
 * because both may occur in the snapshots to which heap-dependent expressions are mapped. Symbols
 * declared on higher depths, however cannot occur in these snapshots, and therefore don't need to
 * be recorded.
 *
 * Consider the following members:
 *
 *   function f()
 *     ...
 *   { ... unfolding P() in g() ... }
 *
 *   function g()
 *     ...
 *     requires ... unfolding Q() in h() ...
 *
 *   predicate P()
 *   { ... unfolding Q() in h() ... }
 *
 * When recording data for axiomatising f(), the production of P's body happens on depth 1, as
 * does the consumption of g's precondition, whereas the same happens for Q and g on depth 2.
 * A snapshot introduced by P/g may occur in any snapshot to which heap-dependent expressions
 * from f's body (or contract) are mapped.
 * However, any snapshot introduced by Q/h cannot occur in a snapshot that is used to axiomatise
 * f: for h, that is because these function applications are not part of f; for Q, that is because
 * snapshots introduced by unfolding Q can only occur in heap-dependent expressions from the
 * unfolding's in-clause, which, as argued before, are not part of f.
 */

func (x *ActualFunctionRecorder) Arguments() rt.Option[[]rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]] { x.requireOrdinaryActualRecorder();
	if x.data_.IsLeft() {
		fd := x.data_.LeftGet()
		return rt.Some(rt.Zip(fd.ArgumentsDuringFunctionVerification(), fd.ArgumentExpsDuringFunctionVerification()))
	}
	pair := x.data_.RightGet()
	out := make([]rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]], len(pair.F2))
	for i, a := range pair.F2 {
		out[i] = rt.T2(a, rt.None[silver.AbstractLocalVar]())
	}
	return rt.Some(out)
}

func (x *ActualFunctionRecorder) exprToSnap[E silver.Exp](recordings rt.Map[rt.Tuple2[E, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]]) rt.Map[rt.Tuple2[E, []ExpContext], Term] { x.requireOrdinaryActualRecorder();
	out := rt.EmptyMap[rt.Tuple2[E, []ExpContext], Term]()
	for _, e := range recordings.Entries() {
		out = out.Updated(e.F1, x.toTerm(e.F2, rt.None[Term]()))
	}
	return out
}

func (x *ActualFunctionRecorder) toTerm(snaps *InsertionOrderedSet[rt.Tuple2[[]Term, Term]], alternative rt.Option[Term]) Term { x.requireOrdinaryActualRecorder();
	rt.Assert(!snaps.IsEmpty(), nil)
	elems := snaps.Iterator()
	if snaps.Size() == 1 {
		if alt, ok := alternative.Unpack(); ok {
			return IteObj.Apply(rt.T3(AndObj.Apply2(rt.SetOf(elems[0].F1...).ToSeq()), elems[0].F2, alt))
		}
		return elems[0].F2
	}
	if len(elems[0].F1) == 0 {
		return elems[0].F2
	}
	firstBranch := elems[0].F1[0]

	// snaps.groupBy(sn => if .. .head == firstBranch 1 else if == Not(firstBranch) 2 else 3)
	var group1, group2, group3 *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]
	group1 = InsertionOrderedSetObj_Empty[rt.Tuple2[[]Term, Term]]()
	group2 = InsertionOrderedSetObj_Empty[rt.Tuple2[[]Term, Term]]()
	group3 = InsertionOrderedSetObj_Empty[rt.Tuple2[[]Term, Term]]()
	has3 := false
	for _, sn := range elems {
		if len(sn.F1) != 0 && rt.Equal(sn.F1[0], firstBranch) {
			group1 = group1.Incl(sn)
		} else if len(sn.F1) != 0 && rt.Equal(sn.F1[0], NotObj.Apply(firstBranch)) {
			group2 = group2.Incl(sn)
		} else {
			group3 = group3.Incl(sn)
			has3 = true
		}
	}

	dropFirst := func(part *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]) *InsertionOrderedSet[rt.Tuple2[[]Term, Term]] {
		out := InsertionOrderedSetObj_Empty[rt.Tuple2[[]Term, Term]]()
		for _, sn := range part.Iterator() {
			out = out.Incl(rt.T2[[]Term, Term](rt.Tail(sn.F1), sn.F2))
		}
		return out
	}

	newAlt := alternative
	if has3 {
		newAlt = rt.Some(x.toTerm(group3, alternative))
	}
	if !group1.IsEmpty() && !group2.IsEmpty() {
		left := x.toTerm(dropFirst(group1), newAlt)
		right := x.toTerm(dropFirst(group2), newAlt)
		return IteObj.Apply(rt.T3(firstBranch, left, right))
	}
	if !group1.IsEmpty() {
		if actAlt, ok := newAlt.Unpack(); ok {
			return IteObj.Apply(rt.T3(firstBranch, x.toTerm(dropFirst(group1), newAlt), actAlt))
		}
		return x.toTerm(dropFirst(group1), newAlt)
	}
	if actAlt, ok := newAlt.Unpack(); ok {
		return IteObj.Apply(rt.T3(NotObj.Apply(firstBranch), x.toTerm(dropFirst(group2), newAlt), actAlt))
	}
	return x.toTerm(dropFirst(group2), newAlt)
}

func (x *ActualFunctionRecorder) LocToSnap() rt.Map[rt.Tuple2[silver.LocationAccess, []ExpContext], Term] { x.requireOrdinaryActualRecorder();
	return x.exprToSnap(x.locToSnaps)
}

func (x *ActualFunctionRecorder) FappToSnap() rt.Map[rt.Tuple2[*silver.FuncApp, []ExpContext], Term] { x.requireOrdinaryActualRecorder();
	return x.exprToSnap(x.fappToSnaps)
}

func (x *ActualFunctionRecorder) recordExpressionSnapshot[E silver.Exp](
	loc E,
	guards []Term,
	snap Term,
	recordings rt.Map[rt.Tuple2[E, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]],
) rt.Option[rt.Map[rt.Tuple2[E, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]]] { x.requireOrdinaryActualRecorder();
	if x.depth == 0 {
		key := rt.T2(loc, x.context_)
		guardsToSnaps := recordings.GetOrElse(key, func() *InsertionOrderedSet[rt.Tuple2[[]Term, Term]] {
			return InsertionOrderedSetObj_Apply[rt.Tuple2[[]Term, Term]]()
		}).Incl(rt.T2(guards, snap))

		return rt.Some(recordings.Updated(key, guardsToSnaps))
	}
	return rt.None[rt.Map[rt.Tuple2[E, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]]]()
}

func (x *ActualFunctionRecorder) RecordSnapshot(loc silver.LocationAccess, guards []Term, snap Term) FunctionRecorder { x.requireOrdinaryActualRecorder();
	updatedLocToSnaps, ok := x.recordExpressionSnapshot(loc, guards, snap, x.locToSnaps).Unpack()
	if !ok {
		return x
	}
	return x.Copy(func(c *ActualFunctionRecorderFields) { c.locToSnaps = updatedLocToSnaps })
}

func (x *ActualFunctionRecorder) RecordSnapshot2(fapp *silver.FuncApp, guards []Term, snap Term) FunctionRecorder { x.requireOrdinaryActualRecorder();
	updatedFAppToSnaps, ok := x.recordExpressionSnapshot(fapp, guards, snap, x.fappToSnaps).Unpack()
	if !ok {
		return x
	}
	return x.Copy(func(c *ActualFunctionRecorderFields) { c.fappToSnaps = updatedFAppToSnaps })
}

func (x *ActualFunctionRecorder) RecordFvfAndDomain(fvfDef *SnapshotMapDefinition) FunctionRecorder { x.requireOrdinaryActualRecorder();
	if x.depth <= 2 {
		return x.Copy(func(c *ActualFunctionRecorderFields) {
			c.freshFvfsAndDomains = x.freshFvfsAndDomains.Incl(fvfDef)
		})
	}
	return x
}

func (x *ActualFunctionRecorder) RecordPermMap(pmDef *PermMapDefinition) FunctionRecorder { x.requireOrdinaryActualRecorder();
	if x.depth <= 2 {
		return x.Copy(func(c *ActualFunctionRecorderFields) { c.freshPermMaps = x.freshPermMaps.Incl(pmDef) })
	}
	return x
}

func (x *ActualFunctionRecorder) RecordFieldInv(inv *InverseFunctions) FunctionRecorder { x.requireOrdinaryActualRecorder();
	if x.depth <= 2 {
		return x.Copy(func(c *ActualFunctionRecorderFields) { c.freshFieldInvs = x.freshFieldInvs.Incl(inv) })
	}
	return x
}

func (x *ActualFunctionRecorder) RecordConstrainedVar(arp *Var, constraint Term) FunctionRecorder { x.requireOrdinaryActualRecorder();
	if x.depth <= 2 {
		return x.Copy(func(c *ActualFunctionRecorderFields) {
			c.freshConstrainedVars = x.freshConstrainedVars.Incl(rt.T2[*Var, Term](arp, constraint))
		})
	}
	return x
}

func (x *ActualFunctionRecorder) RecordConstraint(constraint Term) FunctionRecorder { x.requireOrdinaryActualRecorder();
	if x.depth <= 2 {
		return x.Copy(func(c *ActualFunctionRecorderFields) { c.freshConstraints = x.freshConstraints.Incl(constraint) })
	}
	return x
}

func (x *ActualFunctionRecorder) RecordFreshSnapshot(snap Function) FunctionRecorder { x.requireOrdinaryActualRecorder();
	if x.depth <= 3 {
		return x.Copy(func(c *ActualFunctionRecorderFields) { c.freshSnapshots = x.freshSnapshots.Incl(snap) })
	}
	return x
}

func (x *ActualFunctionRecorder) RecordPathSymbol(symbol Function) FunctionRecorder { x.requireOrdinaryActualRecorder();
	if x.depth <= 2 {
		return x.Copy(func(c *ActualFunctionRecorderFields) { c.freshPathSymbols = x.freshPathSymbols.Incl(symbol) })
	}
	return x
}

func (x *ActualFunctionRecorder) RecordFreshMacro(decl *MacroDecl) FunctionRecorder { x.requireOrdinaryActualRecorder();
	if x.depth <= 1 {
		return x.Copy(func(c *ActualFunctionRecorderFields) { c.freshMacros = x.freshMacros.Incl(decl) })
	}
	return x
}

func (x *ActualFunctionRecorder) ChangeDepthBy(delta int) FunctionRecorder { x.requireOrdinaryActualRecorder();
	return x.Copy(func(c *ActualFunctionRecorderFields) { c.depth = x.depth + delta })
}

func (x *ActualFunctionRecorder) EnterLet(l *silver.Let) FunctionRecorder { x.requireOrdinaryActualRecorder();
	return x.Copy(func(c *ActualFunctionRecorderFields) { c.context_ = rt.Append[ExpContext](x.context_, NewLetContext(l)) })
}

func (x *ActualFunctionRecorder) LeaveLet(l *silver.Let) FunctionRecorder { x.requireOrdinaryActualRecorder();
	rt.Assert(len(x.context_) != 0 && func() bool {
		lc, ok := x.context_[len(x.context_)-1].(*LetContext)
		return ok && rt.Equal(lc.L(), l)
	}(), nil)
	return x.Copy(func(c *ActualFunctionRecorderFields) { c.context_ = rt.Init(x.context_) })
}

func (x *ActualFunctionRecorder) EnterQuantifiedExp(q silver.QuantifiedExp) FunctionRecorder { x.requireOrdinaryActualRecorder();
	return x.Copy(func(c *ActualFunctionRecorderFields) { c.context_ = rt.Append[ExpContext](x.context_, NewQuantifierContext(q)) })
}

func (x *ActualFunctionRecorder) LeaveQuantifiedExp(q silver.QuantifiedExp) FunctionRecorder { x.requireOrdinaryActualRecorder();
	rt.Assert(len(x.context_) != 0 && func() bool {
		qc, ok := x.context_[len(x.context_)-1].(*QuantifierContext)
		return ok && rt.Equal(qc.Q(), q)
	}(), nil)
	return x.Copy(func(c *ActualFunctionRecorderFields) { c.context_ = rt.Init(x.context_) })
}

func (x *ActualFunctionRecorder) Merge(other FunctionRecorder) FunctionRecorder { x.requireOrdinaryActualRecorder();
	if x.depth > 1 {
		return x
	}

	o, ok := other.(*ActualFunctionRecorder)
	rt.Assert(ok, nil)

	lts := x.locToSnaps
	fts := x.fappToSnaps

	if x.depth == 0 {
		for _, kv := range o.locToSnaps.Entries() {
			guardsToSnaps1 := InsertionOrderedSetObj_Empty[rt.Tuple2[[]Term, Term]]()
			if prev, ok := lts.Lookup(kv.F1); ok {
				guardsToSnaps1 = prev
			}
			for _, g := range kv.F2.Iterator() {
				guardsToSnaps1 = guardsToSnaps1.Incl(g)
			}
			lts = lts.Updated(kv.F1, guardsToSnaps1)
		}

		for _, kv := range o.fappToSnaps.Entries() {
			guardsToSnaps1 := InsertionOrderedSetObj_Empty[rt.Tuple2[[]Term, Term]]()
			if prev, ok := fts.Lookup(kv.F1); ok {
				guardsToSnaps1 = prev
			}
			for _, g := range kv.F2.Iterator() {
				guardsToSnaps1 = guardsToSnaps1.Incl(g)
			}
			fts = fts.Updated(kv.F1, guardsToSnaps1)
		}
	}

	return x.Copy(func(c *ActualFunctionRecorderFields) {
		c.locToSnaps = lts
		c.fappToSnaps = fts
		c.freshFvfsAndDomains = insertionOrderedSetPlusPlus(x.freshFvfsAndDomains, o.freshFvfsAndDomains)
		c.freshPermMaps = insertionOrderedSetPlusPlus(x.freshPermMaps, o.freshPermMaps)
		c.freshFieldInvs = insertionOrderedSetPlusPlus(x.freshFieldInvs, o.freshFieldInvs)
		c.freshConstrainedVars = insertionOrderedSetPlusPlus(x.freshConstrainedVars, o.freshConstrainedVars)
		c.freshConstraints = insertionOrderedSetPlusPlus(x.freshConstraints, o.freshConstraints)
		c.freshSnapshots = insertionOrderedSetPlusPlus(x.freshSnapshots, o.freshSnapshots)
		c.freshPathSymbols = insertionOrderedSetPlusPlus(x.freshPathSymbols, o.freshPathSymbols)
		c.freshMacros = insertionOrderedSetPlusPlus(x.freshMacros, o.freshMacros)
	})
}

// insertionOrderedSetPlusPlus is Scala's InsertionOrderedSet ++ InsertionOrderedSet.
func insertionOrderedSetPlusPlus[E any](a, b *InsertionOrderedSet[E]) *InsertionOrderedSet[E] {
	out := a
	for _, e := range b.Iterator() {
		out = out.Incl(e)
	}
	return out
}

// functionRecorderStripMargin is Scala's StringOps.stripMargin.
func functionRecorderStripMargin(s string) string {
	lines := strings.SplitAfter(s, "\n")
	for i, line := range lines {
		stripped := strings.TrimLeftFunc(line, func(r rune) bool { return r <= ' ' })
		if strings.HasPrefix(stripped, "|") {
			lines[i] = stripped[1:]
		}
	}
	return strings.Join(lines, "")
}

// String is the lazy val toString.
func (x *ActualFunctionRecorder) String() string { x.requireOrdinaryActualRecorder();
	return x.toStringLazy.Get(func() string {
		var ltsStrs []string
		for _, kv := range x.locToSnaps.Entries() {
			ltsStrs = append(ltsStrs, fmt.Sprintf("%s  |==>  %s", rt.Str(kv.F1), rt.Str(kv.F2)))
		}
		var ftsStrs []string
		for _, kv := range x.FappToSnap().Entries() {
			ftsStrs = append(ftsStrs, fmt.Sprintf("%s  |==>  %s", rt.Str(kv.F1), rt.Str(kv.F2)))
		}
		return functionRecorderStripMargin("SnapshotRecorder(\n" +
			"        |  locToSnaps:\n" +
			"        |    " + strings.Join(ltsStrs, "\n    ") + "\n" +
			"        |  fappToSnap:\n" +
			"        |    " + strings.Join(ftsStrs, "\n    ") + "\n" +
			"        |  ...\n" +
			"        |)\n" +
			"     ")
	})
}

// NoopFunctionRecorderT is case object NoopFunctionRecorder extends FunctionRecorder.
type NoopFunctionRecorderT struct{ _ byte;sourceNoop *sourceNoopRecorderOwner;sourceNativeAccess bool }

var NoopFunctionRecorder = &NoopFunctionRecorderT{}

func (*NoopFunctionRecorderT) Is_FunctionRecorder() {}
func (*NoopFunctionRecorderT) Is_Mergeable()        {}

func (*NoopFunctionRecorderT) ProductPrefix() string  { return "NoopFunctionRecorder" }
func (x *NoopFunctionRecorderT) ProductElements() []any { x.requireOrdinaryNoopRecorder();return []any{} }

func (x *NoopFunctionRecorderT) Arguments() rt.Option[[]rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]] {
    x.requireOrdinaryNoopRecorder()
	return rt.None[[]rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]]()
}
func (x *NoopFunctionRecorderT) FappToSnaps() rt.Map[rt.Tuple2[*silver.FuncApp, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]] {
    x.requireOrdinaryNoopRecorder()
	return rt.EmptyMap[rt.Tuple2[*silver.FuncApp, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]]()
}
func (x *NoopFunctionRecorderT) FappToSnap() rt.Map[rt.Tuple2[*silver.FuncApp, []ExpContext], Term] {
    x.requireOrdinaryNoopRecorder()
	return rt.EmptyMap[rt.Tuple2[*silver.FuncApp, []ExpContext], Term]()
}
func (x *NoopFunctionRecorderT) LocToSnaps() rt.Map[rt.Tuple2[silver.LocationAccess, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]] {
    x.requireOrdinaryNoopRecorder()
	return rt.EmptyMap[rt.Tuple2[silver.LocationAccess, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]]()
}
func (x *NoopFunctionRecorderT) LocToSnap() rt.Map[rt.Tuple2[silver.LocationAccess, []ExpContext], Term] {
    x.requireOrdinaryNoopRecorder()
	return rt.EmptyMap[rt.Tuple2[silver.LocationAccess, []ExpContext], Term]()
}
func (x *NoopFunctionRecorderT) FreshFvfsAndDomains() *InsertionOrderedSet[*SnapshotMapDefinition] {
    x.requireOrdinaryNoopRecorder()
	return InsertionOrderedSetObj_Empty[*SnapshotMapDefinition]()
}
func (x *NoopFunctionRecorderT) FreshPermMaps() *InsertionOrderedSet[*PermMapDefinition] {
    x.requireOrdinaryNoopRecorder()
	return InsertionOrderedSetObj_Empty[*PermMapDefinition]()
}
func (x *NoopFunctionRecorderT) FreshFieldInvs() *InsertionOrderedSet[*InverseFunctions] {
    x.requireOrdinaryNoopRecorder()
	return InsertionOrderedSetObj_Empty[*InverseFunctions]()
}
func (x *NoopFunctionRecorderT) FreshConstrainedVars() *InsertionOrderedSet[rt.Tuple2[*Var, Term]] {
    x.requireOrdinaryNoopRecorder()
	return InsertionOrderedSetObj_Empty[rt.Tuple2[*Var, Term]]()
}
func (x *NoopFunctionRecorderT) FreshConstraints() *InsertionOrderedSet[Term] {
    x.requireOrdinaryNoopRecorder()
	return InsertionOrderedSetObj_Empty[Term]()
}
func (x *NoopFunctionRecorderT) FreshSnapshots() *InsertionOrderedSet[Function] {
    x.requireOrdinaryNoopRecorder()
	return InsertionOrderedSetObj_Empty[Function]()
}
func (x *NoopFunctionRecorderT) FreshPathSymbols() *InsertionOrderedSet[Function] {
    x.requireOrdinaryNoopRecorder()
	return InsertionOrderedSetObj_Empty[Function]()
}
func (x *NoopFunctionRecorderT) FreshMacros() *InsertionOrderedSet[*MacroDecl] {
    x.requireOrdinaryNoopRecorder()
	return InsertionOrderedSetObj_Empty[*MacroDecl]()
}
func (x *NoopFunctionRecorderT) Depth() int { x.requireNoopRecorderIdentity();return 0 }

func (x *NoopFunctionRecorderT) Merge(other FunctionRecorder) FunctionRecorder {
    x.requireNoopRecorderIdentity();if x.sourceNoop!=nil{if other!=x{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source NoopFunctionRecorder merge assertion held"})};return x}
	rt.Assert(rt.Equal(other, x), nil)
	return x
}

func (x *NoopFunctionRecorderT) RecordSnapshot(loc silver.LocationAccess, guards []Term, snap Term) FunctionRecorder { x.requireNoopRecorderIdentity();
	return x
}
func (x *NoopFunctionRecorderT) RecordFvfAndDomain(fvfDef *SnapshotMapDefinition) FunctionRecorder { x.requireNoopRecorderIdentity();
	return x
}
func (x *NoopFunctionRecorderT) RecordPermMap(pmDef *PermMapDefinition) FunctionRecorder { x.requireNoopRecorderIdentity(); return x }
func (x *NoopFunctionRecorderT) RecordFieldInv(inv *InverseFunctions) FunctionRecorder { x.requireNoopRecorderIdentity();
	return x
}
func (x *NoopFunctionRecorderT) RecordSnapshot2(fapp *silver.FuncApp, guards []Term, snap Term) FunctionRecorder { x.requireNoopRecorderIdentity();
	return x
}
func (x *NoopFunctionRecorderT) RecordConstrainedVar(arp *Var, constraint Term) FunctionRecorder { x.requireNoopRecorderIdentity();
	return x
}
func (x *NoopFunctionRecorderT) RecordConstraint(constraint Term) FunctionRecorder  { x.requireNoopRecorderIdentity(); return x }
func (x *NoopFunctionRecorderT) RecordFreshSnapshot(snap Function) FunctionRecorder { x.requireNoopRecorderIdentity(); return x }
func (x *NoopFunctionRecorderT) RecordPathSymbol(symbol Function) FunctionRecorder  { x.requireNoopRecorderIdentity(); return x }
func (x *NoopFunctionRecorderT) RecordFreshMacro(decl *MacroDecl) FunctionRecorder  { x.requireNoopRecorderIdentity(); return x }
func (x *NoopFunctionRecorderT) ChangeDepthBy(delta int) FunctionRecorder           { x.requireNoopRecorderIdentity(); return x }
func (x *NoopFunctionRecorderT) EnterLet(l *silver.Let) FunctionRecorder            { x.requireNoopRecorderIdentity(); return x }
func (x *NoopFunctionRecorderT) LeaveLet(l *silver.Let) FunctionRecorder            { x.requireNoopRecorderIdentity(); return x }
func (x *NoopFunctionRecorderT) EnterQuantifiedExp(q silver.QuantifiedExp) FunctionRecorder { x.requireNoopRecorderIdentity();
	return x
}
func (x *NoopFunctionRecorderT) LeaveQuantifiedExp(q silver.QuantifiedExp) FunctionRecorder { x.requireNoopRecorderIdentity();
	return x
}
