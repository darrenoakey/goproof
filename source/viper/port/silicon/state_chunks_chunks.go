// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/state/chunks/Chunks.scala

package silicon

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// ChunkIdentifierT: object ChunkIdentifier
type ChunkIdentifierT struct{ _ byte }

var ChunkIdentifier = &ChunkIdentifierT{}

// Apply: def apply(from: ast.Resource, program: ast.Program): ChunkIdentifer
func (*ChunkIdentifierT) Apply(from silver.Resource, program *silver.Program) ChunkIdentifer {
	switch r := from.(type) {
	case *silver.Field:
		return NewBasicChunkIdentifier(r.Name())
	case *silver.Predicate:
		return NewBasicChunkIdentifier(r.Name())
	case *silver.MagicWand:
		return MagicWandIdentifierObj.Apply(r, program)
	}
	panic(rt.NewMatchError(from))
}

// BasicChunkIdentifier: case class BasicChunkIdentifier(name: String) extends ChunkIdentifer
type BasicChunkIdentifier struct {
	name string
}

func NewBasicChunkIdentifier(name string) *BasicChunkIdentifier {
	return &BasicChunkIdentifier{name: name}
}

func (x *BasicChunkIdentifier) Name() string           { return x.name }
func (*BasicChunkIdentifier) Is_ChunkIdentifer()       {}
func (x *BasicChunkIdentifier) String() string         { return x.name }
func (*BasicChunkIdentifier) ProductPrefix() string    { return "BasicChunkIdentifier" }
func (x *BasicChunkIdentifier) ProductElements() []any { return []any{x.name} }

// BasicChunkObjT: object BasicChunk
type BasicChunkObjT struct{ _ byte }

var BasicChunkObj = &BasicChunkObjT{}

// Apply: private[chunks] def apply(resourceID, id, args, argsExp, snap, snapExp, perm, permExp, tag): BasicChunk
func (*BasicChunkObjT) Apply(resourceID BaseID, id *BasicChunkIdentifier, args []Term, argsExp rt.Option[[]silver.Exp], snap Term, snapExp rt.Option[silver.Exp], perm Term, permExp rt.Option[silver.Exp], tag rt.Option[int]) *BasicChunk {
	return NewBasicChunk(resourceID, id, args, argsExp, snap, snapExp, perm, permExp, tag)
}

// BasicChunk: case class BasicChunk private[chunks] (...) extends NonQuantifiedChunk
type BasicChunk struct {
	resourceID BaseID
	id         *BasicChunkIdentifier
	args       []Term
	argsExp    rt.Option[[]silver.Exp]
	snap       Term
	snapExp    rt.Option[silver.Exp]
	perm       Term
	permExp    rt.Option[silver.Exp]
	tag        rt.Option[int]
	toString   rt.Lazy[string]
}

func NewBasicChunk(resourceID BaseID, id *BasicChunkIdentifier, args []Term, argsExp rt.Option[[]silver.Exp], snap Term, snapExp rt.Option[silver.Exp], perm Term, permExp rt.Option[silver.Exp], tag rt.Option[int]) *BasicChunk {
	rt.Require(rt.Equal(perm.Sort(), Perm), func() string {
		return fmt.Sprintf("Permissions %s must be of sort Perm, but found %s", rt.Str(perm), rt.Str(perm.Sort()))
	})
	switch resourceID.(type) {
	case *FieldIDT:
		rt.Require(!rt.Equal(snap.Sort(), Snap), func() string {
			return fmt.Sprintf("A field chunk's value (%s) is not expected to be of sort Snap", rt.Str(snap))
		})
	case *PredicateIDT:
		rt.Require(rt.Equal(snap.Sort(), Snap), func() string {
			return fmt.Sprintf("A predicate chunk's snapshot (%s) is expected to be of sort Snap, but found %s", rt.Str(snap), rt.Str(snap.Sort()))
		})
	default:
		panic(rt.NewMatchError(resourceID))
	}
	return &BasicChunk{resourceID: resourceID, id: id, args: args, argsExp: argsExp, snap: snap, snapExp: snapExp, perm: perm, permExp: permExp, tag: tag}
}

func (x *BasicChunk) ResourceID() ResourceID           { return x.resourceID }
func (x *BasicChunk) Id() ChunkIdentifer               { return x.id }
func (x *BasicChunk) Args() []Term                     { return x.args }
func (x *BasicChunk) ArgsExp() rt.Option[[]silver.Exp] { return x.argsExp }
func (x *BasicChunk) Snap() Term                       { return x.snap }
func (x *BasicChunk) SnapExp() rt.Option[silver.Exp]   { return x.snapExp }
func (x *BasicChunk) Perm() Term                       { return x.perm }
func (x *BasicChunk) PermExp() rt.Option[silver.Exp]   { return x.permExp }
func (x *BasicChunk) Tag() rt.Option[int]              { return x.tag }
func (*BasicChunk) Is_Chunk()                          {}
func (*BasicChunk) Is_GeneralChunk()                   {}
func (*BasicChunk) Is_NonQuantifiedChunk()             {}

// ApplyCondition: override protected[chunks] def applyCondition(newCond, newCondExp): BasicChunk
func (x *BasicChunk) ApplyCondition(newCond Term, newCondExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(IteObj.Apply(rt.Tuple3[Term, Term, Term]{F1: newCond, F2: x.perm, F3: NoPerm}),
		newCondExp.Map(func(nce silver.Exp) silver.Exp {
			return silver.NewCondExp(nce, x.permExp.Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// PermMinus: override protected[chunks] def permMinus(newPerm, newPermExp): BasicChunk
func (x *BasicChunk) PermMinus(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(PermMinusObj.Apply(rt.Tuple2[Term, Term]{F1: x.perm, F2: newPerm}),
		newPermExp.Map(func(npe silver.Exp) silver.Exp {
			return silver.NewPermSub(x.permExp.Get(), npe, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// PermPlus: override protected[chunks] def permPlus(newPerm, newPermExp): BasicChunk
func (x *BasicChunk) PermPlus(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(PermPlusObj.Apply(rt.Tuple2[Term, Term]{F1: x.perm, F2: newPerm}),
		newPermExp.Map(func(npe silver.Exp) silver.Exp {
			return silver.NewPermAdd(x.permExp.Get(), npe, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// PermScale: override protected[chunks] def permScale(newPerm, newPermExp)
func (x *BasicChunk) PermScale(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(PermTimesObj.Apply(rt.Tuple2[Term, Term]{F1: x.perm, F2: newPerm}),
		x.permExp.Map(func(pe silver.Exp) silver.Exp {
			return silver.NewPermMul(pe, newPermExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// WithPerm: override protected[chunks] def withPerm(newPerm, newPermExp): BasicChunk
func (x *BasicChunk) WithPerm(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return BasicChunkObj.Apply(x.resourceID, x.id, x.args, x.argsExp, x.snap, x.snapExp, newPerm, newPermExp, x.tag)
}

// WithSnap: override protected[chunks] def withSnap(newSnap, newSnapExp): BasicChunk
func (x *BasicChunk) WithSnap(newSnap Term, newSnapExp rt.Option[silver.Exp]) NonQuantifiedChunk {
	return BasicChunkObj.Apply(x.resourceID, x.id, x.args, x.argsExp, newSnap, newSnapExp, x.perm, x.permExp, x.tag)
}

// String: override lazy val toString
func (x *BasicChunk) String() string { return x.toString.Get(x.computeToString) }

func (x *BasicChunk) computeToString() string {
	switch x.resourceID.(type) {
	case *FieldIDT:
		return fmt.Sprintf("%s.%s -> %s # %s", rt.Str(rt.Head(x.args)), rt.Str(x.id), rt.Str(x.snap), rt.Str(x.perm))
	case *PredicateIDT:
		return fmt.Sprintf("%s(%s; %s) # %s", rt.Str(x.id), rt.Str(x.snap), joinTermStrings(x.args, ","), rt.Str(x.perm))
	}
	panic(rt.NewMatchError(x.resourceID))
}

func joinTermStrings(ts []Term, sep string) string {
	parts := make([]string, 0, len(ts))
	for _, t := range ts {
		parts = append(parts, rt.Str(t))
	}
	return strings.Join(parts, sep)
}

// Substitute: override protected[chunks] def substitute(terms): BasicChunk
func (x *BasicChunk) Substitute(terms rt.Map[Term, Term]) Chunk {
	args := make([]Term, 0, len(x.args))
	for _, a := range x.args {
		args = append(args, a.Replace3(terms))
	}
	return NewBasicChunk(x.resourceID, x.id, args, x.argsExp, x.snap.Replace3(terms), x.snapExp, x.perm.Replace3(terms), x.permExp, x.tag)
}

// ProductPrefix / ProductElements of the case class.
func (*BasicChunk) ProductPrefix() string { return "BasicChunk" }
func (x *BasicChunk) ProductElements() []any {
	return []any{x.resourceID, x.id, x.args, x.argsExp, x.snap, x.snapExp, x.perm, x.permExp, x.tag}
}

// QuantifiedBasicChunk: sealed trait QuantifiedBasicChunk extends QuantifiedChunk
//
// applyCondition, permMinus, permPlus and withSnapshotMap, which Scala refines to QuantifiedBasicChunk, keep the result
// type of their root declaration; callers cast.
type QuantifiedBasicChunk interface {
	QuantifiedChunk
	Is_QuantifiedBasicChunk()
	SingletonArguments() rt.Option[[]Term]
	SingletonArgumentExps() rt.Option[[]silver.Exp]
	Hints() []Term
}

// QuantifiedFieldChunkObjT: object QuantifiedFieldChunk
type QuantifiedFieldChunkObjT struct{ _ byte }

var QuantifiedFieldChunkObj = &QuantifiedFieldChunkObjT{}

// Apply: private[chunks] def apply(id, fvf, orgCondition, condition, conditionExp, permValue, permValueExp, invs, singletonRcvr, singletonRcvrExp, tag, hints = Nil): QuantifiedFieldChunk
func (*QuantifiedFieldChunkObjT) Apply(id *BasicChunkIdentifier, fvf Term, orgCondition Term, condition Term, conditionExp rt.Option[silver.Exp], permValue Term, permValueExp rt.Option[silver.Exp], invs []*InverseFunctions, singletonRcvr rt.Option[Term], singletonRcvrExp rt.Option[silver.Exp], tag rt.Option[int], hints []Term) *QuantifiedFieldChunk {
	return NewQuantifiedFieldChunk(id, fvf, orgCondition, condition, conditionExp, permValue, permValueExp, invs, singletonRcvr, singletonRcvrExp, tag, hints)
}

// QuantifiedFieldChunk: case class QuantifiedFieldChunk protected[chunks] (...) extends QuantifiedBasicChunk
//
// TODO: Instead of using the singletonRcvr to differentiate between QP chunks that
// provide permissions to a single location and those providing permissions
// to potentially multiple locations, consider using regular, non-quantified
// chunks instead.
type QuantifiedFieldChunk struct {
	id                *BasicChunkIdentifier
	fvf               Term
	orgCondition      Term
	condition         Term
	conditionExp      rt.Option[silver.Exp]
	permValue         Term
	permValueExp      rt.Option[silver.Exp]
	invs              []*InverseFunctions
	singletonRcvr     rt.Option[Term]
	singletonRcvrExp  rt.Option[silver.Exp]
	tag               rt.Option[int]
	hints             []Term
	perm              Term
	permExp           rt.Option[silver.Exp]
	quantifiedVarExps rt.Option[[]*silver.LocalVarDecl]
	toString          rt.Lazy[string]
}

func NewQuantifiedFieldChunk(id *BasicChunkIdentifier, fvf Term, orgCondition Term, condition Term, conditionExp rt.Option[silver.Exp], permValue Term, permValueExp rt.Option[silver.Exp], invs []*InverseFunctions, singletonRcvr rt.Option[Term], singletonRcvrExp rt.Option[silver.Exp], tag rt.Option[int], hints []Term) *QuantifiedFieldChunk {
	rt.Require(func() bool { _, ok := fvf.Sort().(*FieldValueFunction); return ok }(), func() string {
		return fmt.Sprintf("Quantified chunk values must be of sort FieldValueFunction, but found value %s of sort %s", rt.Str(fvf), rt.Str(fvf.Sort()))
	})
	rt.Require(rt.Equal(permValue.Sort(), Perm), func() string {
		return fmt.Sprintf("Permissions %s must be of sort Perm, but found %s", rt.Str(permValue), rt.Str(permValue.Sort()))
	})
	x := &QuantifiedFieldChunk{id: id, fvf: fvf, orgCondition: orgCondition, condition: condition, conditionExp: conditionExp,
		permValue: permValue, permValueExp: permValueExp, invs: invs, singletonRcvr: singletonRcvr, singletonRcvrExp: singletonRcvrExp, tag: tag, hints: hints}
	x.perm = IteObj.Apply(rt.Tuple3[Term, Term, Term]{F1: condition, F2: permValue, F3: NoPerm})
	x.permExp = conditionExp.Map(func(c silver.Exp) silver.Exp {
		return silver.NewCondExp(c, permValueExp.Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	})
	if VerifierObj.Config().EnableDebugging().Apply() {
		x.quantifiedVarExps = rt.Some([]*silver.LocalVarDecl{silver.NewLocalVarDecl(Predef.Qr().Id().Name(), silver.Ref, silver.NoPosition, silver.NoInfo, silver.NoTrafos)})
	} else {
		x.quantifiedVarExps = rt.None[[]*silver.LocalVarDecl]()
	}
	return x
}

func (*QuantifiedFieldChunk) Is_Chunk()                {}
func (*QuantifiedFieldChunk) Is_GeneralChunk()         {}
func (*QuantifiedFieldChunk) Is_QuantifiedChunk()      {}
func (*QuantifiedFieldChunk) Is_QuantifiedBasicChunk() {}

func (x *QuantifiedFieldChunk) Id() ChunkIdentifer                      { return x.id }
func (x *QuantifiedFieldChunk) Fvf() Term                               { return x.fvf }
func (x *QuantifiedFieldChunk) OrgCondition() Term                      { return x.orgCondition }
func (x *QuantifiedFieldChunk) Condition() Term                         { return x.condition }
func (x *QuantifiedFieldChunk) ConditionExp() rt.Option[silver.Exp]     { return x.conditionExp }
func (x *QuantifiedFieldChunk) PermValue() Term                         { return x.permValue }
func (x *QuantifiedFieldChunk) PermValueExp() rt.Option[silver.Exp]     { return x.permValueExp }
func (x *QuantifiedFieldChunk) Invs() []*InverseFunctions               { return x.invs }
func (x *QuantifiedFieldChunk) SingletonRcvr() rt.Option[Term]          { return x.singletonRcvr }
func (x *QuantifiedFieldChunk) SingletonRcvrExp() rt.Option[silver.Exp] { return x.singletonRcvrExp }
func (x *QuantifiedFieldChunk) Tag() rt.Option[int]                     { return x.tag }
func (x *QuantifiedFieldChunk) Hints() []Term                           { return x.hints }
func (x *QuantifiedFieldChunk) ResourceID() ResourceID                  { return FieldID }
func (x *QuantifiedFieldChunk) QuantifiedVars() []*Var                  { return []*Var{Predef.Qr()} }
func (x *QuantifiedFieldChunk) Perm() Term                              { return x.perm }
func (x *QuantifiedFieldChunk) PermExp() rt.Option[silver.Exp]          { return x.permExp }
func (x *QuantifiedFieldChunk) QuantifiedVarExps() rt.Option[[]*silver.LocalVarDecl] {
	return x.quantifiedVarExps
}
func (x *QuantifiedFieldChunk) SnapshotMap() Term { return x.fvf }

// SingletonArguments: override def singletonArguments = singletonRcvr.map(Seq(_))
func (x *QuantifiedFieldChunk) SingletonArguments() rt.Option[[]Term] {
	return x.singletonRcvr.Map(func(t Term) []Term { return []Term{t} })
}

// SingletonArgumentExps: override def singletonArgumentExps = singletonRcvrExp.map(Seq(_))
func (x *QuantifiedFieldChunk) SingletonArgumentExps() rt.Option[[]silver.Exp] {
	return x.singletonRcvrExp.Map(func(e silver.Exp) []silver.Exp { return []silver.Exp{e} })
}

// ValueAt2: def valueAt(rcvr: Term): Term = Lookup(id.name, fvf, rcvr)
func (x *QuantifiedFieldChunk) ValueAt2(rcvr Term) Term {
	return LookupObj.Apply(rt.Tuple3[string, Term, Term]{F1: x.id.Name(), F2: x.fvf, F3: rcvr})
}

// ValueAt: override def valueAt(arguments: Seq[Term]): Term
// (members.tsv lists the rcvr overload as ValueAt and the Seq overload as ValueAt2, but the
// QuantifiedChunk interface method that other files call is ValueAt(arguments []Term).)
func (x *QuantifiedFieldChunk) ValueAt(arguments []Term) Term {
	rt.Require(len(arguments) == 1, nil)

	return LookupObj.Apply(rt.Tuple3[string, Term, Term]{F1: x.id.Name(), F2: x.fvf, F3: rt.Head(arguments)})
}

// WithPerm: override protected[chunks] def withPerm(newPerm, newPermExp)
func (x *QuantifiedFieldChunk) WithPerm(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return NewQuantifiedFieldChunk(x.id, x.fvf, x.orgCondition, x.condition, x.conditionExp, newPerm, newPermExp, x.invs, x.singletonRcvr, x.singletonRcvrExp, x.tag, x.hints)
}

// ApplyCondition: override protected[chunks] def applyCondition(newCond, newCondExp)
func (x *QuantifiedFieldChunk) ApplyCondition(newCond Term, newCondExp rt.Option[silver.Exp]) GeneralChunk {
	return NewQuantifiedFieldChunk(x.id, x.fvf, x.orgCondition, AndObj.Apply(newCond, x.condition),
		newCondExp.Map(func(nce silver.Exp) silver.Exp {
			return silver.NewAnd(nce, x.conditionExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}),
		x.permValue, x.permValueExp, x.invs, x.singletonRcvr, x.singletonRcvrExp, x.tag, x.hints)
}

// PermMinus: override protected[chunks] def permMinus(newPerm, newPermExp)
func (x *QuantifiedFieldChunk) PermMinus(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(PermMinusObj.Apply(rt.Tuple2[Term, Term]{F1: x.permValue, F2: newPerm}),
		newPermExp.Map(func(npe silver.Exp) silver.Exp {
			return silver.NewPermSub(x.permValueExp.Get(), npe, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// PermPlus: override protected[chunks] def permPlus(newPerm, newPermExp)
func (x *QuantifiedFieldChunk) PermPlus(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(PermPlusObj.Apply(rt.Tuple2[Term, Term]{F1: x.permValue, F2: newPerm}),
		newPermExp.Map(func(npe silver.Exp) silver.Exp {
			return silver.NewPermAdd(x.permValueExp.Get(), npe, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// PermScale: override protected[chunks] def permScale(newPerm, newPermExp)
func (x *QuantifiedFieldChunk) PermScale(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(PermTimesObj.Apply(rt.Tuple2[Term, Term]{F1: x.perm, F2: newPerm}),
		x.permExp.Map(func(pe silver.Exp) silver.Exp {
			return silver.NewPermMul(pe, newPermExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// WithSnapshotMap: override protected[chunks] def withSnapshotMap(newFvf)
func (x *QuantifiedFieldChunk) WithSnapshotMap(newFvf Term) QuantifiedChunk {
	return NewQuantifiedFieldChunk(x.id, newFvf, x.orgCondition, x.condition, x.conditionExp, x.permValue, x.permValueExp, x.invs, x.singletonRcvr, x.singletonRcvrExp, x.tag, x.hints)
}

// String: override lazy val toString
func (x *QuantifiedFieldChunk) String() string { return x.toString.Get(x.computeToString) }

func (x *QuantifiedFieldChunk) computeToString() string {
	return fmt.Sprintf("%s %s :: %s.%s -> %s # %s # %s # %s",
		rt.Str(Forall), rt.Str(Predef.Qr()), rt.Str(Predef.Qr()), rt.Str(x.id), rt.Str(x.fvf), rt.Str(x.perm), rt.Str(x.tag), rt.Str(x.orgCondition))
}

// Substitute: override protected[chunks] def substitute(terms): QuantifiedFieldChunk
func (x *QuantifiedFieldChunk) Substitute(terms rt.Map[Term, Term]) Chunk {
	invs := make([]*InverseFunctions, 0, len(x.invs))
	for _, inv := range x.invs {
		invs = append(invs, inv.Substitute(terms))
	}
	hints := make([]Term, 0, len(x.hints))
	for _, h := range x.hints {
		hints = append(hints, h.Replace3(terms))
	}
	return NewQuantifiedFieldChunk(x.id, x.fvf.Replace3(terms), x.orgCondition.Replace3(terms), x.condition.Replace3(terms),
		x.conditionExp, x.permValue.Replace3(terms), x.permValueExp, invs,
		x.singletonRcvr.Map(func(t Term) Term { return t.Replace3(terms) }), x.singletonRcvrExp, x.tag, hints)
}

// ProductPrefix / ProductElements of the case class.
func (*QuantifiedFieldChunk) ProductPrefix() string { return "QuantifiedFieldChunk" }
func (x *QuantifiedFieldChunk) ProductElements() []any {
	return []any{x.id, x.fvf, x.orgCondition, x.condition, x.conditionExp, x.permValue, x.permValueExp, x.invs, x.singletonRcvr, x.singletonRcvrExp, x.tag, x.hints}
}

// QuantifiedPredicateChunkObjT: object QuantifiedPredicateChunk
type QuantifiedPredicateChunkObjT struct{ _ byte }

var QuantifiedPredicateChunkObj = &QuantifiedPredicateChunkObjT{}

// Apply: private[chunks] def apply(...): QuantifiedPredicateChunk
func (*QuantifiedPredicateChunkObjT) Apply(id *BasicChunkIdentifier, quantifiedVars []*Var, quantifiedVarExps rt.Option[[]*silver.LocalVarDecl], psf Term, orgCondition Term, condition Term, conditionExp rt.Option[silver.Exp], permValue Term, permValueExp rt.Option[silver.Exp], invs []*InverseFunctions, singletonArgs rt.Option[[]Term], singletonArgExps rt.Option[[]silver.Exp], tag rt.Option[int], hints []Term) *QuantifiedPredicateChunk {
	return NewQuantifiedPredicateChunk(id, quantifiedVars, quantifiedVarExps, psf, orgCondition, condition, conditionExp, permValue, permValueExp, invs, singletonArgs, singletonArgExps, tag, hints)
}

// QuantifiedPredicateChunk: case class QuantifiedPredicateChunk protected[chunks] (...) extends QuantifiedBasicChunk
type QuantifiedPredicateChunk struct {
	id                *BasicChunkIdentifier
	quantifiedVars    []*Var
	quantifiedVarExps rt.Option[[]*silver.LocalVarDecl]
	psf               Term
	orgCondition      Term
	condition         Term
	conditionExp      rt.Option[silver.Exp]
	permValue         Term
	permValueExp      rt.Option[silver.Exp]
	invs              []*InverseFunctions
	singletonArgs     rt.Option[[]Term]
	singletonArgExps  rt.Option[[]silver.Exp]
	tag               rt.Option[int]
	hints             []Term
	perm              Term
	permExp           rt.Option[silver.Exp]
	toString          rt.Lazy[string]
}

func NewQuantifiedPredicateChunk(id *BasicChunkIdentifier, quantifiedVars []*Var, quantifiedVarExps rt.Option[[]*silver.LocalVarDecl], psf Term, orgCondition Term, condition Term, conditionExp rt.Option[silver.Exp], permValue Term, permValueExp rt.Option[silver.Exp], invs []*InverseFunctions, singletonArgs rt.Option[[]Term], singletonArgExps rt.Option[[]silver.Exp], tag rt.Option[int], hints []Term) *QuantifiedPredicateChunk {
	rt.Require(func() bool { _, ok := psf.Sort().(*PredicateSnapFunction); return ok }(), func() string {
		return fmt.Sprintf("Quantified predicate chunk values must be of sort PredicateSnapFunction (%s), but found %s", rt.Str(psf), rt.Str(psf.Sort()))
	})
	rt.Require(rt.Equal(permValue.Sort(), Perm), func() string {
		return fmt.Sprintf("Permissions %s must be of sort Perm, but found %s", rt.Str(permValue), rt.Str(permValue.Sort()))
	})
	x := &QuantifiedPredicateChunk{id: id, quantifiedVars: quantifiedVars, quantifiedVarExps: quantifiedVarExps,
		psf: psf, orgCondition: orgCondition, condition: condition, conditionExp: conditionExp,
		permValue: permValue, permValueExp: permValueExp, invs: invs, singletonArgs: singletonArgs,
		singletonArgExps: singletonArgExps, tag: tag, hints: hints}
	x.perm = IteObj.Apply(rt.Tuple3[Term, Term, Term]{F1: condition, F2: permValue, F3: NoPerm})
	x.permExp = conditionExp.Map(func(c silver.Exp) silver.Exp {
		return silver.NewCondExp(c, permValueExp.Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	})
	return x
}

func (*QuantifiedPredicateChunk) Is_Chunk()                {}
func (*QuantifiedPredicateChunk) Is_GeneralChunk()         {}
func (*QuantifiedPredicateChunk) Is_QuantifiedChunk()      {}
func (*QuantifiedPredicateChunk) Is_QuantifiedBasicChunk() {}

func (x *QuantifiedPredicateChunk) Id() ChunkIdentifer     { return x.id }
func (x *QuantifiedPredicateChunk) QuantifiedVars() []*Var { return x.quantifiedVars }
func (x *QuantifiedPredicateChunk) QuantifiedVarExps() rt.Option[[]*silver.LocalVarDecl] {
	return x.quantifiedVarExps
}
func (x *QuantifiedPredicateChunk) Psf() Term                           { return x.psf }
func (x *QuantifiedPredicateChunk) OrgCondition() Term                  { return x.orgCondition }
func (x *QuantifiedPredicateChunk) Condition() Term                     { return x.condition }
func (x *QuantifiedPredicateChunk) ConditionExp() rt.Option[silver.Exp] { return x.conditionExp }
func (x *QuantifiedPredicateChunk) PermValue() Term                     { return x.permValue }
func (x *QuantifiedPredicateChunk) PermValueExp() rt.Option[silver.Exp] { return x.permValueExp }
func (x *QuantifiedPredicateChunk) Invs() []*InverseFunctions           { return x.invs }
func (x *QuantifiedPredicateChunk) SingletonArgs() rt.Option[[]Term]    { return x.singletonArgs }
func (x *QuantifiedPredicateChunk) SingletonArgExps() rt.Option[[]silver.Exp] {
	return x.singletonArgExps
}
func (x *QuantifiedPredicateChunk) Tag() rt.Option[int]                   { return x.tag }
func (x *QuantifiedPredicateChunk) Hints() []Term                         { return x.hints }
func (x *QuantifiedPredicateChunk) ResourceID() ResourceID                { return PredicateID }
func (x *QuantifiedPredicateChunk) Perm() Term                            { return x.perm }
func (x *QuantifiedPredicateChunk) PermExp() rt.Option[silver.Exp]        { return x.permExp }
func (x *QuantifiedPredicateChunk) SnapshotMap() Term                     { return x.psf }
func (x *QuantifiedPredicateChunk) SingletonArguments() rt.Option[[]Term] { return x.singletonArgs }
func (x *QuantifiedPredicateChunk) SingletonArgumentExps() rt.Option[[]silver.Exp] {
	return x.singletonArgExps
}

// ValueAt: override def valueAt(args: Seq[Term]) = PredicateLookup(id.name, psf, args)
func (x *QuantifiedPredicateChunk) ValueAt(args []Term) Term {
	return PredicateLookupObj.Apply(rt.Tuple3[string, Term, []Term]{F1: x.id.Name(), F2: x.psf, F3: args})
}

// WithPerm: override protected[chunks] def withPerm(newPerm, newPermExp)
func (x *QuantifiedPredicateChunk) WithPerm(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return NewQuantifiedPredicateChunk(x.id, x.quantifiedVars, x.quantifiedVarExps, x.psf, x.orgCondition, x.condition, x.conditionExp, newPerm, newPermExp, x.invs, x.singletonArgs, x.singletonArgExps, x.tag, x.hints)
}

// ApplyCondition: override protected[chunks] def applyCondition(newCond, newCondExp)
func (x *QuantifiedPredicateChunk) ApplyCondition(newCond Term, newCondExp rt.Option[silver.Exp]) GeneralChunk {
	return NewQuantifiedPredicateChunk(x.id, x.quantifiedVars, x.quantifiedVarExps, x.psf, x.orgCondition, AndObj.Apply(newCond, x.condition),
		newCondExp.Map(func(nce silver.Exp) silver.Exp {
			return silver.NewAnd(nce, x.conditionExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}),
		x.permValue, x.permValueExp, x.invs, x.singletonArgs, x.singletonArgExps, x.tag, x.hints)
}

// PermMinus: override protected[chunks] def permMinus(newPerm, newPermExp)
func (x *QuantifiedPredicateChunk) PermMinus(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(PermMinusObj.Apply(rt.Tuple2[Term, Term]{F1: x.permValue, F2: newPerm}),
		newPermExp.Map(func(npe silver.Exp) silver.Exp {
			return silver.NewPermSub(x.permValueExp.Get(), npe, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// PermPlus: override protected[chunks] def permPlus(newPerm, newPermExp)
func (x *QuantifiedPredicateChunk) PermPlus(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(PermPlusObj.Apply(rt.Tuple2[Term, Term]{F1: x.permValue, F2: newPerm}),
		newPermExp.Map(func(npe silver.Exp) silver.Exp {
			return silver.NewPermAdd(x.permValueExp.Get(), npe, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// PermScale: override protected[chunks] def permScale(newPerm, newPermExp)
func (x *QuantifiedPredicateChunk) PermScale(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(PermTimesObj.Apply(rt.Tuple2[Term, Term]{F1: x.perm, F2: newPerm}),
		x.permExp.Map(func(pe silver.Exp) silver.Exp {
			return silver.NewPermMul(pe, newPermExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// WithSnapshotMap: override protected[chunks] def withSnapshotMap(newPsf)
func (x *QuantifiedPredicateChunk) WithSnapshotMap(newPsf Term) QuantifiedChunk {
	return NewQuantifiedPredicateChunk(x.id, x.quantifiedVars, x.quantifiedVarExps, newPsf, x.orgCondition, x.condition, x.conditionExp, x.permValue, x.permValueExp, x.invs, x.singletonArgs, x.singletonArgExps, x.tag, x.hints)
}

// String: override lazy val toString
func (x *QuantifiedPredicateChunk) String() string { return x.toString.Get(x.computeToString) }

func (x *QuantifiedPredicateChunk) computeToString() string {
	return fmt.Sprintf("%s %s :: %s(%s) -> %s # %s # %s # %s",
		rt.Str(Forall), joinVarNames(x.quantifiedVars), rt.Str(x.id), joinVarNames(x.quantifiedVars),
		rt.Str(x.psf), rt.Str(x.perm), rt.Str(x.tag), rt.Str(x.orgCondition))
}

func joinVarNames(vs []*Var) string {
	parts := make([]string, 0, len(vs))
	for _, v := range vs {
		parts = append(parts, rt.Str(v))
	}
	return strings.Join(parts, ",")
}

// Substitute: override protected[chunks] def substitute(terms): QuantifiedPredicateChunk
func (x *QuantifiedPredicateChunk) Substitute(terms rt.Map[Term, Term]) Chunk {
	invs := make([]*InverseFunctions, 0, len(x.invs))
	for _, inv := range x.invs {
		invs = append(invs, inv.Substitute(terms))
	}
	hints := make([]Term, 0, len(x.hints))
	for _, h := range x.hints {
		hints = append(hints, h.Replace3(terms))
	}
	sargExps := x.singletonArgs.Map(func(ts []Term) []Term {
		out := make([]Term, 0, len(ts))
		for _, t := range ts {
			out = append(out, t.Replace3(terms))
		}
		return out
	})
	return NewQuantifiedPredicateChunk(x.id, x.quantifiedVars, x.quantifiedVarExps, x.psf.Replace3(terms), x.orgCondition.Replace3(terms),
		x.condition.Replace3(terms), x.conditionExp, x.permValue.Replace3(terms), x.permValueExp, invs,
		sargExps, x.singletonArgExps, x.tag, hints)
}

func (*QuantifiedPredicateChunk) ProductPrefix() string { return "QuantifiedPredicateChunk" }
func (x *QuantifiedPredicateChunk) ProductElements() []any {
	return []any{x.id, x.quantifiedVars, x.quantifiedVarExps, x.psf, x.orgCondition, x.condition, x.conditionExp, x.permValue, x.permValueExp, x.invs, x.singletonArgs, x.singletonArgExps, x.tag, x.hints}
}

// QuantifiedMagicWandChunkObjT: object QuantifiedMagicWandChunk
type QuantifiedMagicWandChunkObjT struct{ _ byte }

var QuantifiedMagicWandChunkObj = &QuantifiedMagicWandChunkObjT{}

// Apply: private[chunks] def apply(...): QuantifiedMagicWandChunk
func (*QuantifiedMagicWandChunkObjT) Apply(id *MagicWandIdentifier, quantifiedVars []*Var, quantifiedVarExps rt.Option[[]*silver.LocalVarDecl], wsf Term, orgCondition Term, perm Term, permExp rt.Option[silver.Exp], invs []*InverseFunctions, singletonArgs rt.Option[[]Term], singletonArgExps rt.Option[[]silver.Exp], tag rt.Option[int], hints []Term) *QuantifiedMagicWandChunk {
	return NewQuantifiedMagicWandChunk(id, quantifiedVars, quantifiedVarExps, wsf, orgCondition, perm, permExp, invs, singletonArgs, singletonArgExps, tag, hints)
}

// QuantifiedMagicWandChunk: case class QuantifiedMagicWandChunk protected[chunks] (...) extends QuantifiedBasicChunk
type QuantifiedMagicWandChunk struct {
	id                *MagicWandIdentifier
	quantifiedVars    []*Var
	quantifiedVarExps rt.Option[[]*silver.LocalVarDecl]
	wsf               Term
	orgCondition      Term
	perm              Term
	permExp           rt.Option[silver.Exp]
	invs              []*InverseFunctions
	singletonArgs     rt.Option[[]Term]
	singletonArgExps  rt.Option[[]silver.Exp]
	tag               rt.Option[int]
	hints             []Term
	toString          rt.Lazy[string]
}

func NewQuantifiedMagicWandChunk(id *MagicWandIdentifier, quantifiedVars []*Var, quantifiedVarExps rt.Option[[]*silver.LocalVarDecl], wsf Term, orgCondition Term, perm Term, permExp rt.Option[silver.Exp], invs []*InverseFunctions, singletonArgs rt.Option[[]Term], singletonArgExps rt.Option[[]silver.Exp], tag rt.Option[int], hints []Term) *QuantifiedMagicWandChunk {
	psf, ok := wsf.Sort().(*PredicateSnapFunction)
	rt.Require(ok && rt.Equal(psf.CodomainSort(), MagicWandSnapFunction), func() string {
		return fmt.Sprintf("Quantified magic wand chunk values must be a PredicateSnapFunction with codomain MagicWandSnapFunction (%s), but found %s", rt.Str(wsf), rt.Str(wsf.Sort()))
	})
	rt.Require(rt.Equal(perm.Sort(), Perm), func() string {
		return fmt.Sprintf("Permissions %s must be of sort Perm, but found %s", rt.Str(perm), rt.Str(perm.Sort()))
	})
	return &QuantifiedMagicWandChunk{id: id, quantifiedVars: quantifiedVars, quantifiedVarExps: quantifiedVarExps,
		wsf: wsf, orgCondition: orgCondition, perm: perm, permExp: permExp, invs: invs,
		singletonArgs: singletonArgs, singletonArgExps: singletonArgExps, tag: tag, hints: hints}
}

func (*QuantifiedMagicWandChunk) Is_Chunk()                {}
func (*QuantifiedMagicWandChunk) Is_GeneralChunk()         {}
func (*QuantifiedMagicWandChunk) Is_QuantifiedChunk()      {}
func (*QuantifiedMagicWandChunk) Is_QuantifiedBasicChunk() {}

func (x *QuantifiedMagicWandChunk) Id() ChunkIdentifer     { return x.id }
func (x *QuantifiedMagicWandChunk) QuantifiedVars() []*Var { return x.quantifiedVars }
func (x *QuantifiedMagicWandChunk) QuantifiedVarExps() rt.Option[[]*silver.LocalVarDecl] {
	return x.quantifiedVarExps
}
func (x *QuantifiedMagicWandChunk) Wsf() Term                        { return x.wsf }
func (x *QuantifiedMagicWandChunk) OrgCondition() Term               { return x.orgCondition }
func (x *QuantifiedMagicWandChunk) Perm() Term                       { return x.perm }
func (x *QuantifiedMagicWandChunk) PermExp() rt.Option[silver.Exp]   { return x.permExp }
func (x *QuantifiedMagicWandChunk) Invs() []*InverseFunctions        { return x.invs }
func (x *QuantifiedMagicWandChunk) SingletonArgs() rt.Option[[]Term] { return x.singletonArgs }
func (x *QuantifiedMagicWandChunk) SingletonArgExps() rt.Option[[]silver.Exp] {
	return x.singletonArgExps
}
func (x *QuantifiedMagicWandChunk) Tag() rt.Option[int]                   { return x.tag }
func (x *QuantifiedMagicWandChunk) Hints() []Term                         { return x.hints }
func (x *QuantifiedMagicWandChunk) ResourceID() ResourceID                { return MagicWandID }
func (x *QuantifiedMagicWandChunk) SnapshotMap() Term                     { return x.wsf }
func (x *QuantifiedMagicWandChunk) SingletonArguments() rt.Option[[]Term] { return x.singletonArgs }
func (x *QuantifiedMagicWandChunk) SingletonArgumentExps() rt.Option[[]silver.Exp] {
	return x.singletonArgExps
}

// ValueAt: override def valueAt(args: Seq[Term]) = PredicateLookup(id.toString, wsf, args)
func (x *QuantifiedMagicWandChunk) ValueAt(args []Term) Term {
	return PredicateLookupObj.Apply(rt.Tuple3[string, Term, []Term]{F1: rt.Str(x.id), F2: x.wsf, F3: args})
}

// ApplyCondition: override protected[chunks] def applyCondition(newCond, newCondExp)
func (x *QuantifiedMagicWandChunk) ApplyCondition(newCond Term, newCondExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(IteObj.Apply(rt.Tuple3[Term, Term, Term]{F1: newCond, F2: x.perm, F3: NoPerm}),
		newCondExp.Map(func(nce silver.Exp) silver.Exp {
			return silver.NewCondExp(nce, x.permExp.Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// PermMinus: override protected[chunks] def permMinus(newPerm, newPermExp)
func (x *QuantifiedMagicWandChunk) PermMinus(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(PermMinusObj.Apply(rt.Tuple2[Term, Term]{F1: x.perm, F2: newPerm}),
		newPermExp.Map(func(npe silver.Exp) silver.Exp {
			return silver.NewPermSub(x.permExp.Get(), npe, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// PermPlus: override protected[chunks] def permPlus(newPerm, newPermExp)
func (x *QuantifiedMagicWandChunk) PermPlus(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(PermPlusObj.Apply(rt.Tuple2[Term, Term]{F1: x.perm, F2: newPerm}),
		newPermExp.Map(func(npe silver.Exp) silver.Exp {
			return silver.NewPermAdd(x.permExp.Get(), npe, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// PermScale: override protected[chunks] def permScale(newPerm, newPermExp)
func (x *QuantifiedMagicWandChunk) PermScale(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(PermTimesObj.Apply(rt.Tuple2[Term, Term]{F1: x.perm, F2: newPerm}),
		x.permExp.Map(func(pe silver.Exp) silver.Exp {
			return silver.NewPermMul(pe, newPermExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// WithPerm: override protected[chunks] def withPerm(newPerm, newPermExp)
func (x *QuantifiedMagicWandChunk) WithPerm(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return NewQuantifiedMagicWandChunk(x.id, x.quantifiedVars, x.quantifiedVarExps, x.wsf, x.orgCondition, newPerm, newPermExp, x.invs, x.singletonArgs, x.singletonArgExps, x.tag, x.hints)
}

// WithSnapshotMap: override protected[chunks] def withSnapshotMap(newWsf)
func (x *QuantifiedMagicWandChunk) WithSnapshotMap(newWsf Term) QuantifiedChunk {
	return NewQuantifiedMagicWandChunk(x.id, x.quantifiedVars, x.quantifiedVarExps, newWsf, x.orgCondition, x.perm, x.permExp, x.invs, x.singletonArgs, x.singletonArgExps, x.tag, x.hints)
}

// String: override lazy val toString
func (x *QuantifiedMagicWandChunk) String() string { return x.toString.Get(x.computeToString) }

func (x *QuantifiedMagicWandChunk) computeToString() string {
	return fmt.Sprintf("%s %s :: %s(%s) -> %s # %s # %s # %s",
		rt.Str(Forall), joinVarNames(x.quantifiedVars), rt.Str(x.id), joinVarNames(x.quantifiedVars),
		rt.Str(x.wsf), rt.Str(x.perm), rt.Str(x.tag), rt.Str(x.orgCondition))
}

// Substitute: override protected[chunks] def substitute(terms): QuantifiedMagicWandChunk
func (x *QuantifiedMagicWandChunk) Substitute(terms rt.Map[Term, Term]) Chunk {
	invs := make([]*InverseFunctions, 0, len(x.invs))
	for _, inv := range x.invs {
		invs = append(invs, inv.Substitute(terms))
	}
	hints := make([]Term, 0, len(x.hints))
	for _, h := range x.hints {
		hints = append(hints, h.Replace3(terms))
	}
	sargExps := x.singletonArgs.Map(func(ts []Term) []Term {
		out := make([]Term, 0, len(ts))
		for _, t := range ts {
			out = append(out, t.Replace3(terms))
		}
		return out
	})
	return NewQuantifiedMagicWandChunk(x.id, x.quantifiedVars, x.quantifiedVarExps, x.wsf.Replace3(terms), x.orgCondition.Replace3(terms),
		x.perm.Replace3(terms), x.permExp, invs, sargExps, x.singletonArgExps, x.tag, hints)
}

func (*QuantifiedMagicWandChunk) ProductPrefix() string { return "QuantifiedMagicWandChunk" }
func (x *QuantifiedMagicWandChunk) ProductElements() []any {
	return []any{x.id, x.quantifiedVars, x.quantifiedVarExps, x.wsf, x.orgCondition, x.perm, x.permExp, x.invs, x.singletonArgs, x.singletonArgExps, x.tag, x.hints}
}

// MagicWandIdentifier: case class MagicWandIdentifier(ghostFreeWand: ast.MagicWand)(override val hashCode: Int) extends ChunkIdentifer
type MagicWandIdentifier struct {
    sourceWandIdentifier *sourceMagicWandIdentifierOwner
	ghostFreeWand *silver.MagicWand
	hashCode      int
}

func NewMagicWandIdentifier(ghostFreeWand *silver.MagicWand, hashCode int) *MagicWandIdentifier {
    if MagicWandIdentifierObj.sourceWandModule!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source MagicWandIdentifier native constructor held"})};MagicWandIdentifierObj.sourceNativeAccess=true
	return &MagicWandIdentifier{ghostFreeWand: ghostFreeWand, hashCode: hashCode}
}

func (x *MagicWandIdentifier) GhostFreeWand() *silver.MagicWand { if x.sourceWandIdentifier!=nil&&!sourceMagicWandIdentifierKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source MagicWandIdentifier owner"})};return x.ghostFreeWand }
func (x *MagicWandIdentifier) HashCode() int32 { if x.sourceWandIdentifier!=nil&&!sourceMagicWandIdentifierKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source MagicWandIdentifier owner"})};return int32(x.hashCode) }
func (*MagicWandIdentifier) Is_ChunkIdentifer()                 {}
func (*MagicWandIdentifier) ProductPrefix() string              { return "MagicWandIdentifier" }
func (x *MagicWandIdentifier) ProductElements() []any { if x.sourceWandIdentifier!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source MagicWandIdentifier product held"})};return []any{x.ghostFreeWand} }

// Equals: override def equals(obj: Any): Boolean
func (x *MagicWandIdentifier) Equals(obj any) bool {
    if x.sourceWandIdentifier!=nil{if !sourceMagicWandIdentifierKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source MagicWandIdentifier owner"})};if w,k:=obj.(*MagicWandIdentifier);k{same,k:=sourceMagicWandIdentifierEqual(x,w);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source MagicWandIdentifier equality held"})};return same};return false}
    if w,k:=obj.(*MagicWandIdentifier);k&&w!=nil&&w.sourceWandIdentifier!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"mixed MagicWandIdentifier equality held"})}
	if w, ok := obj.(*MagicWandIdentifier); ok {
		return x.hashCode == w.hashCode
	}
	return false
}

// String: override lazy val toString = s"wand@${hashCode.toString}"
func (x *MagicWandIdentifier) String() string {
    if x.sourceWandIdentifier!=nil{v,k:=sourceMagicWandIdentifierString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source MagicWandIdentifier String owner"})};return v}
	return fmt.Sprintf("wand@%d", x.hashCode)
}

// MagicWandIdentifierObjT: object MagicWandIdentifier
type MagicWandIdentifierObjT struct{ _ byte;sourceWandModule *sourceMagicWandIdentifierModuleWitness;sourceNativeAccess bool }

var MagicWandIdentifierObj = &MagicWandIdentifierObjT{}

// Apply: def apply(wand: ast.MagicWand, program: ast.Program): MagicWandIdentifier
func (o *MagicWandIdentifierObjT) Apply(wand *silver.MagicWand, program *silver.Program) *MagicWandIdentifier {
    if o.sourceWandModule!=nil||silver.ScopedSourceProgramMarked(program){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source MagicWandIdentifier native factory held"})};o.sourceNativeAccess=true
	structureWand := wand.Structure(program, false)
	hashCode := rt.IndexOf(program.MagicWandStructures(), structureWand)
	return NewMagicWandIdentifier(wand, hashCode)
}

// MagicWandChunkObjT: object MagicWandChunk
type MagicWandChunkObjT struct{ _ byte }

var MagicWandChunkObj = &MagicWandChunkObjT{}

// Apply: private[chunks] def apply(...): MagicWandChunk
func (*MagicWandChunkObjT) Apply(id *MagicWandIdentifier, bindings rt.Map[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]], args []Term, argsExp rt.Option[[]silver.Exp], snap *MagicWandSnapshot, perm Term, permExp rt.Option[silver.Exp], tag rt.Option[int]) *MagicWandChunk {
	return NewMagicWandChunk(id, bindings, args, argsExp, snap, perm, permExp, tag)
}

// MagicWandChunk: case class MagicWandChunk protected[chunks] (...) extends NonQuantifiedChunk
type MagicWandChunk struct {
	id       *MagicWandIdentifier
	bindings rt.Map[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]
	args     []Term
	argsExp  rt.Option[[]silver.Exp]
	snap     *MagicWandSnapshot
	perm     Term
	permExp  rt.Option[silver.Exp]
	tag      rt.Option[int]
	toString rt.Lazy[string]
}

func NewMagicWandChunk(id *MagicWandIdentifier, bindings rt.Map[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]], args []Term, argsExp rt.Option[[]silver.Exp], snap *MagicWandSnapshot, perm Term, permExp rt.Option[silver.Exp], tag rt.Option[int]) *MagicWandChunk {
	rt.Require(rt.Equal(perm.Sort(), Perm), func() string {
		return fmt.Sprintf("Permissions %s must be of sort Perm, but found %s", rt.Str(perm), rt.Str(perm.Sort()))
	})
	return &MagicWandChunk{id: id, bindings: bindings, args: args, argsExp: argsExp, snap: snap, perm: perm, permExp: permExp, tag: tag}
}

func (x *MagicWandChunk) Id() ChunkIdentifer { return x.id }
func (x *MagicWandChunk) Bindings() rt.Map[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]] {
	return x.bindings
}
func (x *MagicWandChunk) Args() []Term                     { return x.args }
func (x *MagicWandChunk) ArgsExp() rt.Option[[]silver.Exp] { return x.argsExp }
func (x *MagicWandChunk) Snap() Term                       { return x.snap }
func (x *MagicWandChunk) Perm() Term                       { return x.perm }
func (x *MagicWandChunk) PermExp() rt.Option[silver.Exp]   { return x.permExp }
func (x *MagicWandChunk) Tag() rt.Option[int]              { return x.tag }
func (x *MagicWandChunk) ResourceID() ResourceID           { return MagicWandID }
func (*MagicWandChunk) Is_Chunk()                          {}
func (*MagicWandChunk) Is_GeneralChunk()                   {}
func (*MagicWandChunk) Is_NonQuantifiedChunk()             {}

// ApplyCondition: override protected[chunks] def applyCondition(newCond, newCondExp)
func (x *MagicWandChunk) ApplyCondition(newCond Term, newCondExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(IteObj.Apply(rt.Tuple3[Term, Term, Term]{F1: newCond, F2: x.perm, F3: NoPerm}),
		newCondExp.Map(func(nce silver.Exp) silver.Exp {
			return silver.NewCondExp(nce, x.permExp.Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// PermMinus: override protected[chunks] def permMinus(newPerm, newPermExp)
func (x *MagicWandChunk) PermMinus(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(PermMinusObj.Apply(rt.Tuple2[Term, Term]{F1: x.perm, F2: newPerm}),
		newPermExp.Map(func(npe silver.Exp) silver.Exp {
			return silver.NewPermSub(x.permExp.Get(), npe, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// PermPlus: override protected[chunks] def permPlus(newPerm, newPermExp)
func (x *MagicWandChunk) PermPlus(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(PermPlusObj.Apply(rt.Tuple2[Term, Term]{F1: x.perm, F2: newPerm}),
		newPermExp.Map(func(npe silver.Exp) silver.Exp {
			return silver.NewPermAdd(x.permExp.Get(), npe, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// PermScale: override protected[chunks] def permScale(newPerm, newPermExp)
func (x *MagicWandChunk) PermScale(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return x.WithPerm(PermTimesObj.Apply(rt.Tuple2[Term, Term]{F1: x.perm, F2: newPerm}),
		x.permExp.Map(func(pe silver.Exp) silver.Exp {
			return silver.NewPermMul(pe, newPermExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// WithPerm: override def withPerm(newPerm, newPermExp) = MagicWandChunk(id, bindings, args, argsExp, snap, newPerm, newPermExp, tag)
func (x *MagicWandChunk) WithPerm(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk {
	return NewMagicWandChunk(x.id, x.bindings, x.args, x.argsExp, x.snap, newPerm, newPermExp, x.tag)
}

// WithSnap: override protected[chunks] def withSnap(newSnap, newSnapExp)
func (x *MagicWandChunk) WithSnap(newSnap Term, newSnapExp rt.Option[silver.Exp]) NonQuantifiedChunk {
	rt.Assert(newSnapExp.IsEmpty(), nil)
	if s, ok := newSnap.(*MagicWandSnapshot); ok {
		return NewMagicWandChunk(x.id, x.bindings, x.args, x.argsExp, s, x.perm, x.permExp, x.tag)
	}
	panic(rt.NewRuntimeException(fmt.Sprintf("MagicWand snapshot has to be of type MagicWandSnapshot but found class %s", rt.ScalaClassName(newSnap))))
}

// String: override lazy val toString
func (x *MagicWandChunk) String() string { return x.toString.Get(x.computeToString) }

func (x *MagicWandChunk) computeToString() string {
	var pos string
	if rp, ok := x.id.ghostFreeWand.Pos().(silver.HasLineColumn); ok {
		pos = fmt.Sprintf("%d:%d", rp.Line(), rp.Column())
	} else {
		pos = rt.Str(x.id.ghostFreeWand.Pos())
	}
	return fmt.Sprintf("wand@%s[%s; %s]", pos, rt.Str(x.snap), joinTermStrings(x.args, ", "))
}

// Substitute: override protected[chunks] def substitute(terms): MagicWandChunk
func (x *MagicWandChunk) Substitute(terms rt.Map[Term, Term]) Chunk {
	args := make([]Term, 0, len(x.args))
	for _, a := range x.args {
		args = append(args, a.Replace3(terms))
	}
	snap := rt.As[*MagicWandSnapshot](x.snap.Replace3(terms))
	return NewMagicWandChunk(x.id, x.bindings, args, x.argsExp, snap, x.perm.Replace3(terms), x.permExp, x.tag)
}

func (*MagicWandChunk) ProductPrefix() string { return "MagicWandChunk" }
func (x *MagicWandChunk) ProductElements() []any {
	return []any{x.id, x.bindings, x.args, x.argsExp, x.snap, x.perm, x.permExp, x.tag}
}

// BasicMaskHeapChunk: case class BasicMaskHeapChunk private[state] (resourceID: ResourceID, resource: Any, mask: Term, heap: Term) extends MaskHeapChunk
type BasicMaskHeapChunk struct {
	resourceID ResourceID
	resource   any
	mask       Term
	heap       Term
}

func NewBasicMaskHeapChunk(resourceID ResourceID, resource any, mask Term, heap Term) *BasicMaskHeapChunk {
	return &BasicMaskHeapChunk{resourceID: resourceID, resource: resource, mask: mask, heap: heap}
}

func (x *BasicMaskHeapChunk) ResourceID() ResourceID { return x.resourceID }
func (x *BasicMaskHeapChunk) Resource() any          { return x.resource }
func (x *BasicMaskHeapChunk) Mask() Term             { return x.mask }
func (x *BasicMaskHeapChunk) Heap() Term             { return x.heap }
func (*BasicMaskHeapChunk) Is_Chunk()                {}
func (*BasicMaskHeapChunk) Is_MaskHeapChunk()        {}
func (*BasicMaskHeapChunk) ProductPrefix() string    { return "BasicMaskHeapChunk" }
func (x *BasicMaskHeapChunk) ProductElements() []any {
	return []any{x.resourceID, x.resource, x.mask, x.heap}
}

// Copy: def copy(heap: Term): BasicMaskHeapChunk = new BasicMaskHeapChunk(resourceID, resource, mask, heap)
func (x *BasicMaskHeapChunk) Copy(heap Term) *BasicMaskHeapChunk {
	return NewBasicMaskHeapChunk(x.resourceID, x.resource, x.mask, heap)
}

// Copy2: def copy(newMask: Term, newHeap: Term = heap): BasicMaskHeapChunk
func (x *BasicMaskHeapChunk) Copy2(newMask Term, newHeap Term) *BasicMaskHeapChunk {
	return NewBasicMaskHeapChunk(x.resourceID, x.resource, newMask, newHeap)
}

// Substitute: override def substitute(terms): Chunk = BasicMaskHeapChunk(resourceID, resource, mask.replace(terms), heap.replace(terms))
func (x *BasicMaskHeapChunk) Substitute(terms rt.Map[Term, Term]) Chunk {
	return NewBasicMaskHeapChunk(x.resourceID, x.resource, x.mask.Replace3(terms), x.heap.Replace3(terms))
}

// PermExp: override val permExp: Option[Exp] = None
func (*BasicMaskHeapChunk) PermExp() rt.Option[silver.Exp] { return rt.None[silver.Exp]() }

// Perm: override val perm: Term = mask
func (x *BasicMaskHeapChunk) Perm() Term { return x.mask }

// BasicMaskHeapChunkObjT: object BasicMaskHeapChunk
type BasicMaskHeapChunkObjT struct{ _ byte }

var BasicMaskHeapChunkObj = &BasicMaskHeapChunkObjT{}

// Apply: def apply(resourceID: ResourceID, resource: Any, mask: Term, heap: Term): BasicMaskHeapChunk
func (*BasicMaskHeapChunkObjT) Apply(resourceID ResourceID, resource any, mask Term, heap Term) *BasicMaskHeapChunk {
	return NewBasicMaskHeapChunk(resourceID, resource, mask, heap)
}
