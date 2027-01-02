// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/resources/QuantifiedPropertyInterpreter.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// QuantifiedPropertyInterpreter_Info is the case class Info of QuantifiedPropertyInterpreter.
type QuantifiedPropertyInterpreter_Info struct {
	chunk    QuantifiedChunk
	args     []Term
	argsExp  rt.Option[[]silver.Exp]
	perms    Term
	permsExp rt.Option[silver.Exp]
}

func NewQuantifiedPropertyInterpreter_Info(chunk QuantifiedChunk, args []Term, argsExp rt.Option[[]silver.Exp], perms Term, permsExp rt.Option[silver.Exp]) *QuantifiedPropertyInterpreter_Info {
	return &QuantifiedPropertyInterpreter_Info{chunk: chunk, args: args, argsExp: argsExp, perms: perms, permsExp: permsExp}
}

func (x *QuantifiedPropertyInterpreter_Info) Chunk() QuantifiedChunk           { return x.chunk }
func (x *QuantifiedPropertyInterpreter_Info) Args() []Term                     { return x.args }
func (x *QuantifiedPropertyInterpreter_Info) ArgsExp() rt.Option[[]silver.Exp] { return x.argsExp }
func (x *QuantifiedPropertyInterpreter_Info) Perms() Term                      { return x.perms }
func (x *QuantifiedPropertyInterpreter_Info) PermsExp() rt.Option[silver.Exp]  { return x.permsExp }
func (*QuantifiedPropertyInterpreter_Info) ProductPrefix() string              { return "Info" }
func (x *QuantifiedPropertyInterpreter_Info) ProductElements() []any {
	return []any{x.chunk, x.args, x.argsExp, x.perms, x.permsExp}
}

// QuantifiedPropertyInterpreter is the class QuantifiedPropertyInterpreter.
type QuantifiedPropertyInterpreter struct {
	PropertyInterpreterBase
	argsUsed bool
}

var _ PropertyInterpreter = &QuantifiedPropertyInterpreter{}

func NewQuantifiedPropertyInterpreter() *QuantifiedPropertyInterpreter {
	x := &QuantifiedPropertyInterpreter{}
	x.InitSelf(x)
	x.InitPropertyInterpreter()
	x.argsUsed = false
	return x
}

func (*QuantifiedPropertyInterpreter) Is_PropertyInterpreter() {}

func (q *QuantifiedPropertyInterpreter) ArgsUsed() bool     { return q.argsUsed }
func (q *QuantifiedPropertyInterpreter) SetArgsUsed(v bool) { q.argsUsed = v }

func (q *QuantifiedPropertyInterpreter) BuildPathConditionForChunk(chunk QuantifiedChunk,
	property *Property,
	qvars []*Var,
	qvarsExp rt.Option[[]*silver.LocalVarDecl],
	args []Term,
	argsExp rt.Option[[]silver.Exp],
	perms Term,
	permsExp rt.Option[silver.Exp],
	condition Term,
	conditionExp rt.Option[silver.Exp],
	triggers []*Trigger,
	qidPrefix string) rt.Tuple2[Term, rt.Option[silver.Exp]] {

	info := NewQuantifiedPropertyInterpreter_Info(chunk, args, argsExp, perms, permsExp)
	body := PropertyInterpreter_BuildPathCondition[Kind](q, property.Expression(), info)
	bodyTerm := Term_Replace2(body.F1, rt.Up[Term](chunk.QuantifiedVars()), rt.Up[Term](args))
	bodyExp := body.F2.Map(func(b silver.Exp) silver.Exp {
		qvarExps := chunk.QuantifiedVarExps().Get()
		varNames := rt.Map1(qvarExps, func(d *silver.LocalVarDecl) string { return d.Name() })
		return Ast.ReplaceVarsInExp(b, varNames, argsExp.Get())
	})
	description := fmt.Sprintf("%s-%s", qidPrefix, property.Name())
	var cond Term
	if q.ArgsUsed() {
		cond = condition
	} else {
		cond = TrueObj
	}
	var condExp rt.Option[silver.Exp]
	if q.ArgsUsed() || conditionExp.IsEmpty() {
		condExp = conditionExp
	} else {
		ce := conditionExp.Get()
		condExp = rt.Some[silver.Exp](silver.NewTrueLit(ce.Pos(), ce.Info(), ce.ErrT()))
	}
	q.argsUsed = false
	forallExp := bodyExp.Map(func(b silver.Exp) silver.Exp {
		return silver.NewForall(qvarsExp.Get(), []*silver.Trigger{}, silver.NewImplies(condExp.Get(), b, silver.NoPosition, silver.NoInfo, silver.NoTrafos),
			silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	})
	return rt.T2[Term, rt.Option[silver.Exp]](
		Forall.Apply11(qvars, ImpliesObj.Apply(rt.T2[Term, Term](cond, bodyTerm)), triggers, description),
		forallExp)
}

func (q *QuantifiedPropertyInterpreter) BuildPermissionAccess(chunkPlaceholder ChunkPlaceholder, info any) rt.Tuple2[Term, rt.Option[silver.Exp]] {
	in := rt.As[*QuantifiedPropertyInterpreter_Info](info)
	return rt.T2[Term, rt.Option[silver.Exp]](in.Perms(), in.PermsExp())
}

func (q *QuantifiedPropertyInterpreter) BuildValueAccess(chunkPlaceholder ChunkPlaceholder, info any) rt.Tuple2[Term, rt.Option[silver.Exp]] {
	in := rt.As[*QuantifiedPropertyInterpreter_Info](info)
	q.argsUsed = true
	value := in.Chunk().ValueAt(in.Args())
	if q.WithExp() {
		panic(rt.NewNotImplementedError("an implementation is missing")) //  ast.FuncApp(s"valueAt", info.argsExp)(ast.NoPosition, ast.NoInfo, ast.InternalType, ast.NoTrafos))
	}
	return rt.T2[Term, rt.Option[silver.Exp]](value, rt.None[silver.Exp]())
}

func (q *QuantifiedPropertyInterpreter) ExtractArguments(chunkPlaceholder ChunkPlaceholder, info any) rt.Tuple2[[]Term, rt.Option[[]silver.Exp]] {
	in := rt.As[*QuantifiedPropertyInterpreter_Info](info)
	q.argsUsed = true
	return rt.T2[[]Term, rt.Option[[]silver.Exp]](in.Args(), in.ArgsExp())
}

func (q *QuantifiedPropertyInterpreter) BuildCheck(condition PropertyExpression[Boolean], thenDo PropertyExpression[IteUsableKind], otherwise PropertyExpression[IteUsableKind], info any) rt.Tuple2[Term, rt.Option[silver.Exp]] {
	return PropertyInterpreter_BuildIfThenElse[IteUsableKind](q, condition, thenDo, otherwise, info)
}

func (q *QuantifiedPropertyInterpreter) BuildForEach(chunkVariables []*ChunkVariable, body PropertyExpression[Boolean], info any) rt.Tuple2[Term, rt.Option[silver.Exp]] {
	panic(rt.NewRuntimeException("ForEach clauses are not supported in quantified properties."))
}
