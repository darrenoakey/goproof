// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/typeless/DeferEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
package typeless

import (
	"fmt"
	"sort"

	in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/timsort"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// DeferEncoding encodes defer statements.
type DeferEncoding struct {
	combinators.Encoding
    sourceMode bool
}

// NewDeferEncoding creates a DeferEncoding.
func NewDeferEncoding() *DeferEncoding{return newDeferEncoding(false)}
func NewScopedSourceDeferEncoding()*DeferEncoding{return newDeferEncoding(true)}
func newDeferEncoding(sourceMode bool)*DeferEncoding{
	e := &DeferEncoding{sourceMode:sourceMode}
	e.Encoding = &combinators.EncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

var _ combinators.Encoding = (*DeferEncoding)(nil)

// Defer is used to collect info about defer statements that occur in a method body.
type Defer struct {
	ActivationVar *vpr.LocalVarDecl
	TemporaryVars []*vpr.LocalVarDecl
	Stmt          util.MemberWriter[vpr.Stmt]
    sourceOwner *DeferEncoding // only the selected producer binds this witness
}

var _ util.CodeCollectible = Defer{}

func (Defer) IsDataKind()        {}
func (Defer) IsCodeKind()        {}
func (Defer) IsCollectible()     {}
func (Defer) IsCodeCollectible() {}

// Statement encodes the defer statement itself.
//
// For every defer, we generate an activation variable `active` and temporary variables `temp1, temp2, ...`
// The encoding of a defer statement is split into two parts:
//
// 1) The defer statement itself (by Statement):
//
//	[defer C(e1, ..., eN)] ->
//	   active = true
//	   temp1 = [e1]; ...; tempN = [eN]
//
// 2) Around the enclosing method body `body` (by ExtendStatement):
//
//	var active = false
//	var temp1, ..., tempN
//	body
//	if (active) { C(temp1, ..., tempN) }
func (e *DeferEncoding) Statement(leafCtx combinators.Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	return func(s in.Stmt) (util.CodeWriter[vpr.Stmt], bool) {
		n, ok := s.(*in.Defer)
		if !ok {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		ctx := any(leafCtx).(context.Context)
		meta := in.Meta(n)
		pos, info, errT := meta.Position, meta.Info, meta.ErrorTrafo

		name, ok := ctx.FreshNames().Next()
		if !ok {
			panic(rt.NewNoSuchElementException("next on empty iterator"))
		}
		args := util.CoreArgsDeferrable(n.Stmt)
		vars := make([]*in.LocalVar, len(args))
		for idx, v := range args {
			vars[idx] = in.NewLocalVar(fmt.Sprintf("%s_%d", name, idx), v.GetTyp().WithAddressability(theory.Exclusive), v.GetInfo())
		}
		appliedCore := util.CoreDeferrable(n.Stmt).Run(vars)

		vprVars := make([]*vpr.LocalVarDecl, len(vars)) // temporary variables
		for i, v := range vars {
			vprVars[i] = ctx.Variable(v)
		}
		activationVar := vpr.NewLocalVarDecl(name+"_activation", vpr.Bool, pos, info, errT) // activation variable

		block:=util.MemberBlock(ctx.Statement(appliedCore))
        var w util.MemberWriter[vpr.Stmt]
        if e.sourceMode{w=util.MemberWriter[vpr.Stmt]{Sum:block.Sum,Res:block.Res}}else{
            w=util.Map(block,func(b *vpr.Seqn)vpr.Stmt{return b})
        }

		binds := make([]util.CodeWriter[util.Unit], len(args))
		for i, r := range args {
			l := vprVars[i]
			// temp1 = [e1]; ...; tempN = [eN]
			binds[i] = util.FlatMap(ctx.Expression(r), func(rv vpr.Exp) util.CodeWriter[util.Unit] {
				return util.CodeBind(l.LocalVar(), rv)
			})
		}

		return util.FlatMap(util.SequenceWriters(binds), func([]util.Unit) util.CodeWriter[vpr.Stmt] {
			d:=Defer{ActivationVar:activationVar,TemporaryVars:vprVars,Stmt:w}
            if e.sourceMode{d.sourceOwner=e}
            collected := util.CodeCollect(d)
			return util.Map(collected, func(util.Unit) vpr.Stmt {
				// active = true
				return vpr.NewLocalVarAssign(activationVar.LocalVar(), vpr.BoolLitObj.Apply(true, pos, info, errT), pos, info, errT)
			})
		}), true
	}
}

// ExtendStatement executes the collected defers at the end of a method body.
func (e *DeferEncoding) ExtendStatement(_ combinators.Context) rt.PF[in.Stmt, combinators.Extension[util.CodeWriter[vpr.Stmt]]] {
	return func(s in.Stmt) (combinators.Extension[util.CodeWriter[vpr.Stmt]], bool) {
		if _, ok := s.(*in.MethodBodySeqn); !ok {
			return nil, false
		}
		return func(w util.CodeWriter[vpr.Stmt]) util.CodeWriter[vpr.Stmt] {
            if e.sourceMode{return e.scopedSourceExtendDefer(w)}
            sortedDefers := util.Collect(w, func(c util.Collectible) (Defer, bool) {
				x, ok := c.(Defer)
				return x, ok
			})
			// defers are executed in reverse program order. This is fine if we do not have gotos, or defers in loops.
			order := func(x Defer) int { return -x.ActivationVar.Pos().(vpr.HasLineColumn).Line() }
			sort.SliceStable(sortedDefers, func(i, j int) bool { return order(sortedDefers[i]) < order(sortedDefers[j]) })

			// performs transformation of body for each defer (in the reverse program order)
			for _, d := range sortedDefers {
				w = util.FlatMap(w, func(body vpr.Stmt) util.CodeWriter[vpr.Stmt] {
					return util.CodeFromMember(deferExec(d, body))
				})
			}
			return w
		}, true
	}
}

// deferExec surrounds body with the initialization and the execution of the defer d:
//
//	var active = false
//	var temp1, ..., tempN
//	body
//	if (active) { C(temp1, ..., tempN) }
func deferExec(d Defer, body vpr.Stmt) util.MemberWriter[vpr.Stmt] {
	active := d.ActivationVar
	pos, info, errT := active.Pos(), active.Info(), active.ErrT()
	// deferredStmt is C(temp1, ..., tempN)
	return util.Map(d.Stmt, func(deferredStmt vpr.Stmt) vpr.Stmt {
		init := vpr.NewLocalVarAssign(active.LocalVar(), vpr.NewFalseLit(pos, info, errT), pos, info, errT)
		exec := vpr.NewIf(
			active.LocalVar(),
			vpr.NewSeqn([]vpr.Stmt{deferredStmt}, []vpr.Declaration{}, pos, info, errT),
			vpr.NewSeqn([]vpr.Stmt{}, []vpr.Declaration{}, pos, info, errT),
			pos, info, errT,
		)
		decls := []vpr.Declaration{active}
		for _, temp := range d.TemporaryVars {
			decls = append(decls, temp)
		}
		return vpr.NewSeqn([]vpr.Stmt{init, body, exec}, decls, pos, info, errT)
	})
}


// Actual selected source Vector.collect, sortBy(order), map of deferred
// functions, then foldLeft. The existing Collect projects a vector; no
// arbitrary nested-class identity or foreign collectible is admitted.
// Sorting uses the reviewed JDK comparator path, with signed Scala Int
// negation and key demand on both operands in original compare order.
func(e *DeferEncoding)scopedSourceExtendDefer(w util.CodeWriter[vpr.Stmt])util.CodeWriter[vpr.Stmt]{
    defers:=util.Collect(w,func(c util.Collectible)(Defer,bool){
        d,ok:=c.(Defer)
        if ok&&d.sourceOwner!=e{panic(in.ScopedLookupTableUnavailable{Stage:"source Defer owner"})}
        return d,ok
    })
    if !timsort.SourceLength(len(defers)){panic(in.ScopedLookupTableUnavailable{Stage:"source Defer.sortBy length"})}
    order:=func(d Defer)int32{
        line:=rt.As[vpr.HasLineColumn](d.ActivationVar.Pos()).Line()
        if int(int32(line))!=line{panic(in.ScopedLookupTableUnavailable{Stage:"source Defer.sortBy Int line"})}
        return -int32(line)
    }
    timsort.Sort(defers,func(a,b Defer)int{
        x,y:=order(a),order(b)
        if x<y{return -1};if x>y{return 1};return 0
    })
    execs:=make([]func(vpr.Stmt)util.MemberWriter[vpr.Stmt],len(defers))
    for i,d:=range defers{
        active,temps,stmt:=d.ActivationVar,d.TemporaryVars,d.Stmt
        execs[i]=func(body vpr.Stmt)util.MemberWriter[vpr.Stmt]{
            return scopedSourceDeferExec(active,temps,stmt,body)
        }
    }
    for _,ext:=range execs{
        w=util.FlatMap(w,func(body vpr.Stmt)util.CodeWriter[vpr.Stmt]{
            return util.Map(util.CodeFromMember(ext(body)),func(nextBody vpr.Stmt)vpr.Stmt{return nextBody})
        })
    }
    return w
}

// Original deferred function body: no shared early metadata read. Each
// retained active.localVar and metadata demand occurs at the source
// constructor, and both val bindings precede a distinct final yield.
func scopedSourceDeferExec(active *vpr.LocalVarDecl,temps []*vpr.LocalVarDecl,w util.MemberWriter[vpr.Stmt],body vpr.Stmt)util.MemberWriter[vpr.Stmt]{
    type binding struct{deferredStmt vpr.Stmt; init,exec vpr.Stmt}
    bound:=util.Map(w,func(deferredStmt vpr.Stmt)binding{
        init:=vpr.NewLocalVarAssign(active.LocalVar(),vpr.NewFalseLit(active.Pos(),active.Info(),active.ErrT()),active.Pos(),active.Info(),active.ErrT())
        exec:=vpr.NewIf(active.LocalVar(),
            vpr.NewSeqn([]vpr.Stmt{deferredStmt},[]vpr.Declaration{},active.Pos(),active.Info(),active.ErrT()),
            vpr.NewSeqn([]vpr.Stmt{},[]vpr.Declaration{},active.Pos(),active.Info(),active.ErrT()),
            active.Pos(),active.Info(),active.ErrT())
        return binding{deferredStmt,init,exec}
    })
    return util.Map(bound,func(b binding)vpr.Stmt{
        stmts:=[]vpr.Stmt{b.init,body,b.exec}
        decls:=make([]vpr.Declaration,1,len(temps)+1)
        decls[0]=active
        for _,temp:=range temps{decls=append(decls,temp)}
        return vpr.NewSeqn(stmts,decls,active.Pos(),active.Info(),active.ErrT())
    })
}
