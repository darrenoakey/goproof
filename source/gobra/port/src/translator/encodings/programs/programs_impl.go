// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/programs/ProgramsImpl.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.

package programs

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/backend"
	"gobra-direct/reporting"
	"gobra-direct/translator/context"
	"gobra-direct/translator/util"
	vpr "gobra-direct/viper/silver"
)

// ProgramsImpl mirrors class ProgramsImpl extends Programs.
type ProgramsImpl struct{}

var _ Programs = (*ProgramsImpl)(nil)

func NewProgramsImpl() *ProgramsImpl { return &ProgramsImpl{} }

func (p *ProgramsImpl) Translate(program *in.Program, conf context.TranslatorConfig) backend.BackendVerifierTask {
    return p.translate(program,conf,false)
}

func (p *ProgramsImpl) ScopedSourceTranslate(program *in.Program, conf context.TranslatorConfig) backend.BackendVerifierTask {
    return p.translate(program,conf,true)
}

func (*ProgramsImpl) translate(program *in.Program, conf context.TranslatorConfig,sourceMode bool) backend.BackendVerifierTask {
	meta := in.Meta(program)
	pos, info, errT := meta.Position, meta.Info, meta.ErrorTrafo

    var mainCtx *context.ContextImpl
    if sourceMode{
        mainCtx=context.NewScopedSourceContextImplFromConfig(conf,*program.Table)
    }else{
        mainCtx=context.NewContextImplFromConfig(conf,*program.Table)
    }

    if sourceMode{return sourceTranslateProgram(program,mainCtx,pos,info,errT)}

    // Actual ProgramsImpl.scala25–36 goM maps each writer's result
    // to (members, ctx) before sequencing. This local pair is a value
    // projection; no observable general Scala Tuple occurrence claim.
    type memberWithContext struct{
        members []vpr.Member
        ctx context.Context
    }
    memberWriters:=make([]util.MemberWriter[memberWithContext],len(program.Members))
    for i,member:=range program.Members{
        initialFreshCounterValue:=0
        ctx:=mainCtx.Copy(context.ContextOptions{InitialFreshCounterValue:&initialFreshCounterValue})
        memberWriters[i]=util.Map(ctx.Member(member),func(members []vpr.Member)memberWithContext{
            return memberWithContext{members,ctx}
        })
    }

    progW:=util.Map(util.SequenceWriters(memberWriters),func(membersWithCtxs []memberWithContext)*vpr.Program{
        // Original unzip completes before memberss.flatten.
        memberss:=make([][]vpr.Member,len(membersWithCtxs))
        ctxs:=make([]context.Context,len(membersWithCtxs))
        for i,pair:=range membersWithCtxs{memberss[i],ctxs[i]=pair.members,pair.ctx}
        var members []vpr.Member
        for _,ms:=range memberss{members=append(members,ms...)}

		col := context.NewCollectorImpl()
		for _, ctx := range ctxs {
			context.FinalizeContext(ctx, col)
		}

        // Original ProgramsImpl.scala44–59 performs all six collect
        // operations before accessing the generated collector lists.
        // In source named-argument syntax predicates precede functions.
        domains:=collectMembersOfKind[*vpr.Domain](members)
        fields:=collectMembersOfKind[*vpr.Field](members)
        predicates:=collectMembersOfKind[*vpr.Predicate](members)
        functions:=collectMembersOfKind[*vpr.Function](members)
        methods:=collectMembersOfKind[*vpr.Method](members)
        extensions:=collectMembersOfKind[vpr.ExtensionMember](members)

        allDomains:=append(append([]*vpr.Domain{},col.Domains()...),domains...)
        allFields:=append(append([]*vpr.Field{},col.Fields()...),fields...)
        allPredicates:=append(append([]*vpr.Predicate{},col.Predicate()...),predicates...)
        allFunctions:=append(append([]*vpr.Function{},col.Functions()...),functions...)
        allMethods:=append(append([]*vpr.Method{},col.Methods()...),methods...)
        allExtensions:=append(append([]vpr.ExtensionMember{},col.Extensions()...),extensions...)
        return vpr.NewProgram(allDomains,allFields,allFunctions,allPredicates,allMethods,allExtensions,pos,info,errT)
	})

	sum, _, prog := util.Run[util.MemberKind, util.MemberSum, *vpr.Program](util.MemberKindCompanion{}, progW)

	return backend.BackendVerifierTask{
		Program:   prog,
		Backtrack: reporting.BackTrackInfo{ErrorT: sum.ErrorTs, ReasonT: sum.ReasonTs},
	}
}

// Actual source members.collect { case x: T => x } projection,
// kept separate from the later generated-list concatenation.
func collectMembersOfKind[T vpr.Member](members []vpr.Member)[]T{
    var out []T
	for _, m := range members {
		if x, ok := m.(T); ok {
			out = append(out, x)
		}
	}
	return out
}
