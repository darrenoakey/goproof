// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual ProgramsImpl.scala25–68 retained source Writer Vector, nested
// Tuple2 and unzip, member flatten, finalization, six separate collect
// then constructor Lists. Marked Silver constructor's domain scope and
// wider element/Writer/registry operations remain technical holds.
package programs
import(
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/backend"
    "gobra-direct/reporting"
    "gobra-direct/translator/context"
    "gobra-direct/translator/util"
    "gobra-direct/viper/deps/sourcewriterlist"
    vpr "gobra-direct/viper/silver"
)
type sourceMemberWithContext struct{members in.SourceDesugarResultVector[vpr.Member];ctx context.Context}
type sourceMembersWithContextUnzip struct{
    members in.SourceDesugarResultVector[in.SourceDesugarResultVector[vpr.Member]]
    contexts in.SourceDesugarResultVector[context.Context]
}
func sourceProgramsMemberWriters(program *in.Program,mainCtx *context.ContextImpl)in.SourceDesugarResultVector[util.MemberWriter[*sourceMemberWithContext]]{
    f,known:=program.ScopedSourceProgramFields()
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"source Programs internal Program fields"})}
    writers:=make([]util.MemberWriter[*sourceMemberWithContext],f.Members.Len())
    for i:=range writers{
        member:=f.Members.At(i)
        initial:=0
        ctx:=mainCtx.Copy(context.ContextOptions{InitialFreshCounterValue:&initial})
        actual:=ctx.Member(member)
        retained,known:=util.ScopedSourceMemberWriterResult(actual)
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual member Writer result Vector"})}
        writers[i]=util.Map(actual,func([]vpr.Member)*sourceMemberWithContext{
            return &sourceMemberWithContext{members:retained,ctx:ctx}
        })
    }
    return in.NewSourceDesugarResultVectorFromMappedResult(writers)
}
func sourceProgramUnzip(v in.SourceDesugarResultVector[*sourceMemberWithContext])*sourceMembersWithContextUnzip{
    members:=make([]in.SourceDesugarResultVector[vpr.Member],v.Len())
    ctxs:=make([]context.Context,v.Len())
    for i:=0;i<v.Len();i++{p:=v.At(i);members[i],ctxs[i]=p.members,p.ctx}
    return &sourceMembersWithContextUnzip{members:in.NewSourceDesugarResultVectorFromMappedResult(members),contexts:in.NewSourceDesugarResultVectorFromMappedResult(ctxs)}
}
func sourceProgramFlatten(v in.SourceDesugarResultVector[in.SourceDesugarResultVector[vpr.Member]])in.SourceDesugarResultVector[vpr.Member]{
    var out []vpr.Member
    for i:=0;i<v.Len();i++{group:=v.At(i);for j:=0;j<group.Len();j++{out=append(out,group.At(j))}}
    return in.NewSourceDesugarResultVectorFromMappedResult(out)
}
func sourceProgramCollect[A vpr.Member](v in.SourceDesugarResultVector[vpr.Member])in.SourceDesugarResultVector[A]{
    var out []A
    for i:=0;i<v.Len();i++{if x,ok:=v.At(i).(A);ok{out=append(out,x)}}
    return in.NewSourceDesugarResultVectorFromMappedResult(out)
}
func sourceTranslateProgram(program *in.Program,mainCtx *context.ContextImpl,pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)backend.BackendVerifierTask{
    writers:=sourceProgramsMemberWriters(program,mainCtx)
    sequence:=util.ScopedSourceSequenceWriters(writers)
    progW:=util.Map(sequence,func(pairs in.SourceDesugarResultVector[*sourceMemberWithContext])*vpr.Program{
        u:=sourceProgramUnzip(pairs)
        members:=sourceProgramFlatten(u.members)
        col:=context.NewCollectorImpl()
        for i:=0;i<u.contexts.Len();i++{context.FinalizeContext(u.contexts.At(i),col)}
        domains:=sourceProgramCollect[*vpr.Domain](members)
        fields:=sourceProgramCollect[*vpr.Field](members)
        predicates:=sourceProgramCollect[*vpr.Predicate](members)
        functions:=sourceProgramCollect[*vpr.Function](members)
        methods:=sourceProgramCollect[*vpr.Method](members)
        extensions:=sourceProgramCollect[vpr.ExtensionMember](members)
        // Original named argument demand order (predicates before
        // functions), then primary constructor field order.
        allDomains:=sourcewriterlist.AppendVector(col.SourceDomains(),domains.SourceEffects())
        allFields:=sourcewriterlist.AppendVector(col.SourceFields(),fields.SourceEffects())
        allPredicates:=sourcewriterlist.AppendVector(col.SourcePredicate(),predicates.SourceEffects())
        allFunctions:=sourcewriterlist.AppendVector(col.SourceFunctions(),functions.SourceEffects())
        allMethods:=sourcewriterlist.AppendVector(col.SourceMethods(),methods.SourceEffects())
        allExtensions:=sourcewriterlist.AppendVector(col.SourceExtensions(),extensions.SourceEffects())
        p,known:=vpr.NewScopedSourceProgram(vpr.ScopedSourceProgramFields{
            Domains:allDomains,Fields:allFields,Functions:allFunctions,Predicates:allPredicates,Methods:allMethods,Extensions:allExtensions,
        },pos,info,errT)
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual Silver Program source constructor/domain scope"})}
        return p
    })
    errorSum,remainder,prog:=util.Run[util.MemberKind,util.MemberSum,*vpr.Program](util.MemberKindCompanion{},progW)
    run:=&struct{error util.MemberSum;remainder []util.DataKind;program *vpr.Program}{errorSum,remainder,prog}
    backTrack:=reporting.BackTrackInfo{ErrorT:run.error.ErrorTs,ReasonT:run.error.ReasonTs}
    return backend.BackendVerifierTask{Program:run.program,Backtrack:backTrack}
}
