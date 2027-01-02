// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
// Original selected ViperServer 2fb14816,
// core/VerificationExecutionContext.scala abdc7bce27829c8f9b88f9bd024636dee64b5365.
// Scala 2.13.18 ExecutionContext.scala b132e2de,
// concurrent/impl/ExecutionContextImpl.scala 262a12b1.
// Selected original context construction, executor lazy values and execute/
// reportFailure source only. Physical actor, thread, executor and reporter
// owners are mandatory and unbound; no native context substitute.
package core

import (
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)

// The actual physical effect witnesses must retain the original owners.
// None is supplied by the ordinary Go verification execution context.
type ScopedSourceVerificationContextEffects struct {
    // Technical reciprocal embedding of this base in the actual original
    // subclass. Neither callback is a Scala constructor effect.
    BindActualSelf func(any,*ScopedSourceVerificationContext)bool
    KnownActualSelf func(any,*ScopedSourceVerificationContext)bool
    SomeCompanion func()bool
    ActorSystemCompanion func()bool
    ActorSystem func(string)(any,bool)
    // Static invocation/class initialization after argument evaluation.
    MathClass func()bool
    DefaultContextCompanion func()bool
    MinNumberOfThreads func()(int32,bool)
    RuntimeClass func()bool
    RuntimeGetRuntime func()(any,bool)
    RuntimeAvailableProcessors func(any)(int32,bool)
    // Static invocation/class initialization after nThreads and factory.
    ExecutorsClass func()bool
    ThreadFactoryClass func()bool
    AtomicIntegerClass func()bool
    AtomicInteger func(int32)(any,bool)
    AtomicIntegerGetAndIncrement func(any)(int32,bool)
    // Actual source interpolation, retaining the delayed counter expression.
    ThreadName func(string,func()(int32,bool))(string,bool)
    ThreadClass func()bool
    Thread func(any,any,string,int64)(any,bool)
    NewFixedThreadPool func(int32,*ScopedSourceVerificationThreadFactory)(any,bool)
    ExecutionContextCompanion func()bool
    DefaultReporter func()(any,bool)
    ExecutionContextImplCompanion func()bool
    ExecutionContextExecutorServiceClass func()bool
    // Original require(executor ne null,...), actual inherited trait init.
    RequireExecutor func(any)bool
    InitExecutorServiceParents func(*ScopedSourceExecutorContext)bool
    ExecutorExecute func(any,any)(sourceoption.Option[any],bool)
    ReporterApply func(any,any)(sourceoption.Option[any],bool)
}

type ScopedSourceVerificationContext struct {
    self *ScopedSourceVerificationContext
    actualSelf any // original subclass receiver for inherited prepare()
    effects *ScopedSourceVerificationContextEffects
    actorSystemName string
    threadNamePrefix string
    threadPoolSize sourceoption.Option[int32]
    nThreads rt.Lazy[int32]
    threadStackSize rt.Lazy[int64]
    service rt.Lazy[any]
    context rt.Lazy[*ScopedSourceExecutorContext]
    system sourceoption.Option[any]
}

func(c *ScopedSourceVerificationContext) known()bool {
    return c!=nil && c.self==c && c.actualSelf!=nil && c.effects!=nil &&
        c.threadPoolSize.Known() && c.system.Known() && c.effects.KnownActualSelf!=nil && c.effects.KnownActualSelf(c.actualSelf,c)
}

// Actual selected base constructor, with the original subclass self.
// Original private var system eager Some(ActorSystem(actorSystemName));
// lazy executor/threads/context are not demanded here.
func NewScopedSourceVerificationContext(actualSelf any,actorSystemName,threadNamePrefix string,
    threadPoolSize sourceoption.Option[int32],w *ScopedSourceVerificationContextEffects)(*ScopedSourceVerificationContext,bool) {
    if actualSelf==nil || !threadPoolSize.Known() || w==nil || w.BindActualSelf==nil || w.KnownActualSelf==nil { return nil,false }
    c:=&ScopedSourceVerificationContext{actualSelf:actualSelf,effects:w,actorSystemName:actorSystemName,threadNamePrefix:threadNamePrefix,threadPoolSize:threadPoolSize}
    c.self=c
    if !w.BindActualSelf(actualSelf,c) || !w.KnownActualSelf(actualSelf,c) { return nil,false }
    if w.SomeCompanion==nil || !w.SomeCompanion() || w.ActorSystemCompanion==nil || !w.ActorSystemCompanion() || w.ActorSystem==nil { return nil,false }
    system,known:=w.ActorSystem(actorSystemName)
    if !known { return nil,false }
    c.system=sourceoption.Some[any](system)
    return c,c.known()
}

func(c *ScopedSourceVerificationContext) sourceNThreads()(int32,bool) {
    if !c.known() { return 0,false }
    return c.nThreads.GetQualified(func()(int32,bool) {
        if c.threadPoolSize.IsDefined() { return c.threadPoolSize.Get(),true }
        w:=c.effects
        if w.DefaultContextCompanion==nil || !w.DefaultContextCompanion() || w.MinNumberOfThreads==nil { return 0,false }
        minimum,known:=w.MinNumberOfThreads()
        if !known || minimum!=3 || w.RuntimeClass==nil || !w.RuntimeClass() || w.RuntimeGetRuntime==nil { return 0,false }
        runtime,known:=w.RuntimeGetRuntime()
        if !known || w.RuntimeAvailableProcessors==nil { return 0,false }
        count,known:=w.RuntimeAvailableProcessors(runtime)
        if !known || w.MathClass==nil || !w.MathClass() { return 0,false }
        if minimum>=count { return minimum,true }
        return count,true
    },func(int32)bool{return c.known()})
}
func(c *ScopedSourceVerificationContext) sourceThreadStackSize()(int64,bool) {
    if !c.known() { return 0,false }
    return c.threadStackSize.GetQualified(func()(int64,bool){return 128*1024*1024,true},func(int64)bool{return c.known()})
}

type ScopedSourceVerificationThreadFactory struct {
    self *ScopedSourceVerificationThreadFactory
    context *ScopedSourceVerificationContext
    count any
}
func(c *ScopedSourceVerificationContext) newSourceThreadFactory()(*ScopedSourceVerificationThreadFactory,bool) {
    w:=c.effects
    if w.ThreadFactoryClass==nil || !w.ThreadFactoryClass() { return nil,false }
    factory:=&ScopedSourceVerificationThreadFactory{context:c}; factory.self=factory
    if w.AtomicIntegerClass==nil || !w.AtomicIntegerClass() || w.AtomicInteger==nil { return nil,false }
    count,known:=w.AtomicInteger(1)
    if !known || count==nil { return nil,false }
    factory.count=count
    return factory,true
}
func(f *ScopedSourceVerificationThreadFactory) NewThread(runnable any)(any,bool) {
    if f==nil || f.self!=f || !f.context.known() || f.count==nil { return nil,false }
    c:=f.context; w:=c.effects
    if w.ThreadName==nil || w.AtomicIntegerGetAndIncrement==nil { return nil,false }
    name,known:=w.ThreadName(c.threadNamePrefix,func()(int32,bool){return w.AtomicIntegerGetAndIncrement(f.count)})
    if !known || w.ThreadClass==nil || !w.ThreadClass() { return nil,false }
    stack,known:=c.sourceThreadStackSize()
    if !known || w.Thread==nil { return nil,false }
    return w.Thread(nil,runnable,name,stack)
}

func(c *ScopedSourceVerificationContext) sourceExecutorService()(any,bool) {
    if !c.known() { return nil,false }
    return c.service.GetQualified(func()(any,bool) {
        w:=c.effects
        n,known:=c.sourceNThreads()
        if !known { return nil,false }
        factory,known:=c.newSourceThreadFactory()
        if !known || w.ExecutorsClass==nil || !w.ExecutorsClass() || w.NewFixedThreadPool==nil { return nil,false }
        return w.NewFixedThreadPool(n,factory)
    },func(v any)bool{return c.known()&&v!=nil})
}

// Selected nonnull ExecutionContextImpl with ExecutionContextExecutorService
// anonymous subclass; original executor and reporter fields retained.
type ScopedSourceExecutorContext struct {
    self *ScopedSourceExecutorContext
    executor any
    reporter any
    effects *ScopedSourceVerificationContextEffects
}
func(c *ScopedSourceExecutorContext) known()bool {
    return c!=nil && c.self==c && c.executor!=nil && c.effects!=nil
}
func(c *ScopedSourceVerificationContext) sourceExecutorContext()(*ScopedSourceExecutorContext,bool) {
    if !c.known() { return nil,false }
    return c.context.GetQualified(func()(*ScopedSourceExecutorContext,bool) {
        w:=c.effects
        if w.ExecutionContextCompanion==nil || !w.ExecutionContextCompanion() { return nil,false }
        es,known:=c.sourceExecutorService()
        if !known || w.DefaultReporter==nil { return nil,false }
        reporter,known:=w.DefaultReporter()
        if !known || w.ExecutionContextImplCompanion==nil || !w.ExecutionContextImplCompanion() || es==nil || w.ExecutionContextExecutorServiceClass==nil || !w.ExecutionContextExecutorServiceClass() { return nil,false }
        impl:=&ScopedSourceExecutorContext{executor:es,reporter:reporter,effects:w}; impl.self=impl
        if w.RequireExecutor==nil || !w.RequireExecutor(es) || w.InitExecutorServiceParents==nil || !w.InitExecutorServiceParents(impl) { return nil,false }
        return impl,true
    },func(v *ScopedSourceExecutorContext)bool{return v.known()&&v.effects==c.effects})
}

// ExecutionContext.prepare default returns this. Both original selected
// DefaultVerificationExecutionContext and DefaultGobraExecutionContext
// inherit that method unchanged; same actual subclass receiver retained.
func(c *ScopedSourceVerificationContext) Prepare()(any,bool) {
    if !c.known() { return nil,false }
    return c.actualSelf,true
}
func(c *ScopedSourceVerificationContext) Execute(runnable any)(sourceoption.Option[any],bool) {
    context,known:=c.sourceExecutorContext()
    if !known || context.effects.ExecutorExecute==nil { return sourceoption.Option[any]{},false }
    return context.effects.ExecutorExecute(context.executor,runnable)
}
func(c *ScopedSourceVerificationContext) ReportFailure(cause any)(sourceoption.Option[any],bool) {
    context,known:=c.sourceExecutorContext()
    if !known || context.effects.ReporterApply==nil { return sourceoption.Option[any]{},false }
    return context.effects.ReporterApply(context.reporter,cause)
}
