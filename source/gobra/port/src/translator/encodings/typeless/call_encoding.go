// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/typeless/CallEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// The hooks take combinators.Context, as TypeEncoding declares them; the lookups and the translation of
// subterms use the full translator context behind it. As upstream, expression and statement do not fall
// back to the super implementation.
package typeless

import (
    "reflect"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util/scalasilver"
	in "gobra-direct/ast/ast_internal"
    frontend "gobra-direct/ast/frontend"
	"gobra-direct/reporting"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// CallEncoding encodes calls of functions and methods, including go calls.
type CallEncoding struct {
	combinators.Encoding
    sourceMode bool // actual selected CallEncoding
}

var _ combinators.Encoding = (*CallEncoding)(nil)

// NewCallEncoding mirrors `new CallEncoding`.
func NewCallEncoding() *CallEncoding{return newCallEncoding(false)}
func NewScopedSourceCallEncoding()*CallEncoding{return newCallEncoding(true)}
func newCallEncoding(sourceMode bool)*CallEncoding{
	e := &CallEncoding{sourceMode:sourceMode}
	e.Encoding = &combinators.EncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

// callContext recovers the complete translator context from the subset that TypeEncoding methods
// take. The translator only ever passes a context.Context; anything else is a violation.
func callContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		gobrautil.Violation("call encoding applied to an incomplete translator context")
	}
	return ctx
}

// callMeta is Scala `val (pos, info, errT) = x.vprMeta`.
func callMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

// callExpressions is Scala `sequence(xs map ctx.expression)`.
func callExpressions[E in.Expr](xs []E, ctx context.Context) util.CodeWriter[[]vpr.Exp] {
	return util.SequenceWriters(mapSeq(xs, func(x E) util.CodeWriter[vpr.Exp] { return ctx.Expression(x) }))
}

// Actual marked internal Vector.map(ctx.expression) then Vector
// Writer.sequence, not a receipt recreated from translated slices.
func sourceCallExpressions[E in.Expr](xs in.SourceDesugarResultVector[E],ctx context.Context)util.CodeWriter[in.SourceDesugarResultVector[vpr.Exp]]{
    ws:=make([]util.CodeWriter[vpr.Exp],xs.Len())
    for i:=range ws{ws[i]=ctx.Expression(xs.At(i))}
    return util.ScopedSourceSequenceWriters(in.NewSourceDesugarResultVectorFromMappedResult(ws))
}

// Expression encodes calls of pure functions and pure methods as Viper function applications.
func (e *CallEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := callContext(leafCtx)
	return func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		switch n := x.(type) {
		case *in.PureFunctionCall:
            if e.sourceMode{return scopedSourcePureFunctionCall(n,ctx),true}
			pos, info, errT := callMeta(n)
			annotatedInfo := util.MaybeAttachReveal(info, n.Reveal)

			resultType := ctx.Typ(n.Typ)

			return util.Map(callExpressions(n.Args, ctx), func(vArgs []vpr.Exp) vpr.Exp {
				return vpr.NewFuncApp(n.Func.Name, vArgs, pos, annotatedInfo, resultType, errT)
			}), true

		case *in.PureMethodCall:
            if e.sourceMode{return scopedSourcePureMethodCall(n,ctx),true}
			pos, info, errT := callMeta(n)
			annotatedInfo := util.MaybeAttachReveal(info, n.Reveal)

			resultType := ctx.Typ(n.Typ)

			return util.FlatMap(ctx.Expression(n.Recv), func(vRecv vpr.Exp) util.CodeWriter[vpr.Exp] {
				return util.Map(callExpressions(n.Args, ctx), func(vArgs []vpr.Exp) vpr.Exp {
					return vpr.NewFuncApp(n.Meth.UniqueName, rt.Prepend(vRecv, vArgs), pos, annotatedInfo, resultType, errT)
				})
			}), true
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}
}

// Actual selected CallEncoding.scala24–47: both pure call
// extractors capture all first-list operands before metadata. Keep
// reveal annotation and result type demand before child Writers;
// source app val-binding map then a separate final yield map.
type sourcePureCallBinding struct{args []vpr.Exp; app *vpr.FuncApp}
type sourcePureRetainedCallBinding struct{
    args in.SourceDesugarResultVector[vpr.Exp]
    app *vpr.FuncApp
}

func scopedSourcePureFunctionCall(n *in.PureFunctionCall,ctx context.Context)util.CodeWriter[vpr.Exp]{
    func_,args,typ,reveal:=n.Func,n.Args,n.Typ,n.Reveal
    if n.ScopedSourceCallArgsMarked(){return sourcePureFunctionCallRetained(n,func_,typ,reveal,ctx)}
    pos,info,errT:=callMeta(n)
    annotatedInfo:=util.ScopedSourceMaybeAttachReveal(info,reveal)
    resultType:=ctx.Typ(typ)
    app:=util.Map(callExpressions(args,ctx),func(vArgs []vpr.Exp)sourcePureCallBinding{
        name:=func_.Name
        // Actual Writer.sequence returns Vector via map/unzip. Only
        // this selected producer may bind the source occurrence. For
        // an unqualified shape retain the previous constructor without
        // a source witness; GoCall will refuse if it later demands it.
        if vector,known:=vpr.ScopedSourceFuncAppWriterVector(vArgs);known{
            if got,known:=vpr.ScopedSourceNewFuncAppVector(name,vector,pos,annotatedInfo,resultType,errT);known{
                return sourcePureCallBinding{vArgs,got}
            }
        }
        return sourcePureCallBinding{vArgs,vpr.NewFuncApp(name,vArgs,pos,annotatedInfo,resultType,errT)}
    })
    return util.Map(app,func(b sourcePureCallBinding)vpr.Exp{return b.app})
}
func scopedSourcePureMethodCall(n *in.PureMethodCall,ctx context.Context)util.CodeWriter[vpr.Exp]{
    recv,meth,args,typ,reveal:=n.Recv,n.Meth,n.Args,n.Typ,n.Reveal
    if n.ScopedSourceCallArgsMarked(){return sourcePureMethodCallRetained(n,recv,meth,typ,reveal,ctx)}
    pos,info,errT:=callMeta(n)
    annotatedInfo:=util.ScopedSourceMaybeAttachReveal(info,reveal)
    resultType:=ctx.Typ(typ)
    return util.FlatMap(ctx.Expression(recv),func(vRecv vpr.Exp)util.CodeWriter[vpr.Exp]{
        app:=util.Map(callExpressions(args,ctx),func(vArgs []vpr.Exp)sourcePureCallBinding{
            name:=meth.UniqueName
            // Original vRecv +: vArgs prepends to the actual Vector
            // sequence result, not an arbitrary Args slice projection.
            if vector,known:=vpr.ScopedSourceFuncAppWriterVector(vArgs);known{
                if prefixed,known:=vector.Prepend(vRecv);known{
                    if got,known:=vpr.ScopedSourceNewFuncAppVector(name,prefixed,pos,annotatedInfo,resultType,errT);known{
                        return sourcePureCallBinding{vArgs,got}
                    }
                }
            }
            return sourcePureCallBinding{vArgs,vpr.NewFuncApp(name,rt.Prepend(vRecv,vArgs),pos,annotatedInfo,resultType,errT)}
        })
        return util.Map(app,func(b sourcePureCallBinding)vpr.Exp{return b.app})
    })
}

// Statement encodes calls of functions and methods as Viper method calls, and go calls as an exhale of
// the callee's precondition.
func (e *CallEncoding) Statement(leafCtx combinators.Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	ctx := callContext(leafCtx)
	return func(x in.Stmt) (util.CodeWriter[vpr.Stmt], bool) {
		switch n := x.(type) {
		case *in.FunctionCall:
            if e.sourceMode{return scopedSourceFunctionCall(n,ctx),true}
			return util.FlatMap(callExpressions(n.Args, ctx), func(vArgss []vpr.Exp) util.CodeWriter[vpr.Stmt] {
				return translateCall(n, n.Func.Name, vArgss, n.Targets, ctx)
			}), true

		case *in.MethodCall:
            if e.sourceMode{return scopedSourceMethodCall(n,ctx),true}
			return util.FlatMap(ctx.Expression(n.Recv), func(vRecv vpr.Exp) util.CodeWriter[vpr.Stmt] {
				return util.FlatMap(callExpressions(n.Args, ctx), func(vArgss []vpr.Exp) util.CodeWriter[vpr.Stmt] {
					return translateCall(n, n.Meth.UniqueName, rt.Prepend(vRecv, vArgss), n.Targets, ctx)
				})
			}), true

		case *in.GoFunctionCall:
            if e.sourceMode{return scopedSourceGoFunctionCall(n,ctx),true}
			pos, info, errT := callMeta(n)
			funcM := ctx.LookupFunction(n.Func)
			return translateGoCall(funcM.GetPres(), funcM.GetArgs(), n.Args, ctx, pos, info, errT), true

		case *in.GoMethodCall:
            if e.sourceMode{return scopedSourceGoMethodCall(n,ctx),true}
			pos, info, errT := callMeta(n)
			methM := ctx.LookupMethod(n.Meth)
			return translateGoCall(methM.GetPres(), rt.Prepend(methM.GetReceiver(), methM.GetArgs()), rt.Prepend(n.Recv, n.Args), ctx, pos, info, errT), true
		}
		return util.CodeWriter[vpr.Stmt]{}, false
	}
}

// Actual selected CallEncoding.scala53–83. These source extractors
// bind all operands before metadata and any child translation. The
// method/function name is demanded only at the later MethodCall
// constructor after target substitutions and local Writer demand.
func scopedSourceFunctionCall(n *in.FunctionCall,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    targets,func_,args:=n.Targets,n.Func,n.Args
    pos,info,errT:=callMeta(n)
    return util.FlatMap(callExpressions(args,ctx),func(vArgss []vpr.Exp)util.CodeWriter[vpr.Stmt]{
        return scopedSourceCallTargets(targets,ctx,pos,info,errT,
            func()string{return func_.Name},func()[]vpr.Exp{return vArgss})
    })
}
func scopedSourceMethodCall(n *in.MethodCall,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    targets,recv,meth,args:=n.Targets,n.Recv,n.Meth,n.Args
    if n.ScopedSourceCallVectorsMarked(){
        targetVector,argVector,known:=n.ScopedSourceCallVectors()
        if !known{panic(sourceCallVectorUnavailable{})}
        pos,info,errT:=callMeta(n)
        return util.FlatMap(ctx.Expression(recv),func(vRecv vpr.Exp)util.CodeWriter[vpr.Stmt]{
            return util.FlatMap(sourceCallExpressions(argVector,ctx),func(vArgss in.SourceDesugarResultVector[vpr.Exp])util.CodeWriter[vpr.Stmt]{
                vTargets:=sourceCallExpressions(targetVector,ctx)
                return scopedSourceCallVectorTargets(vTargets,ctx,pos,info,errT,
                    func()string{return meth.UniqueName},vRecv,vArgss)
            })
        })
    }
    pos,info,errT:=callMeta(n)
    return util.FlatMap(ctx.Expression(recv),func(vRecv vpr.Exp)util.CodeWriter[vpr.Stmt]{
        return util.FlatMap(callExpressions(args,ctx),func(vArgss []vpr.Exp)util.CodeWriter[vpr.Stmt]{
            return scopedSourceCallTargets(targets,ctx,pos,info,errT,
                func()string{return meth.UniqueName},func()[]vpr.Exp{return rt.Prepend(vRecv,vArgss)})
        })
    })
}

type sourceCallVectorUnavailable struct{}
func(sourceCallVectorUnavailable)Error()string{return "actual source MethodCall vectors unavailable"}

// Actual selected MethodCall target suffix, CallEncoding.scala65–83,126–135.
// Keep both fresh nested tuples, the source Option and both completed
// unzips. The final Silver constructor boundary remains deliberately
// unmarked until it can consume these exact source owners.
type sourceCallAuxTarget struct{decl *vpr.LocalVarDecl;ass vpr.AbstractAssign}
type sourceCallTargetPair struct{used *vpr.LocalVar;aux frontend.SourceAstOption[*sourceCallAuxTarget]}
type sourceCallTargetsUnzip struct{
    used in.SourceDesugarResultVector[*vpr.LocalVar]
    options in.SourceDesugarResultVector[frontend.SourceAstOption[*sourceCallAuxTarget]]
}
type sourceCallAuxUnzip struct{
    decls in.SourceDesugarResultVector[*vpr.LocalVarDecl]
    assignments in.SourceDesugarResultVector[vpr.AbstractAssign]
}
func scopedSourceCallVectorTargets(writer util.CodeWriter[in.SourceDesugarResultVector[vpr.Exp]],ctx context.Context,pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo,
    name func()string,recv vpr.Exp,args in.SourceDesugarResultVector[vpr.Exp])util.CodeWriter[vpr.Stmt]{
    type binding struct{
        original in.SourceDesugarResultVector[vpr.Exp]
        targets *sourceCallTargetsUnzip
        auxiliary *sourceCallAuxUnzip
    }
    mapped:=util.Map(writer,func(vTargets in.SourceDesugarResultVector[vpr.Exp])binding{
        pairs:=make([]*sourceCallTargetPair,vTargets.Len())
        for i:=range pairs{
            used,decl,ass:=viperTarget(vTargets.At(i),ctx)
            var aux frontend.SourceAstOption[*sourceCallAuxTarget]
            if decl==nil{aux=frontend.NewSourceAstNone[*sourceCallAuxTarget]()}else{
                aux=frontend.NewSourceAstSome(&sourceCallAuxTarget{decl,ass})
            }
            pairs[i]=&sourceCallTargetPair{used,aux}
        }
        pairVector:=in.NewSourceDesugarResultVectorFromMappedResult(pairs)
        used:=make([]*vpr.LocalVar,pairVector.Len())
        options:=make([]frontend.SourceAstOption[*sourceCallAuxTarget],pairVector.Len())
        for i:=range used{p:=pairVector.At(i);used[i],options[i]=p.used,p.aux}
        first:=&sourceCallTargetsUnzip{in.NewSourceDesugarResultVectorFromMappedResult(used),in.NewSourceDesugarResultVectorFromMappedResult(options)}
        var flat []*sourceCallAuxTarget
        for i:=0;i<first.options.Len();i++{o:=first.options.At(i);if o.IsDefined(){flat=append(flat,o.Get())}}
        flattened:=in.NewSourceDesugarResultVectorFromMappedResult(flat)
        decls:=make([]*vpr.LocalVarDecl,flattened.Len())
        assignments:=make([]vpr.AbstractAssign,flattened.Len())
        for i:=range decls{p:=flattened.At(i);decls[i],assignments[i]=p.decl,p.ass}
        second:=&sourceCallAuxUnzip{in.NewSourceDesugarResultVectorFromMappedResult(decls),in.NewSourceDesugarResultVectorFromMappedResult(assignments)}
        return binding{vTargets,first,second}
    })
    return util.FlatMap(mapped,func(b binding)util.CodeWriter[vpr.Stmt]{
        // Compatibility projections at unmigrated varargs/constructors.
        declarations:=make([]vpr.Declaration,b.auxiliary.decls.Len())
        for i:=range declarations{declarations[i]=b.auxiliary.decls.At(i)}
        return util.FlatMap(util.CodeLocal(declarations...),func(util.Unit)util.CodeWriter[vpr.Stmt]{
            methodName:=name()
            // Actual source +: is a fresh outer Vector, before reading
            // used targets. Wider radix backing remains unqualified.
            values:=make([]vpr.Exp,args.Len()+1)
            values[0]=recv
            for i:=1;i<len(values);i++{values[i]=args.At(i-1)}
            vArgs:=in.NewSourceDesugarResultVectorFromMappedResult(values)
            call,known:=vpr.ScopedSourceNewMethodCallVectors(methodName,vArgs.SourceEffects(),b.targets.used.SourceEffects(),pos,info,errT)
            if !known{panic(sourceCallVectorUnavailable{})}
            type writeBinding struct{u util.Unit;assignToTargets *vpr.Seqn}
            written:=util.Map(util.CodeWrite(call),func(u util.Unit)writeBinding{
                seqn,known:=vpr.ScopedSourceNewMethodBackAssignments(b.auxiliary.assignments.SourceEffects(),pos,info,errT)
                if !known{panic(sourceCallVectorUnavailable{})}
                return writeBinding{u,seqn}
            })
            return util.Map(written,func(w writeBinding)vpr.Stmt{return w.assignToTargets})
        })
    })
}

// Common exactly identical source suffix after the function/method
// argument generators. Preserve complete map(viperTarget), then unzip,
// then Option.flatten, then second unzip; the local tuple/option
// projections never escape or assert Scala occurrence identity.
func scopedSourceCallTargets(targets []*in.LocalVar,ctx context.Context,pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo,
    name func()string,args func()[]vpr.Exp)util.CodeWriter[vpr.Stmt]{
    return scopedSourceCallTargetsFromWriter(callExpressions(targets,ctx),ctx,pos,info,errT,name,args)
}
func scopedSourceCallTargetsFromWriter(vTargetsWriter util.CodeWriter[[]vpr.Exp],ctx context.Context,pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo,
    name func()string,args func()[]vpr.Exp)util.CodeWriter[vpr.Stmt]{
    type auxTarget struct{decl *vpr.LocalVarDecl; ass vpr.AbstractAssign}
    type optionalAux struct{defined bool; value auxTarget}
    type targetResult struct{used *vpr.LocalVar; aux optionalAux}
    type targetBinding struct{
        original []vpr.Exp
        used []*vpr.LocalVar
        aux []optionalAux
        declarations []vpr.Declaration
        assignments []vpr.Stmt
    }
    binding:=util.Map(vTargetsWriter,func(vTargets []vpr.Exp)targetBinding{
        mapped:=make([]targetResult,len(vTargets))
        for i,vTarget:=range vTargets{
            used,decl,ass:=viperTarget(vTarget,ctx)
            mapped[i]=targetResult{used,optionalAux{decl!=nil,auxTarget{decl,ass}}}
        }
        used:=make([]*vpr.LocalVar,len(mapped))
        options:=make([]optionalAux,len(mapped))
        for i,r:=range mapped{used[i],options[i]=r.used,r.aux}
        var flattened []auxTarget
        for _,option:=range options{if option.defined{flattened=append(flattened,option.value)}}
        declarations:=make([]vpr.Declaration,len(flattened))
        assignments:=make([]vpr.Stmt,len(flattened))
        for i,r:=range flattened{declarations[i],assignments[i]=r.decl,r.ass}
        return targetBinding{vTargets,used,options,declarations,assignments}
    })
    return util.FlatMap(binding,func(b targetBinding)util.CodeWriter[vpr.Stmt]{
        return util.FlatMap(util.CodeLocal(b.declarations...),func(util.Unit)util.CodeWriter[vpr.Stmt]{
            // Source constructor first list reads name before args.
            methodName,vArgs:=name(),args()
            call:=vpr.NewMethodCall(methodName,vArgs,b.used,pos,info,errT)
            type writeBinding struct{u util.Unit; assignToTargets *vpr.Seqn}
            written:=util.Map(util.CodeWrite(call),func(u util.Unit)writeBinding{
                return writeBinding{u,vpr.NewSeqn(b.assignments,nil,pos,info,errT)}
            })
            return util.Map(written,func(w writeBinding)vpr.Stmt{return w.assignToTargets})
        })
    })
}

// translateCall is the part that the function call and method call cases of statement share: it
// translates the targets, after the arguments, and emits the Viper method call.
func translateCall(call in.Stmt, methodName string, vArgss []vpr.Exp, targets []*in.LocalVar, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	pos, info, errT := callMeta(call)
	return util.FlatMap(callExpressions(targets, ctx), func(vTargets []vpr.Exp) util.CodeWriter[vpr.Stmt] {
		// vTargets can be field-accesses, but a MethodCall in Viper requires variables as targets.
		// Therefore, we introduce auxiliary variables and
		// add an assignment from the auxiliary variables to the actual targets
		vUsedTargets := make([]*vpr.LocalVar, len(vTargets))
		var auxTargetDecls []vpr.Declaration
		var backAssignments []vpr.Stmt
		for i, vTarget := range vTargets {
			used, decl, ass := viperTarget(vTarget, ctx)
			vUsedTargets[i] = used
			if decl != nil {
				auxTargetDecls = append(auxTargetDecls, decl)
				backAssignments = append(backAssignments, ass)
			}
		}
		return util.FlatMap(util.CodeLocal(auxTargetDecls...), func(util.Unit) util.CodeWriter[vpr.Stmt] {
			return util.Map(util.CodeWrite(vpr.NewMethodCall(methodName, vArgss, vUsedTargets, pos, info, errT)), func(util.Unit) vpr.Stmt {
				return vpr.NewSeqn(backAssignments, nil, pos, info, errT)
			})
		})
	})
}

// Actual source GoCall extractor operands are captured before metadata
// and source lookup. These are the same retained Context member queries.
func scopedSourceGoFunctionCall(n *in.GoFunctionCall,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    func_,args:=n.Func,n.Args
    pos,info,errT:=callMeta(n)
    funcM:=ctx.LookupFunction(func_)
    return scopedSourceTranslateGoCall(funcM.GetPres(),funcM.GetArgs(),args,ctx,pos,info,errT)
}
func scopedSourceGoMethodCall(n *in.GoMethodCall,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    recv,meth,args:=n.Recv,n.Meth,n.Args
    pos,info,errT:=callMeta(n)
    methM:=ctx.LookupMethod(meth)
    return scopedSourceTranslateGoCall(methM.GetPres(),rt.Prepend(methM.GetReceiver(),methM.GetArgs()),rt.Prepend(recv,args),ctx,pos,info,errT)
}

// CallEncoding.scala103–123 uses (funcArgs zip vArgss).toMap, then
// Silver Ast.scala160–162 replace(map). Retain the actual Scala immutable
// Map factory/ordered builder and independently admitted Silver Exp product
// family. Arbitrary sequence/map/extension-bearing Exp keys and traversal
// remain explicit technical gates, never native Go interface equality.
type sourceGoCallSubstitutionMap = scalachamp.Map[vpr.Exp,vpr.Node]

// Reference identity only, never source product equality. Actual source
// Exp/Node carriers here are non-nil pointer occurrences; all others refuse.
// The retained MapBuilder path does not demand the value identity callback.
func sourceGoCallNodeSame(a,b vpr.Node)(bool,bool){
    x,y:=reflect.ValueOf(a),reflect.ValueOf(b)
    if !x.IsValid()||!y.IsValid()||x.Kind()!=reflect.Pointer||y.Kind()!=reflect.Pointer||x.IsNil()||y.IsNil(){return false,false}
    // Retained actual constructor ownership is required; a copied native
    // struct must not silently stand in for the source occurrence.
    bound:=func(n vpr.Node,v reflect.Value)bool{
        owner,ok:=n.(interface{Self()any});if !ok{return false}
        actual:=reflect.ValueOf(owner.Self())
        return actual.IsValid()&&actual.Type()==v.Type()&&!actual.IsNil()&&actual.Pointer()==v.Pointer()
    }
    if !bound(a,x)||!bound(b,y){return false,false}
    return x.Type()==y.Type()&&x.Pointer()==y.Pointer(),true
}

func sourceGoCallSubstitutions(formals,actuals []vpr.Exp)sourceGoCallSubstitutionMap{
    length:=len(formals)
    if len(actuals)<length{length=len(actuals)}
    pairs:=make([]rt.Tuple2[vpr.Exp,vpr.Node],length)
    for i:=range pairs{pairs[i]=rt.T2[vpr.Exp,vpr.Node](formals[i],actuals[i])}
    keys,known:=scalachamp.NewOps(scalasilver.SourceGoCallExpHash,scalasilver.SourceGoCallExpEqual,scalasilver.SourceGoCallExpSame)
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"source GoCall substitution key domain"})}
    ops,known:=scalachamp.NewMapOps(keys,sourceGoCallNodeSame)
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"source GoCall substitution value domain"})}
    builder,known:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory)
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"source GoCall substitution Map builder"})}
    for _,pair:=range pairs{
        // Compact Map1–4 inserts before demanding hashCode; admit only
        // the actual selected source Exp product domain without forcing
        // a hash or comparing distinct keys at this earlier stage.
        if !scalasilver.SourceGoCallExpAdmitted(pair.F1){panic(in.ScopedLookupTableUnavailable{Stage:"source GoCall unadmitted Silver Exp substitution key"})}
        if _,known:=sourceGoCallNodeSame(pair.F1,pair.F1);!known{panic(in.ScopedLookupTableUnavailable{Stage:"source GoCall substitution key occurrence"})}
        if _,known:=sourceGoCallNodeSame(pair.F2,pair.F2);!known{panic(in.ScopedLookupTableUnavailable{Stage:"source GoCall substitution value occurrence"})}
        if !builder.Add(pair.F1,pair.F2){panic(in.ScopedLookupTableUnavailable{Stage:"source GoCall substitution Map.toMap add"})}
    }
    return builder.Result()
}

func sourceGoCallReplace(p vpr.Exp,substitutions sourceGoCallSubstitutionMap)vpr.Exp{
    // Actual empty-map identity and selected finite Innermost strategy,
    // including source ClassTag rule, child demands, withChildren equality,
    // selected constructor metadata, and changed root InitProperties.
    result,known:=scalasilver.SourceGoCallReplaceExp(p,substitutions)
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"source GoCall unadmitted Silver Exp replace traversal or product"})}
    return result
}

func scopedSourceTranslateGoCall(pre []in.Assertion,formalParams []*in.ParameterIn,args []in.Expr,ctx context.Context,
    pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)util.CodeWriter[vpr.Stmt]{
    gobrautil.ViolationCondition(len(args)==len(formalParams),func()string{
        return "number of passed arguments must match number of expected arguments"
    })
    type substitutionBinding struct{formals []vpr.Exp; substitutions sourceGoCallSubstitutionMap}
    type preBinding struct{preCond,instance []vpr.Exp; and vpr.Exp; exhale *vpr.Exhale}
    return util.FlatMap(callExpressions(args,ctx),func(vArgss []vpr.Exp)util.CodeWriter[vpr.Stmt]{
        substitutions:=util.Map(callExpressions(formalParams,ctx),func(funcArgs []vpr.Exp)substitutionBinding{
            return substitutionBinding{funcArgs,sourceGoCallSubstitutions(funcArgs,vArgss)}
        })
        return util.FlatMap(substitutions,func(b substitutionBinding)util.CodeWriter[vpr.Stmt]{
            conditions:=util.Map(util.SequenceWriters(mapSeq(pre,ctx.Assertion)),func(preCond []vpr.Exp)preBinding{
                preCondInstance:=mapSeq(preCond,func(p vpr.Exp)vpr.Exp{return sourceGoCallReplace(p,b.substitutions)})
                and:=util.BigAnd(preCondInstance,pos,info,errT)
                exhale:=vpr.NewExhale(and,pos,info,errT)
                return preBinding{preCond,preCondInstance,and,exhale}
            })
            return util.FlatMap(conditions,func(c preBinding)util.CodeWriter[vpr.Stmt]{
                // Original partial function ExhaleFailed(Source(info),_,_)
                // deliberately has no CausedBy guard.
                w:=util.CodeErrorT(func(e vpr.VerificationError)(reporting.VerificationError,bool){
                    failed,ok:=e.(*vpr.ExhaleFailed)
                    if !ok{return nil,false}
                    info,ok:=reporting.Source(failed.OffendingNode())
                    if !ok{return nil,false}
                    return reporting.NewPreconditionError(info).DueTo(reporting.NewGoCallPreconditionReason(info)),true
                })
                return util.Map(w,func(util.Unit)vpr.Stmt{return c.exhale})
            })
        })
    })
}

// translateGoCall translates a go call to a function or method with pre-condition `pre` which is
// parameterized by formal parameters `formalParams` and is instantiated with `args`.
func translateGoCall(
	pre []in.Assertion,
	formalParams []*in.ParameterIn,
	args []in.Expr,
	ctx context.Context,
	pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo,
) util.CodeWriter[vpr.Stmt] {
	gobrautil.ViolationCondition(len(args) == len(formalParams), func() string {
		return "number of passed arguments must match number of expected arguments"
	})

	return util.FlatMap(callExpressions(args, ctx), func(vArgss []vpr.Exp) util.CodeWriter[vpr.Stmt] {
		return util.FlatMap(callExpressions(formalParams, ctx), func(funcArgs []vpr.Exp) util.CodeWriter[vpr.Stmt] {
			pairs := make([]rt.Tuple2[vpr.Exp, vpr.Node], len(funcArgs))
			for i, funcArg := range funcArgs {
				pairs[i] = rt.T2[vpr.Exp, vpr.Node](funcArg, vArgss[i])
			}
			substitutions := rt.MapOf(pairs...)
			return util.FlatMap(util.SequenceWriters(mapSeq(pre, ctx.Assertion)), func(preCond []vpr.Exp) util.CodeWriter[vpr.Stmt] {
				preCondInstance := mapSeq(preCond, func(p vpr.Exp) vpr.Exp {
					return rt.As[vpr.Exp](vpr.Node_Replace2(p, substitutions))
				})
				and := util.BigAnd(preCondInstance, pos, info, errT)
				exhale := vpr.NewExhale(and, pos, info, errT)
				// As upstream, the transformer does not check that the error is caused by this exhale.
				return util.Map(util.CodeErrorT(func(e vpr.VerificationError) (reporting.VerificationError, bool) {
					failed, ok := e.(*vpr.ExhaleFailed)
					if !ok {
						return nil, false
					}
					info, ok := reporting.Source(failed.OffendingNode())
					if !ok {
						return nil, false
					}
					return reporting.NewPreconditionError(info).DueTo(reporting.NewGoCallPreconditionReason(info)), true
				}), func(util.Unit) vpr.Stmt { return exhale })
			})
		})
	})
}

// viperTarget returns the variable that is used as target of a Viper method call for x. If x is not a
// variable itself, then the declaration of the variable and its assignment to x are returned as well;
// otherwise, both are nil.
func viperTarget(x vpr.Exp, ctx context.Context) (*vpr.LocalVar, *vpr.LocalVarDecl, vpr.AbstractAssign) {
	if v, ok := x.(*vpr.LocalVar); ok {
		return v, nil, nil
	}
	name, ok := ctx.FreshNames().Next()
	if !ok {
		gobrautil.Violation("fresh name iterator exhausted")
	}
	decl := vpr.NewLocalVarDecl(name, x.Typ(), x.Pos(), x.Info(), x.ErrT())
	ass := util.ValueAssign(x, decl.LocalVar(), x.Pos(), x.Info(), x.ErrT())
	return decl.LocalVar(), decl, ass
}

// Actual selected marked pure call writer result flows directly into
// Silver's source Vector owner; no native []Exp proxy inference.
func sourcePureFunctionCallRetained(n *in.PureFunctionCall,func_ *in.FunctionProxy,typ in.Type,reveal bool,ctx context.Context)util.CodeWriter[vpr.Exp]{
    args,known:=n.ScopedSourceCallArgs()
    if !known{panic(sourceCallVectorUnavailable{})}
    pos,info,errT:=callMeta(n)
    annotatedInfo:=util.ScopedSourceMaybeAttachReveal(info,reveal)
    resultType:=ctx.Typ(typ)
    app:=util.Map(sourceCallExpressions(args,ctx),func(vArgs in.SourceDesugarResultVector[vpr.Exp])*sourcePureRetainedCallBinding{
        name:=func_.Name
        actual,known:=vpr.ScopedSourceFuncAppFromWriterVector(vArgs.SourceEffects())
        if !known{panic(sourceCallVectorUnavailable{})}
        value,known:=vpr.ScopedSourceNewFuncAppVector(name,actual,pos,annotatedInfo,resultType,errT)
        if !known{panic(sourceCallVectorUnavailable{})}
        return &sourcePureRetainedCallBinding{vArgs,value}
    })
    return util.Map(app,func(b *sourcePureRetainedCallBinding)vpr.Exp{return b.app})
}
func sourcePureMethodCallRetained(n *in.PureMethodCall,recv in.Expr,meth *in.MethodProxy,typ in.Type,reveal bool,ctx context.Context)util.CodeWriter[vpr.Exp]{
    args,known:=n.ScopedSourceCallArgs()
    if !known{panic(sourceCallVectorUnavailable{})}
    pos,info,errT:=callMeta(n)
    annotatedInfo:=util.ScopedSourceMaybeAttachReveal(info,reveal)
    resultType:=ctx.Typ(typ)
    return util.FlatMap(ctx.Expression(recv),func(vRecv vpr.Exp)util.CodeWriter[vpr.Exp]{
        app:=util.Map(sourceCallExpressions(args,ctx),func(vArgs in.SourceDesugarResultVector[vpr.Exp])*sourcePureRetainedCallBinding{
            name:=meth.UniqueName
            actual,known:=vpr.ScopedSourceFuncAppFromWriterVector(vArgs.SourceEffects())
            if !known{panic(sourceCallVectorUnavailable{})}
            prefixed,known:=actual.Prepend(vRecv)
            if !known{panic(sourceCallVectorUnavailable{})}
            value,known:=vpr.ScopedSourceNewFuncAppVector(name,prefixed,pos,annotatedInfo,resultType,errT)
            if !known{panic(sourceCallVectorUnavailable{})}
            return &sourcePureRetainedCallBinding{vArgs,value}
        })
        return util.Map(app,func(b *sourcePureRetainedCallBinding)vpr.Exp{return b.app})
    })
}
