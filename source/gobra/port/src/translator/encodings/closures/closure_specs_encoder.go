// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/closures/ClosureSpecsEncoder.scala.
//
// Translation notes:
//   - vpr is the flat Go package of the Viper port, gobra-direct/viper/silver (AST, verifier errors and
//     reasons).
//   - Scala `Map[vpr.Type, Int]` is an rt.Map, which has Scala key equality and is insertion-ordered.
//   - Proxies are case classes: sets of them are keyed by class and name (proxyKey). `s"$func"` prints the
//     proxy, which is its name.
//   - in.ClosureSpec.Func retains the actual source proxy interface value.
//   - The parameters of closureImplements$... are declared by ascending index, the order in which
//     closureImplementsExpression passes them (Scala iterates a Map there, which is ordered by insertion
//     up to four entries and unspecified beyond).
package closures

import (
	"reflect"
	"sort"
	"strconv"
	"strings"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/reporting"
    "gobra-direct/viper/deps/scalachamp"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// capturedVar is one element of Scala Vector[(in.Expr, in.Parameter.In)]: the pointer to the captured
// variable and the in-parameter of the function literal that stands for it. The AST port spells the
// pair struct{ F0 in.Expr; F1 *in.ParameterIn }; this alias names it.
type capturedVar = struct {
	F0 in.Expr
	F1 *in.ParameterIn
}

// specOrigin is one entry of Scala Map[Source.AbstractOrigin, String].
type specOrigin struct {
	origin reporting.AbstractOrigin
	spec   string
}

// ClosureSpecsEncoder generates the Viper members and domain functions for closure specifications:
// closure getters (closureGet$...), closure calls (closureCall$...) and spec implementations
// (closureImplements$...).
type ClosureSpecsEncoder struct {
    sourceMode bool // actual selected closure diagnostic owner
	// captVarTypeAmount is Scala `private var captVarTypeAmount = Map[vpr.Type, Int]()`: for each Viper
	// type, the maximum number of variables of that type captured by a literal in the package.
	captVarTypeAmount rt.Map[vpr.Type, int]

	// specsSeen is Scala `private var specsSeen: Set[(FunctionMemberOrLitProxy, Set[Int])]`.
	specsSeen map[closureSpecKey]struct{}

	// funcsUsedAsClosures is Scala `private var funcsUsedAsClosures: Set[FunctionMemberOrLitProxy]`.
	funcsUsedAsClosures map[closureProxyKey]struct{}

	genMembers  []util.MemberWriter[vpr.Member]
	genDomFuncs []*vpr.DomainFunc

	// implementAssertionSpecOriginToStr is Scala
	// `private var implementAssertionSpecOriginToStr: Map[Source.AbstractOrigin, String]`.
	implementAssertionSpecOriginToStr []specOrigin
    // Source.scala23–25 actual AbstractOrigin product keys, and
    // ClosureSpecsEncoder.scala323 actual immutable Map.empty.
    // This is separate from the ordinary projected list above.
    sourceSpecOrigins scalachamp.Map[reporting.AbstractOrigin,string]

	// genericFuncType is Scala `private val genericFuncType: in.FunctionT`.
	genericFuncType *in.FunctionT
}

// NewClosureSpecsEncoder constructs the encoder with empty state.
func NewClosureSpecsEncoder() *ClosureSpecsEncoder{return newClosureSpecsEncoder(false)}
func newClosureSpecsEncoder(sourceMode bool)*ClosureSpecsEncoder{
	s:= &ClosureSpecsEncoder{
        sourceMode:sourceMode,
		specsSeen:           map[closureSpecKey]struct{}{},
		funcsUsedAsClosures: map[closureProxyKey]struct{}{},
		genericFuncType:     in.NewFunctionT(nil, nil, theory.RValue),
	}
    if sourceMode{
        // Actual immutable Map.updated, never MapBuilder mutation.
        // Origin value laws are existing reviewed Source product
        // and Position laws. The native value projections do not
        // prove Scala Origin or String reference identity. A hash
        // update demanding either identity therefore refuses.
        keys,ok:=scalachamp.NewOps(reporting.ScopedSourceOriginHash,reporting.ScopedSourceOriginEqual,
            func(reporting.AbstractOrigin,reporting.AbstractOrigin)(bool,bool){return false,false})
        if !ok{panic(&reporting.ScopedSourceCausedByUnavailable{Stage:"closure spec origin map key domain"})}
        ops,ok:=scalachamp.NewMapOps(keys,func(string,string)(bool,bool){return false,false})
        if !ok{panic(&reporting.ScopedSourceCausedByUnavailable{Stage:"closure spec origin map value domain"})}
        s.sourceSpecOrigins,ok=scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)
        if !ok{panic(&reporting.ScopedSourceCausedByUnavailable{Stage:"closure spec origin map empty"})}
    }
    return s
}

// GeneratedDomainFunctions is Scala `def generatedDomainFunctions: Vector[vpr.DomainFunc]`.
func (s *ClosureSpecsEncoder) GeneratedDomainFunctions() []*vpr.DomainFunc { return s.genDomFuncs }

// CaptVarsTypeMap is Scala `def captVarsTypeMap: Map[vpr.Type, Int]`.
func (s *ClosureSpecsEncoder) CaptVarsTypeMap() rt.Map[vpr.Type, int] { return s.captVarTypeAmount }

// Finalize adds every generated member to the program
// (Scala `def finalize(addMemberFn): genMembers foreach { m => addMemberFn(m.res) }`).
func (s *ClosureSpecsEncoder) Finalize(addMemberFn func(vpr.Member)) {
	for _, m := range s.genMembers {
		addMemberFn(m.Res)
	}
}

// closureImplementsExpression encodes spec implementation expressions as calls to the corresponding
// generated domain function.
//
// R[ cl implements spec{params} ] -> closureImplements$[spec]$[idx of params]([cl], [params])
func (s *ClosureSpecsEncoder) closureImplementsExpression(a *in.ClosureImplements, ctx context.Context) util.CodeWriter[vpr.Exp] {
	s.register(a.Spec, false, ctx, a.GetInfo())
	proxy := implementsFunctionProxy(a.Spec, a.GetInfo())
	args := make([]in.Expr, 0, 1+a.Spec.Params.Len())
	args = append(args, a.Closure)
	for _, idx := range sortedParamIndices(a.Spec.Params) {
		value,found := a.Spec.Params.GetAt(idx)
		if !found { panic("source closure param index disappeared") }
		args = append(args, value)
	}
	return ctx.Expression(in.NewDomainFunctionCall(
		proxy,
		args,
		in.NewBoolT(theory.RValue),
		a.GetInfo(),
	))
}

// CallToClosureGetter encodes:
//   - function literal getters
//   - function getters
//
// R[ pure? func funcLitName(_)_ { _ } ] ->
//
//	register spec instance funcLitName{}
//	return closureGet$funcLitName([ pointers to captured vars ])
//
// R[ funcName ] ->
//
//	register spec instance funcName{}
//	return closureGet$funcName()
func (s *ClosureSpecsEncoder) CallToClosureGetter(func_ in.FunctionMemberOrLitProxy, captured []capturedVar, ctx context.Context) util.CodeWriter[vpr.Exp] {
	errorTransformers := s.register(in.NewClosureSpec(func_, in.NewSourceClosureParamMap(nil), func_.GetInfo()), true, ctx, func_.GetInfo())
	proxy := closureGetterFunctionProxy(func_)
	capturedExprs := make([]in.Expr, len(captured))
	for i, c := range captured {
		capturedExprs[i] = c.F0
	}
	exp := ctx.Expression(in.NewPureFunctionCall(
		proxy,
		capturedExprs,
		s.genericFuncType,
		false,
		func_.GetInfo(),
	))
	return attachCodeErrorT(exp, errorTransformers...)
}

// closureCall encodes (non-pure) closure calls.
//
// [ts := cl(args) as spec{params}] -> [ts] := closureCall$[spec]$[idx of params]([cl], [params], [args])
func (s *ClosureSpecsEncoder) closureCall(c *in.ClosureCall, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	s.register(c.Spec, false, ctx, c.Spec.GetInfo())

	call := ctx.Statement(in.NewFunctionCall(c.Targets, closureCallProxy(c.Spec, c.GetInfo()), s.closureCallArgs(c.Closure, c.Args, c.Spec, ctx), c.GetInfo()))
	return util.FlatMap(call, func(callStmt vpr.Stmt) util.CodeWriter[vpr.Stmt] {
		// Scala: call.deepCollect { case methCall: vpr.MethodCall => methCall }.head
		callNode := firstNodeOf[*vpr.MethodCall](callStmt)
		return attachCodeErrorT(util.UnitWriter[util.CodeKind](callStmt), s.doesNotImplementSpecErr(callNode, c.Closure.GetInfo().Tag()))
	})
}

// pureClosureCall encodes pure closure calls.
//
// [cl(args) as spec{params}] -> closureCall$[spec]$[idx of params]([cl], [vars captured by cl], [args + params])
func (s *ClosureSpecsEncoder) pureClosureCall(c *in.PureClosureCall, ctx context.Context) util.CodeWriter[vpr.Exp] {
	s.register(c.Spec, false, ctx, c.Spec.GetInfo())

	call := ctx.Expression(in.NewPureFunctionCall(closureCallProxy(c.Spec, c.GetInfo()), s.closureCallArgs(c.Closure, c.Args, c.Spec, ctx), c.Typ, false, c.GetInfo()))
	return util.FlatMap(call, func(exp vpr.Exp) util.CodeWriter[vpr.Exp] {
		// Scala: exp.deepCollect { case funcApp: vpr.FuncApp => funcApp }.head
		callNode := firstNodeOf[*vpr.FuncApp](exp)
		return attachCodeErrorT(util.UnitWriter[util.CodeKind](exp), s.doesNotImplementSpecErr(callNode, c.Closure.GetInfo().Tag()))
	})
}

// goClosureCall encodes a Go call of a closure: the preconditions of the generated closureCall$[spec]
// member, instantiated with the actual arguments, are exhaled; the closure itself is not called.
func (s *ClosureSpecsEncoder) goClosureCall(c *in.GoClosureCall, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	s.register(c.Spec, false, ctx, c.Spec.GetInfo())
	pos, info, errT := metaOf(c)
	return util.FlatMap(util.CodeFromMember(s.callableMemberWithClosure(c.Spec, ctx)), func(member vpr.Member) util.CodeWriter[vpr.Stmt] {
		args := s.closureCallArgs(c.Closure, c.Args, c.Spec, ctx)
		argWriters := make([]util.CodeWriter[vpr.Exp], len(args))
		for i, a := range args {
			argWriters[i] = ctx.Expression(a)
		}
		return util.FlatMap(util.SequenceWriters(argWriters), func(vprargs []vpr.Exp) util.CodeWriter[vpr.Stmt] {
			var pres []vpr.Exp
			var formalParamDecls []vpr.AnyLocalVarDecl
			switch m := member.(type) {
			case *vpr.Function:
				pres, formalParamDecls = m.Pres(), m.FormalArgs()
			case *vpr.Method:
				pres, formalParamDecls = m.Pres(), m.FormalArgs()
			default:
				gobrautil.Violation("expected a function or method, but found " + member.String() + " instead.")
			}
			formalParams := make([]*vpr.LocalVar, len(formalParamDecls))
			for i, decl := range formalParamDecls {
				formalParams[i] = rt.As[*vpr.LocalVarDecl](decl).LocalVar()
			}
			// (formalParams zip vprargs).toMap
			var substitutions rt.Map[*vpr.LocalVar, vpr.Node]
			for i := 0; i < min(len(formalParams), len(vprargs)); i++ {
				substitutions = substitutions.Updated(formalParams[i], vprargs[i])
			}
			instantiatedPres := make([]vpr.Exp, len(pres))
			for i, p := range pres {
				instantiatedPres[i] = rt.As[vpr.Exp](vpr.Node_Replace2(p, substitutions))
			}
			exhale := vpr.NewExhale(util.BigAnd(instantiatedPres, pos, info, errT), pos, info, errT)
			return attachCodeErrorT(util.UnitWriter[util.CodeKind](vpr.Stmt(exhale)), goCallPreconditionErr)
		})
	})
}

// goCallPreconditionErr is Scala
//
//	case err.ExhaleFailed(Source(info), _, _) => PreconditionError(info).dueTo(GoCallPreconditionReason(info))
func goCallPreconditionErr(e vpr.VerificationError) (reporting.VerificationError, bool) {
	failed, ok := e.(*vpr.ExhaleFailed)
	if !ok {
		return nil, false
	}
	info, ok := reporting.Source(failed.OffendingNode())
	if !ok {
		return nil, false
	}
	return reporting.NewPreconditionError(info).DueTo(reporting.NewGoCallPreconditionReason(info)), true
}

// ---- lookups -------------------------------------------------------------------------------------

// captured is Scala `private def captured(ctx)(func)`: the variables captured by a function literal;
// a function member captures nothing.
func (s *ClosureSpecsEncoder) captured(ctx context.Context, func_ in.FunctionMemberOrLitProxy) []capturedVar {
	switch p := func_.(type) {
	case *in.FunctionProxy:
		return nil
	case *in.FunctionLitProxy:
		return s.lookupLit(ctx, p).GetCaptured()
	default:
		gobrautil.Violation("expected a function proxy or a function literal proxy, but got " + func_.String())
		return nil
	}
}

// memberOrLit is Scala `private def memberOrLit(ctx)(func)`.
func (s *ClosureSpecsEncoder) memberOrLit(ctx context.Context, func_ in.FunctionMemberOrLitProxy) in.FunctionLikeMemberOrLit {
	switch p := func_.(type) {
	case *in.FunctionProxy:
		// Scala uses the raw table and then casts. Context.LookupFunction would
		// translate built-ins, changing which functions may be used as specs.
		table := ctx.Table()
		m := table.LookupFunction(p)
		if m == nil {
			panic(rt.NewNoSuchElementException("key not found: " + p.String()))
		}
		return rt.As[in.FunctionMember](m)
	case *in.FunctionLitProxy:
		return s.lookupLit(ctx, p)
	default:
		gobrautil.Violation("expected a function proxy or a function literal proxy, but got " + func_.String())
		return nil
	}
}

// lookupLit is Scala ctx.table.lookup(p: FunctionLitProxy).
func (s *ClosureSpecsEncoder) lookupLit(ctx context.Context, p *in.FunctionLitProxy) in.FunctionLitLike {
	table := ctx.Table()
	lit := table.LookupFunctionLit(p)
	if lit == nil {
		panic(rt.NewNoSuchElementException("key not found: " + p.String()))
	}
	return lit
}

// register registers spec fName{params}:
//   - if necessary, updates the maximum number of captured variables for the corresponding type;
//   - if the spec has not already been registered:
//     > generates a closureImplements$[spec] domain function (see implementsFunction);
//     > generates a closureCall$[spec] method/function (see callableMemberWithClosure);
//     > collects any error transformers generated while encoding closureCall$[...];
//   - if no getter for fName has already been generated and fName is a function literal or withGetter is set:
//     > generates a closureGet$fName getter function (see closureGetter).
//
// Getters of function members are only referenced when the function member is used as a closure value
// (in which case withGetter is set). In particular, no getter is generated for closure spec
// declarations, as they can never be used as values. Otherwise, the getter's postcondition would claim
// that a closure implementing the spec exists.
//
// Adds all of the generated members to genMembers and returns the collected error transformers.
func (s *ClosureSpecsEncoder) register(spec *in.ClosureSpec, withGetter bool, ctx context.Context, info reporting.ParserInfo) []reporting.ErrorTransformer {
	var errorTransformers []reporting.ErrorTransformer
	capt := s.captured(ctx, specFunc(spec))
	captTypes := make([]in.Type, len(capt))
	for i, c := range capt {
		captTypes[i] = c.F0.GetTyp()
	}
	s.updateCaptVarTypes(ctx, captTypes)
	if _, seen := s.specsSeen[specKey(spec)]; !seen {
		s.specsSeen[specKey(spec)] = struct{}{}
		implementsF := s.implementsFunction(spec, ctx, info)
		callable := s.callableMemberWithClosure(spec, ctx)
		errorTransformers = collectErrorTs(callable)
		s.genDomFuncs = append(s.genDomFuncs, implementsF)
		s.genMembers = append(s.genMembers, callable)
	}
	needsGetter := withGetter || isFunctionLitProxy(specFunc(spec))
	if needsGetter {
		if _, used := s.funcsUsedAsClosures[proxyKey(specFunc(spec))]; !used {
			s.funcsUsedAsClosures[proxyKey(specFunc(spec))] = struct{}{}
			// closures/ClosureSpecsEncoder.scala: `val getter = closureGetter(spec.func)(ctx)` precedes
			// `genMembers :+= getter`. Encoding the getter can register further specs, so genMembers has
			// to be read afterwards; otherwise their members could be lost.
			getter := util.Map(s.closureGetter(specFunc(spec), ctx), func(m *vpr.Function) vpr.Member { return m })
			s.genMembers = append(s.genMembers, getter)
		}
	}
	return errorTransformers
}

// updateCaptVarTypes updates the maximum counts of captured variables for each encountered type and
// assigns a unique id to each encountered type (Scala `private def updateCaptVarTypes(ctx)(types)`).
//
//	types.groupBy(ctx.typ).foreach { case (typ, vec) =>
//	  val amount = captVarTypeAmount.getOrElse(typ, 0)
//	  if (vec.size > amount) captVarTypeAmount += typ -> vec.size
//	}
func (s *ClosureSpecsEncoder) updateCaptVarTypes(ctx context.Context, types []in.Type) {
	var sizes rt.Map[vpr.Type, int]
	for _, t := range types {
		typ := ctx.Typ(t)
		sizes = sizes.Updated(typ, sizes.GetOrElse(typ, zero)+1)
	}
	for _, e := range sizes.Entries() {
		if e.F2 > s.captVarTypeAmount.GetOrElse(e.F1, zero) {
			s.captVarTypeAmount = s.captVarTypeAmount.Updated(e.F1, e.F2)
		}
	}
}

// zero is the default of the getOrElse(typ, 0) lookups.
func zero() int { return 0 }

// Scala FunctionProxy and FunctionLitProxy are distinct case classes whose
// first constructor list has only name; the parser info in the second list
// does not participate in equality. Do not render a proxy to compare it.
type closureProxyKey struct {
	literal bool
	name string
}

type closureSpecKey struct {
	proxy closureProxyKey
	indices string
}

// specKey is the key of specsSeen: (proxy, set of parameter indices).
// The sorted decimal indices separated by "_" encode the integer set
// injectively, independently of declaration or map traversal order.
func specKey(spec *in.ClosureSpec) closureSpecKey {
	return closureSpecKey{proxy:proxyKey(specFunc(spec)), indices:paramIndicesString(spec.Params)}
}

func proxyKey(p in.FunctionMemberOrLitProxy) closureProxyKey {
	switch x := p.(type) {
	case *in.FunctionProxy:
		return closureProxyKey{name:x.Name}
	case *in.FunctionLitProxy:
		return closureProxyKey{literal:true, name:x.Name}
	default:
		panic(rt.NewMatchError(p))
	}
}

// isFunctionLitProxy is Scala `spec.func.isInstanceOf[in.FunctionLitProxy]`.
func isFunctionLitProxy(p in.FunctionMemberOrLitProxy) bool {
	_, ok := p.(*in.FunctionLitProxy)
	return ok
}

// collectErrorTs is Scala `callable.sum.collect { case ErrorT(t) => t }` on a member writer.
func collectErrorTs(w util.MemberWriter[vpr.Member]) []reporting.ErrorTransformer {
	return util.CollectData(w.Sum, func(c util.DataKind) (reporting.ErrorTransformer, bool) {
		et, ok := c.(util.ErrorT)
		if !ok {
			return nil, false
		}
		return et.X, true
	})
}

// ---- names ---------------------------------------------------------------------------------------

// closureSpecName is Scala `s"${spec.func}$$${spec.params.keySet.toSeq.sorted.mkString("_")}"`.
func closureSpecName(spec *in.ClosureSpec) string {
	return specFunc(spec).String() + "$" + paramIndicesString(spec.Params)
}

// implementsFunctionName is Scala `s"${Names.closureImplementsFunc}$$${closureSpecName(spec)}"`.
func implementsFunctionName(spec *in.ClosureSpec) string {
	return names.ClosureImplementsFunc + "$" + closureSpecName(spec)
}

// implementsFunctionProxy is Scala
// `in.DomainFuncProxy(implementsFunctionName(spec), Names.closureDomain)(info)`.
func implementsFunctionProxy(spec *in.ClosureSpec, info reporting.ParserInfo) *in.DomainFuncProxy {
	return in.NewDomainFuncProxy(implementsFunctionName(spec), names.ClosureDomain, info)
}

// closureGetterName is Scala `s"${Names.closureGetter}$$$func"`.
func closureGetterName(func_ in.FunctionMemberOrLitProxy) string {
	return names.ClosureGetter + "$" + func_.String()
}

// closureGetterFunctionProxy is Scala `in.FunctionProxy(closureGetterName(func))(func.info)`.
func closureGetterFunctionProxy(func_ in.FunctionMemberOrLitProxy) *in.FunctionProxy {
	return in.NewFunctionProxy(closureGetterName(func_), func_.GetInfo())
}

// closureCallProxy is Scala `in.FunctionProxy(s"${Names.closureCall}$$${closureSpecName(spec)}")(info)`.
func closureCallProxy(spec *in.ClosureSpec, info reporting.ParserInfo) *in.FunctionProxy {
	return in.NewFunctionProxy(names.ClosureCall+"$"+closureSpecName(spec), info)
}

// paramIndicesString is Scala `params.keySet.toSeq.sorted.mkString("_")`.
func paramIndicesString(params in.SourceClosureParamMap) string {
	idxs := sortedParamIndices(params)
	parts := make([]string, len(idxs))
	for i, idx := range idxs {
		parts[i] = strconv.Itoa(idx)
	}
	return strings.Join(parts, "_")
}

// sortedParamIndices returns the keys of a Scala Map[Int, Expr] in ascending order.
func sortedParamIndices(params in.SourceClosureParamMap) []int {
	idxs := make([]int, 0, params.Len())
	for _, entry := range params.SourceEntries() {
		idxs = append(idxs, int(entry.Index))
	}
	sort.Ints(idxs)
	return idxs
}

// ---- generated members ---------------------------------------------------------------------------

// implementsFunction generates, given spec{params}, the domain function:
//
//	function closureImplements$[spec]$[idx of params](closure: Closure, [params name and type]): Bool
func (s *ClosureSpecsEncoder) implementsFunction(spec *in.ClosureSpec, ctx context.Context, info reporting.ParserInfo) *vpr.DomainFunc {
	nodePos, nodeInfo, nodeErrT := metaOf(spec)
	closurePar := in.NewParameterIn(names.ClosureArg, s.genericFuncType, info)
	params := make([]*in.ParameterIn, 0, spec.Params.Len())
	for _, entry := range spec.Params.SourceEntries() {
		i,p := int(entry.Index),entry.Value
		params = append(params, in.NewParameterIn(
			names.ClosureImplementsParam(i),
			p.GetTyp().WithAddressability(theory.InParameter),
			p.GetInfo(),
		))
	}
	args := []vpr.AnyLocalVarDecl{ctx.Variable(closurePar)}
	for _, param := range params {
		args = append(args, ctx.Variable(param))
	}
	return vpr.NewDomainFunc(implementsFunctionName(spec), args, vpr.Bool, false, rt.None[string](), nodePos, nodeInfo, names.ClosureDomain, nodeErrT)
}

// closureGetter generates, given fName:
//
//	function closureGet$[fName](captvar1_0: Type0, captvar2_0: Type0, captvar1_1: Type1, ...): Closure
//	  ensures [result implements fName]
//	  for X-th captured variable of T-th type: ensures captVarXClosure_T(result) == captvarX_T(result)
//	  decreases _ // getting the closure always terminates
func (s *ClosureSpecsEncoder) closureGetter(func_ in.FunctionMemberOrLitProxy, ctx context.Context) util.MemberWriter[*vpr.Function] {
	proxy := closureGetterFunctionProxy(func_)
	info := func_.GetInfo()
	result := in.NewParameterOut(names.ClosureArg, s.genericFuncType, info)
	satisfiesSpec := in.NewExprAssertion(
		in.NewClosureImplements(result, in.NewClosureSpec(func_, in.NewSourceClosureParamMap(nil), info), info),
		info,
	)
	args, captAssertions := s.capturedArgsAndAssertions(ctx, result, s.captured(ctx, func_), info)
	notNil := in.NewExprAssertion(in.NewUneqCmp(result, in.NewNilLit(s.genericFuncType, info), info), info)
	terminates := in.NewNonItfMethodWildcardMeasure(in.ExprOpt{}, info)
	posts := make([]in.Assertion, 0, 1+len(captAssertions)+1)
	posts = append(posts, satisfiesSpec)
	posts = append(posts, captAssertions...)
	posts = append(posts, notNil)
	getter := in.NewPureFunction(
		proxy,
		args,
		[]*in.ParameterOut{result},
		nil,
		posts,
		[]in.TerminationMeasure{terminates},
		nil,
		in.ExprOpt{},
		false,
		s.memberOrLit(ctx, func_).GetInfo(),
	)
	return ctx.DefaultEncoding().PureFunction(getter, ctx)
}

// capturedArgsAndAssertions returns (captArgs, assertions), where:
//   - captArgs is the list of parameters corresponding to the variables captured by the closure;
//   - assertions is the list of assertions, one for each captured variable captVarXClosure_T, of the form:
//     captVarXClosure_T(result) == captvarX_T(result)
func (s *ClosureSpecsEncoder) capturedArgsAndAssertions(ctx context.Context, closure in.Expr, captured []capturedVar, info reporting.ParserInfo) ([]*in.ParameterIn, []in.Assertion) {
	captArgs := make([]*in.ParameterIn, len(captured))
	for i, c := range captured {
		captArgs[i] = c.F1
	}
	captTypes := make([]in.Type, len(captured))
	for i, c := range captured {
		captTypes[i] = c.F0.GetTyp()
	}
	captProxies := s.captVarProxies(ctx, captTypes, info)
	assertions := make([]in.Assertion, len(captured))
	for i := range captured {
		assertions[i] = in.NewExprAssertion(
			in.NewEqCmp(
				in.NewDomainFunctionCall(captProxies[i], []in.Expr{closure}, captArgs[i].GetTyp(), info),
				captArgs[i],
				info,
			),
			info,
		)
	}
	return captArgs, assertions
}

// closureCallArgs returns the arguments for an encoded closure call:
//
//	(closure, args, fName{params}) -> (closure, vars captured by fName, args + params)
func (s *ClosureSpecsEncoder) closureCallArgs(closure in.Expr, args []in.Expr, spec *in.ClosureSpec, ctx context.Context) []in.Expr {
	capt := s.captured(ctx, specFunc(spec))
	captTypes := make([]in.Type, len(capt))
	for i, c := range capt {
		captTypes[i] = c.F0.GetTyp()
	}
	captProxies := s.captVarProxies(ctx, captTypes, specFunc(spec).GetInfo())
	captArgs := make([]in.Expr, len(capt))
	for i := range capt {
		captArgs[i] = in.NewDomainFunctionCall(captProxies[i], []in.Expr{closure}, capt[i].F1.GetTyp(), closure.GetInfo())
	}
	argsAndParams := make([]in.Expr, 0, len(args)+spec.Params.Len())
	argsUsed := 0
	for i := 1; i <= len(args)+spec.Params.Len(); i++ {
		if p, isParam := spec.Params.GetAt(i); isParam {
			argsAndParams = append(argsAndParams, p)
		} else {
			argsUsed++
			argsAndParams = append(argsAndParams, args[argsUsed-1])
		}
	}
	out := make([]in.Expr, 0, 1+len(captArgs)+len(argsAndParams))
	out = append(out, closure)
	out = append(out, captArgs...)
	out = append(out, argsAndParams...)
	return out
}

// captVarProxies generates the proxies for the domain functions corresponding to the variables captured
// by the closure. The name is captVarNClosure_[type], where [type] is the serialized Viper type of the
// variable, and N denotes the position of the variable among all the variables with the same type.
func (s *ClosureSpecsEncoder) captVarProxies(ctx context.Context, types []in.Type, info reporting.ParserInfo) []*in.DomainFuncProxy {
	var seenSoFar rt.Map[vpr.Type, int]
	out := make([]*in.DomainFuncProxy, len(types))
	for i, t := range types {
		vprTyp := ctx.Typ(t)
		n := seenSoFar.GetOrElse(vprTyp, zero) + 1
		seenSoFar = seenSoFar.Updated(vprTyp, n)
		out[i] = in.NewDomainFuncProxy(names.ClosureCaptVarDomFunc(n, vprTyp), names.ClosureDomain, info)
	}
	return out
}

// specWithFuncArgs replaces all the parameter expressions in spec with the corresponding in-parameter
// of function f (Scala `spec.params.map { case (i, _) => i -> f.args(i-1) }`).
func specWithFuncArgs(spec *in.ClosureSpec, f in.FunctionLikeMemberOrLit) *in.ClosureSpec {
	params,known := spec.Params.MapValues(func(i int32,_ in.Expr)(in.Expr,bool){
		return f.GetArgs()[int(i)-1],true
	})
	if !known{panic("source ClosureSpec parameter Map.map unavailable")}
	return in.NewClosureSpec(spec.Func, params, spec.GetInfo())
}

// callableMemberWithClosure generates a Viper method/function with the same specification as the original.
//
// For function literals that capture variables, adds precondition:
//
//	closure == closureGet$[spec.func]([capture variable arguments])
//
// For function literals that do not capture variables or function members, adds precondition:
//
//	closureImplements$[spec](closure, [spec.params])
//
// For pure functions, adds a postcondition:
//
//	ensures result == [RETURN EXPRESSION]
//
// We need this because, for pure functions, we consider the body as part of the specification
// (i.e. after a call, we can make assertions based on the body)
//
// For function literals, also includes captured variables among the arguments, and encodes the body as
// well as the specification, so that the literal is verified.
func (s *ClosureSpecsEncoder) callableMemberWithClosure(spec *in.ClosureSpec, ctx context.Context) util.MemberWriter[vpr.Member] {
	proxy := closureCallProxy(spec, spec.GetInfo())
	func_ := s.memberOrLit(ctx, specFunc(spec))
	closurePar := in.NewParameterIn(names.ClosureArg, s.genericFuncType, func_.GetInfo())
	captArgs := capturedPars(s.captured(ctx, specFunc(spec)))
	var implementsAssertion []in.Assertion
	if len(captArgs) == 0 {
		implementsAssertion = []in.Assertion{in.NewExprAssertion(
			in.NewClosureImplements(closurePar, specWithFuncArgs(spec, func_), spec.GetInfo()),
			spec.GetInfo(),
		)}
	}
	var fromClosureGetter []in.Assertion
	if len(captArgs) != 0 {
		fromClosureGetter = []in.Assertion{in.NewExprAssertion(
			in.NewEqCmp(
				closurePar,
				in.NewPureFunctionCall(closureGetterFunctionProxy(specFunc(spec)), capturedParsToExps(captArgs), s.genericFuncType, false, spec.GetInfo()),
				spec.GetInfo(),
			),
			spec.GetInfo(),
		)}
	}
	args := make([]*in.ParameterIn, 0, 1+len(captArgs)+len(func_.GetArgs()))
	args = append(args, closurePar)
	args = append(args, captArgs...)
	args = append(args, func_.GetArgs()...)
	pres := make([]in.Assertion, 0, len(implementsAssertion)+len(fromClosureGetter)+len(func_.GetPres()))
	pres = append(pres, implementsAssertion...)
	pres = append(pres, fromClosureGetter...)
	pres = append(pres, func_.GetPres()...)
	annotations := func_.GetBackendAnnotations()

	// Store the origin of the spec; if the first precondition fails, we use this to recognise and
	// transform the error message
	origin, ok := spec.GetInfo().Origin()
	if !ok {
		panic(rt.NewNoSuchElementException("None.get"))
	}
	s.recordSpecOrigin(origin, spec.GetInfo().Tag())

	switch f := func_.(type) {
	case *in.Function:
		m := in.NewFunction(proxy, args, f.Results, pres, f.Posts, f.TerminationMeasures, annotations, nil, spec.GetInfo())
		return util.Map(ctx.DefaultEncoding().Function(m, ctx), func(m *vpr.Method) vpr.Member { return m })

	case *in.FunctionLit:
		// Scala: val body = if (spec.params.isEmpty) lit.body else None
		var body *in.MethodBody
		if spec.Params.Len() == 0 {
			body = f.Body
		}
		fn := in.NewFunction(proxy, args, f.Results, pres, f.Posts, f.TerminationMeasures, annotations, body, f.GetInfo())
		return util.Map(ctx.DefaultEncoding().Function(fn, ctx), func(m *vpr.Method) vpr.Member { return m })

	case *in.PureFunction:
		// Scala: val posts = func.posts ++ assertionFromPureFunctionBody(f.body, f.results.head)
		// (`func` is the matched member, i.e. f)
		posts := append(append([]in.Assertion{}, f.Posts...), assertionFromPureFunctionBody(f.Body, f.Results[0])...)
		// Scala: in.PureFunction(proxy, args, f.results, pres, posts, f.terminationMeasures, annotations, None, f.isOpaque)(spec.info)
		m := in.NewPureFunction(proxy, args, f.Results, pres, posts, f.TerminationMeasures, annotations, in.ExprOpt{}, f.IsOpaque, spec.GetInfo())
		return util.Map(ctx.DefaultEncoding().PureFunction(m, ctx), func(fn *vpr.Function) vpr.Member { return fn })

	case *in.PureFunctionLit:
		// Scala: val body = if (spec.params.isEmpty) lit.body else None
		var body in.ExprOpt
		if spec.Params.Len() == 0 {
			body = f.Body
		}
		// Scala: val posts = lit.posts ++ (if (spec.params.isEmpty) Vector.empty
		//                                 else assertionFromPureFunctionBody(lit.body, lit.results.head).toVector)
		posts := append([]in.Assertion{}, f.Posts...)
		if spec.Params.Len() != 0 {
			posts = append(posts, assertionFromPureFunctionBody(f.Body, f.Results[0])...)
		}
		fn := in.NewPureFunction(proxy, args, f.Results, pres, posts, f.TerminationMeasures, annotations, body, false, f.GetInfo())
		return util.Map(ctx.DefaultEncoding().PureFunction(fn, ctx), func(pfn *vpr.Function) vpr.Member { return pfn })

	default:
		gobrautil.Violation("unexpected function member or literal " + func_.String())
		panic("unreachable")
	}
}

// capturedPars projects the captured-variable pairs to their in-parameters (Scala `captured.map(_._2)`).
func capturedPars(captured []capturedVar) []*in.ParameterIn {
	out := make([]*in.ParameterIn, len(captured))
	for i, c := range captured {
		out[i] = c.F1
	}
	return out
}

// capturedParsToExps widens in-parameters to expressions (Scala Vector[Parameter.In] <: Vector[Expr]).
func capturedParsToExps(pars []*in.ParameterIn) []in.Expr {
	out := make([]in.Expr, len(pars))
	for i, p := range pars {
		out[i] = p
	}
	return out
}

// recordSpecOrigin is Scala `implementAssertionSpecOriginToStr += origin -> spec`.
func (s *ClosureSpecsEncoder) recordSpecOrigin(origin reporting.AbstractOrigin, spec string) {
    if s.sourceMode{
        // Actual Scala301 reads origin.get then tag, then updates
        // the retained map. Do not force hash or equality ahead of
        // the collection's own operation (compact maps need not hash).
        next,known:=s.sourceSpecOrigins.Updated(origin,spec)
        if !known{panic(&reporting.ScopedSourceCausedByUnavailable{Stage:"closure spec origin map updated"})}
        s.sourceSpecOrigins=next
        return
    }
	for i, e := range s.implementAssertionSpecOriginToStr {
		if originsEqual(e.origin, origin) {
			s.implementAssertionSpecOriginToStr[i].spec = spec
			return
		}
	}
	s.implementAssertionSpecOriginToStr = append(s.implementAssertionSpecOriginToStr, specOrigin{origin: origin, spec: spec})
}

// specOfOrigin is Scala `implementAssertionSpecOriginToStr.get(origin)`.
func (s *ClosureSpecsEncoder) specOfOrigin(origin reporting.AbstractOrigin) (string, bool) {
	for _, e := range s.implementAssertionSpecOriginToStr {
		if originsEqual(e.origin, origin) {
			return e.spec, true
		}
	}
	return "", false
}

// originsEqual is the case-class equality of Source.Origin and Source.AnnotatedOrigin.
func originsEqual(a, b reporting.AbstractOrigin) bool {
	switch x := a.(type) {
	case reporting.Origin:
		y, ok := b.(reporting.Origin)
		return ok && x.SourceTag == y.SourceTag && rt.Equal(x.Pos, y.Pos)
	case reporting.AnnotatedOrigin:
		y, ok := b.(reporting.AnnotatedOrigin)
		return ok && originsEqual(x.Origin, y.Origin) && annotationsEqual(x.Annotation, y.Annotation)
	default:
		return a == b
	}
}

// annotationsEqual is Scala == on annotations. OverwriteErrorAnnotation holds a function, which Scala
// compares by reference and Go cannot compare; its code pointer stands in for the reference.
func annotationsEqual(a, b reporting.Annotation) bool {
	x, isOverwrite := a.(reporting.OverwriteErrorAnnotation)
	if !isOverwrite {
		if _, ok := b.(reporting.OverwriteErrorAnnotation); ok {
			return false
		}
		return a == b
	}
	y, ok := b.(reporting.OverwriteErrorAnnotation)
	return ok && x.AttachReasons == y.AttachReasons &&
		reflect.ValueOf(x.NewError).Pointer() == reflect.ValueOf(y.NewError).Pointer()
}

// doesNotImplementSpecErr recognises a failing implementation precondition of the generated closure
// call and reports that the closure does not implement the spec (Scala
// `private def doesNotImplementSpecErr(callNode, closureStr): ErrorTransformer`).
func (s *ClosureSpecsEncoder) doesNotImplementSpecErr(callNode vpr.ErrorNode, closureStr string) reporting.ErrorTransformer {
	return func(e vpr.VerificationError) (reporting.VerificationError, bool) {
		switch e.(type) {
		case *vpr.PreconditionInCallFalse, *vpr.PreconditionInAppFalse:
		default:
			return nil, false
		}
		info, ok := reporting.Source(e.OffendingNode())
		if !ok {
			return nil, false
		}
		reason, ok := e.Reason().(*vpr.AssertionFalse)
		if !ok {
			return nil, false
		}
		assInfo, ok := reporting.Source(reason.OffendingNode())
        if s.sourceMode{
            if !ok||!reporting.ScopedSourceCausedBy(e,callNode){return nil,false}
            // ClosureSpecsEncoder.scala325–328: actual contains,
            // then construct outer PreconditionError, then separate
            // map.apply in the SpecNotImplementedByClosure argument.
            contains,known:=s.sourceSpecOrigins.Contains(assInfo.Origin)
            if !known{panic(&reporting.ScopedSourceCausedByUnavailable{Stage:"closure spec origin map contains"})}
            if !contains{return nil,false}
            result:=reporting.NewPreconditionError(info)
            spec,found,known:=s.sourceSpecOrigins.Get(assInfo.Origin)
            if !known||!found{panic(&reporting.ScopedSourceCausedByUnavailable{Stage:"closure spec origin map apply"})}
            return result.DueTo(reporting.NewSpecNotImplementedByClosure(info,closureStr,spec)),true
        }
		if !ok || !reporting.CausedBy(e, callNode) {
			return nil, false
		}
		spec, known := s.specOfOrigin(assInfo.Origin)
		if !known {
			return nil, false
		}
		return reporting.NewPreconditionError(info).DueTo(reporting.NewSpecNotImplementedByClosure(info, closureStr, spec)), true
	}
}

// assertionFromPureFunctionBody: from { body }, get assertion result == body.
// This is useful to avoid multiple error messages when the body does not verify, by encoding the body
// as a postcondition. The original body is still encoded, so this does not affect correctness.
func assertionFromPureFunctionBody(body in.ExprOpt, res in.Expr) []in.Assertion {
	if !body.Defined {
		return nil
	}
	return []in.Assertion{in.NewExprAssertion(in.NewEqCmp(res, body.Value, body.Value.GetInfo()), body.Value.GetInfo())}
}

// ---- helpers -------------------------------------------------------------------------------------

// metaOf unpacks Scala `val (pos, info, errT) = n.vprMeta`.
func metaOf(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	meta := in.Meta(n)
	return meta.Position, meta.Info, meta.ErrorTrafo
}

// firstNodeOf is Scala `n.deepCollect { case x: N => x }.head`.
func firstNodeOf[N vpr.Node](n vpr.Node) N {
	return rt.Head(vpr.Node_DeepCollect(n, func(x vpr.Node) (N, bool) {
		y, ok := x.(N)
		return y, ok
	}))
}

// specFunc is Scala `spec.func`: the AST port stores it as a pointer to the proxy interface.
func specFunc(spec *in.ClosureSpec) in.FunctionMemberOrLitProxy {
	if spec.Func == nil {
		gobrautil.Violation("closure spec without function")
	}
	return spec.Func
}

// attachCodeErrorT is Scala `for { r <- w; _ <- errorT(errTs: _*) } yield r` at code level.
func attachCodeErrorT[R any](w util.CodeWriter[R], errTs ...reporting.ErrorTransformer) util.CodeWriter[R] {
	return util.FlatMap(w, func(r R) util.CodeWriter[R] {
		return util.Map(util.CodeErrorT(errTs...), func(util.Unit) R { return r })
	})
}
