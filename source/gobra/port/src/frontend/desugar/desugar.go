// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/Desugar.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Source-only direct translation. Provisional cross-package bindings are recorded in ledger/gobra-desugar-01.tsv.
package desugar

import (
	"context"
	"fmt"
	"log/slog"
	"math/big"
	"maps"
	"path/filepath"
	"reflect"
	"slices"
	"sort"
	"strconv"
	"strings"
	"time"
	"unicode"
	"unicode/utf16"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	"gobra-direct/ast/frontend/utility"
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/frontend"
	"gobra-direct/frontend/info"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/deps/scalachamp"
	"gobra-direct/reporting"
	"gobra-direct/reporting/context_messages"
	"gobra-direct/theory"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
)

type sourceMeta = reporting.ParserInfo
type w[R any] = util.Writer[in.Stmt, in.BlockDeclaration, R]

func unit[R any](result R) w[R] { return util.UnitWriter[in.Stmt, in.BlockDeclaration](result) }
func write[R any](stmts []in.Stmt, decls []in.BlockDeclaration, result R) w[R] {
	return util.CreateWriter(stmts, decls, result)
}
func sequence[R any](items []w[R]) w[[]R] { return util.SequenceWriter(items) }
func mapW[R, Q any](item w[R], f func(R) Q) w[Q] { return util.MapWriter(item, f) }
func flatMap[R, Q any](item w[R], f func(R) w[Q]) w[Q] { return util.FlatMapWriter(item, f) }
func resultOf[R any](item w[R]) R {
    // Original .res getter at each of these call sites; do not allocate
    // a run tuple for a genuine selected source Writer.
    if result,known:=item.ScopedSourceResult();known{return result}
    _,_,result:=item.Run();return result
}
func mapSlice[A, B any](input []A, f func(A) B) []B {
	out := make([]B, len(input))
	for i, x := range input { out[i] = f(x) }
	return out
}

// Desugar lowers the verified package and its transitive imports into one Gobra internal program.
// The collector is intentionally shared and accessed sequentially, as in the Scala pass.
func Desugar(config frontend.Config, ti info.TypeInfo, _ util.GobraExecutionContext) *in.Program {
    return desugarWithAttribution(config,ti,nil)
}

// Actual original root sequence, with one shared collector for all
// imported and main desugarers. This source mode is not selected by any
// public caller: the actual scoped operation/root and remaining lowering
// contracts must be completed before selection.
func desugarWithAttribution(config frontend.Config,ti info.TypeInfo,a *scopedLoweringAttribution) *in.Program {
	queries := desugarRootPackageQueries{attribution:a}
	pkg := queries.mainPackage(ti)
    var collector *packageInitSpecCollector
    var scopedCollector *scopedPackageInvariantCollector
    if a==nil {
        collector=newPackageInitSpecCollector()
    } else {
        var ok bool
        scopedCollector,ok=newScopedPackageInvariantCollector(a.generation)
        if !ok {panic(scopedLoweringAttributionUnavailable{stage:"package init source collector"})}
    }
    var imported []desugaredPackage
    var sourceImported *sourceImportedPackageCell
    var importMillis int64
    if a!=nil{
        sourceImported=sourceMapImportedPackages(queries,ti,collector,scopedCollector,&importMillis)
    }else{
        imports:=queries.importedOwners(ti)
        imported=make([]desugaredPackage,0,len(imports))
        for _,ext:=range imports{
            start:=time.Now()
            impInfo,imp:=queries.importedPackage(ext)
            d:=newDesugarerForSource(impInfo,collector,a,scopedCollector)
            imported=append(imported,desugaredPackage{d,d.packageD(imp,true,acceptAllMembers)})
            importMillis+=time.Since(start).Milliseconds()
        }
    }
	start := time.Now()
	main := newDesugarerForSource(ti,collector,a,scopedCollector)
	mainProgram := main.packageD(pkg, false, acceptAllMembers)
    var sourceMain *desugaredPackage
    if a!=nil{sourceMain=&desugaredPackage{main,mainProgram}}
	desugarTrace(func() string {
		pkgInfo := ti.PkgInfo()
		return fmt.Sprintf("desugaring package %s done, took %.1fs", pkgInfo.ID(), float32(time.Since(start).Milliseconds())/1000)
	})
    if a!=nil{main,mainProgram=sourceMain.d,sourceMain.program}
	desugarTrace(func() string { return fmt.Sprintf("desugaring imported packages done, took %.1fs", float32(importMillis)/1000) })
    var program *in.Program
    if a!=nil{program=sourceCombinePrograms(main,mainProgram,sourceImported)}else{program=combine(main,mainProgram,imported)}

    var sources []frontend.Source
    var ok bool
    if a!=nil {
        sources=config.RequireScopedSourcePackageInputs(pkg.Info)
        ok=true
    }else{
        sources,ok=config.PackageInfoInputMap[pkg.Info]
        if !ok {
            // PackageInfo is compared by id; the Go map uses pointer keys.
            for key,value:=range config.PackageInfoInputMap{
                if pkg.Info.Equals(key){sources,ok=value,true;break}
            }
        }
    }
	util.ViolationCondition(ok, func() string { return "no input for package " + pkg.Info.ID() })
	inputs := make([]string, len(sources))
	for i, source := range sources { inputs[i] = source.Name() }
    if a!=nil&&len(a.scope.ScopedTechnicalEvidence())!=0 {
        panic(scopedLoweringAttributionUnavailable{stage:"source Desugar technical evidence"})
    }
	config.Reporter.Report(context_messages.NewDesugaredMessage(inputs, func() *in.Program { return program }))
	return program
}

func acceptAllMembers(ast.PMember) bool { return true }

func sortedImportContexts(imports map[info.ExternalTypeInfo]struct{}) []info.ExternalTypeInfo {
	out := slices.Collect(maps.Keys(imports))
	slices.SortStableFunc(out, func(a, b info.ExternalTypeInfo) int {
		left, right := a.PkgInfo(), b.PkgInfo()
		return compareScalaStrings(left.ID(), right.ID())
	})
	return out
}

func compareScalaStrings(a, b string) int {
	return slices.Compare(utf16.Encode([]rune(a)), utf16.Encode([]rune(b)))
}

func desugarTrace(message func() string) {
	ctx, logger, level := context.Background(), slog.Default(), slog.LevelDebug-4
	if logger.Enabled(ctx, level) { logger.Log(ctx, level, message()) }
}

type desugaredPackage struct {
	d *desugarer
	program *in.Program
}

func combine(main *desugarer, program *in.Program, imported []desugaredPackage) *in.Program {
	types := slices.Clone(program.Types)
	members := slices.Clone(program.Members)
	desugarers := []*desugarer{main}
	for _, pkg := range imported {
		types = append(types, pkg.program.Types...)
		members = append(members, pkg.program.Members...)
		desugarers = append(desugarers, pkg.d)
	}
	table, builtIns := combineLookupTable(desugarers)
	return in.NewProgram(types, append(builtIns, members...), table, program.Info)
}

type definedTypeKey struct {
	name string
	addr theory.Addressability
}

type interfaceImplementations struct {
	itf *in.InterfaceT
	types []in.Type
}

type receiverProxies struct {
	recv in.Type
	proxies []in.MemberProxy
}

// ComputeMemberProxies computes members only for receivers that occur in the
// implementation relation, peeling definitions when they lead to an interface.
func ComputeMemberProxies(decls []in.Member, implementations map[string]interfaceImplementations, defined map[definedTypeKey]in.Type) []receiverProxies {
	var keys []in.Type
	for _, name := range slices.Sorted(maps.Keys(implementations)) {
		impl := implementations[name]
		for _, key := range append([]in.Type{impl.itf}, impl.types...) {
			if !slices.ContainsFunc(keys, func(prev in.Type) bool { return sameType(prev, key) }) {
				keys = append(keys, key)
			}
		}
	}
	out := make([]receiverProxies, 0, len(keys))
	for _, key := range keys {
		recv := key
		for current := key; current != nil; {
			switch t := current.(type) {
			case *in.InterfaceT:
				recv, current = t, nil
			case *in.DefinedT:
				current = defined[definedTypeKey{t.Name, t.GetAddressability()}]
			default:
				current = nil
			}
		}
		byName := make(map[string]in.MemberProxy)
		for _, m := range decls {
			switch m := m.(type) {
			case *in.Method:
				if sameType(m.Receiver.Typ, recv) { byName[m.Name.UniqueName] = m.Name }
			case *in.PureMethod:
				if sameType(m.Receiver.Typ, recv) { byName[m.Name.UniqueName] = m.Name }
			case *in.MPredicate:
				if sameType(m.Receiver.Typ, recv) { byName[m.Name.UniqueName] = m.Name }
			}
		}
		proxies := make([]in.MemberProxy, 0, len(byName))
		names := slices.Collect(maps.Keys(byName))
		slices.SortFunc(names, compareScalaStrings)
		for _, name := range names { proxies = append(proxies, byName[name]) }
		out = append(out, receiverProxies{key, proxies})
	}
	return out
}

func sortedTypes(ts []in.Type) []in.Type {
	out := slices.Clone(ts)
	sort.SliceStable(out, func(i, j int) bool { return in.CompareType(out[i], out[j]) < 0 })
	return slices.CompactFunc(out, func(a, b in.Type) bool { return in.CompareType(a, b) == 0 })
}

// Case-class equality does not include the second parameter list (source Info).
// These values come from the internal AST, not caller-provided arbitrary values.
func sameType(left, right in.Type) bool { return sameASTValue(reflect.ValueOf(left), reflect.ValueOf(right)) }
func sameASTValue(left, right reflect.Value) bool {
	if !left.IsValid() || !right.IsValid() { return left.IsValid() == right.IsValid() }
	if left.Type() != right.Type() { return false }
	switch left.Kind() {
	case reflect.Interface, reflect.Pointer:
		if left.IsNil() || right.IsNil() { return left.IsNil() == right.IsNil() }
		return sameASTValue(left.Elem(), right.Elem())
	case reflect.Slice:
		if left.Len() != right.Len() { return false }
		for i := 0; i < left.Len(); i++ {
			if !sameASTValue(left.Index(i), right.Index(i)) { return false }
		}
		return true
	case reflect.Struct:
		if left.Type().PkgPath() != reflect.TypeFor[in.Type]().PkgPath() { return reflect.DeepEqual(left.Interface(), right.Interface()) }
		for i := 0; i < left.NumField(); i++ {
			field := left.Type().Field(i)
			if !field.IsExported() || field.Name == "Info" || field.Name == "Pretty" { continue }
			if !sameASTValue(left.Field(i), right.Field(i)) { return false }
		}
		return true
	default:
		return reflect.DeepEqual(left.Interface(), right.Interface())
	}
}

func noGhost(node ast.PNode) ast.PNode {
	switch n := node.(type) {
	case *ast.PExplicitGhostMember: return n.Actual
	case *ast.PExplicitGhostStatement: return n.Actual
	case *ast.PExplicitGhostStructType: return n.Actual
	case *ast.PExplicitGhostParameter: return n.Actual
	case *ast.PExplicitGhostStructClause: return n.Actual
	default: return n
	}
}

const mapExhalePermDenom = 200000000

type desugarer struct {
	info info.TypeInfo
	scopedAttribution *scopedLoweringAttribution
	initSpecs *packageInitSpecCollector
    scopedInitSpecs *scopedPackageInvariantCollector
    scopedTypeRegistration *scopedTypeRegistrationState
    scopedMembers *scopedLocalMemberMaps
    scopedBuiltIns *scopedBuiltinMap
    scopedRegisteredNames *scopedRegisteredNames
	nm *nameManager
	writer util.DesugarWriter[in.Stmt, in.BlockDeclaration, sourceMeta]
	builtInMembers []builtInRegistration
	registrationState
}

func newDesugarer(ti info.TypeInfo, specs *packageInitSpecCollector) *desugarer {
    return newDesugarerForSource(ti,specs,nil,nil)
}

func newDesugarerForSource(ti info.TypeInfo,specs *packageInitSpecCollector,a *scopedLoweringAttribution,scoped *scopedPackageInvariantCollector) *desugarer {
    if a!=nil {
        if specs!=nil||scoped==nil||scoped.generation!=a.generation {
            panic(scopedLoweringAttributionUnavailable{stage:"Desugarer source collector generation"})
        }
        a.owner(ti)
    }else if scoped!=nil {
        panic(scopedLoweringAttributionUnavailable{stage:"mixed Desugarer collector mode"})
    }
	d := &desugarer{
		info: ti, initSpecs: specs,scopedAttribution:a,scopedInitSpecs:scoped,registrationState: newRegistrationState(),
		writer: util.DesugarWriter[in.Stmt, in.BlockDeclaration, sourceMeta]{
			Info: func(s in.Stmt) sourceMeta { return s.GetInfo() },
			MakeSeqn: func(stmts []in.Stmt, src sourceMeta) in.Stmt { return in.NewSeqn(stmts, src) },
			MakeBlock: func(decls []in.BlockDeclaration, stmts []in.Stmt, src sourceMeta) in.Stmt { return in.NewBlock(decls, stmts, src) },
		},
	}
	d.nm = newNameManager(d)
    if a!=nil{
        d.scopedTypeRegistration=newScopedTypeRegistrationState()
        d.scopedMembers=newScopedLocalMemberMaps(d)
        d.scopedBuiltIns=newScopedBuiltinMap(d)
        d.scopedRegisteredNames=newScopedRegisteredNames()
    }
	return d
}

// SymbolTable's base package intentionally exposes a narrow interface; the
// original symbol context is the frontend ExternalTypeInfo implementation.
func contextInfo(ctx st.ExternalTypeInfo) info.ExternalTypeInfo { return ctx.(info.ExternalTypeInfo) }

func (d *desugarer) functionProxyD(decl *ast.PFunctionDecl, ctx info.TypeInfo) *in.FunctionProxy {
	return in.NewFunctionProxy(d.idName(decl.Id, ctx), d.meta(decl, ctx))
}
func (d *desugarer) functionProxy(id *ast.PIdnUse, ctx info.TypeInfo) *in.FunctionProxy {
	return in.NewFunctionProxy(d.idName(id, ctx), d.meta(id, ctx))
}
func (d *desugarer) domainFunctionProxy(symbol *st.DomainFunction) *in.DomainFuncProxy {
	// Source obtains the domain name before resolving the declaration name.
	domainName := d.nm.domain(rt.As[*st.DomainT](d.loweringSymbType(contextInfo(symbol.Context()), symbol.Domain)))
	functionName := d.idName(symbol.Decl.Id, contextInfo(symbol.Context()).GetTypeInfo())
	return in.NewDomainFuncProxy(functionName, domainName, d.meta(symbol.Decl.Id, contextInfo(symbol.Context()).GetTypeInfo()))
}
func (d *desugarer) methodProxyD(decl *ast.PMethodDecl, ctx info.TypeInfo) *in.MethodProxy {
	name := d.idName(decl.Id, ctx)
	return in.NewMethodProxy(decl.Id.Name, name, d.meta(decl, ctx))
}
func (d *desugarer) methodSigProxyD(decl *ast.PMethodSig, ctx info.TypeInfo) *in.MethodProxy {
	name := d.idName(decl.Id, ctx)
	return in.NewMethodProxy(decl.Id.Name, name, d.meta(decl, ctx))
}
func (d *desugarer) methodProxyFromSymb(symbol st.Method) *in.MethodProxy {
	// Unlike the declaration-proxy overloads, these two source arms
	// evaluate the raw id name before the generated name and each actual
	// symbol context separately for idName and metadata.
	switch symbol := symbol.(type) {
	case *st.MethodImpl:
		return in.NewMethodProxy(symbol.Decl.Id.Name, d.idName(symbol.Decl.Id, contextInfo(symbol.Context()).GetTypeInfo()), d.meta(symbol.Decl, contextInfo(symbol.Context()).GetTypeInfo()))
	case *st.MethodSpec:
		return in.NewMethodProxy(symbol.Spec.Id.Name, d.idName(symbol.Spec.Id, contextInfo(symbol.Context()).GetTypeInfo()), d.meta(symbol.Spec, contextInfo(symbol.Context()).GetTypeInfo()))
	default: panic(fmt.Sprintf("unexpected method symbol %T", symbol))
	}
}
func (d *desugarer) adtClauseProxy(adtName string, clause *ast.PAdtClause, ctx info.TypeInfo) *in.AdtClauseProxy {
	return in.NewAdtClauseProxy(d.idName(clause.Id, ctx), adtName, d.meta(clause, ctx))
}
func (d *desugarer) methodProxy(id *ast.PIdnUse, ctx info.TypeInfo) *in.MethodProxy {
	name := d.idName(id, ctx)
	return in.NewMethodProxy(id.Name, name, d.meta(id, ctx))
}
func (d *desugarer) fpredicateProxyD(decl *ast.PFPredicateDecl, ctx info.TypeInfo) *in.FPredicateProxy {
	return in.NewFPredicateProxy(d.idName(decl.Id, ctx), d.meta(decl, ctx))
}
func (d *desugarer) fpredicateProxy(id *ast.PIdnUse, ctx info.TypeInfo) *in.FPredicateProxy {
	return in.NewFPredicateProxy(d.idName(id, ctx), d.meta(id, ctx))
}
func (d *desugarer) mpredicateProxyD(decl *ast.PMPredicateDecl, ctx info.TypeInfo) *in.MPredicateProxy {
	name := d.idName(decl.Id, ctx)
	return in.NewMPredicateProxy(decl.Id.Name, name, d.meta(decl, ctx))
}
func (d *desugarer) mpredicateSigProxyD(decl *ast.PMPredicateSig, ctx info.TypeInfo) *in.MPredicateProxy {
	name := d.idName(decl.Id, ctx)
	return in.NewMPredicateProxy(decl.Id.Name, name, d.meta(decl, ctx))
}
func (d *desugarer) mpredicateUseProxyD(id *ast.PIdnUse, ctx info.TypeInfo) *in.MPredicateProxy {
	name := d.idName(id, ctx)
	return in.NewMPredicateProxy(id.Name, name, d.meta(id, ctx))
}
func (d *desugarer) functionLitProxyD(lit *ast.PFunctionLit, ctx info.TypeInfo) *in.FunctionLitProxy {
	if lit.Id.IsDefined() { return in.NewFunctionLitProxy(d.idName(lit.Id.Get(), ctx), d.meta(lit.Id.Get(), ctx)) }
	enclosing, ok := d.loweringEnclosingFunctionOrMethod(ctx, lit)
	if !ok { panic(rt.NewNoSuchElementException("None.get")) }
	return in.NewFunctionLitProxy(d.nm.anonFuncLit(enclosing, ctx), d.meta(lit, ctx))
}
func (d *desugarer) functionLitUseProxyD(id *ast.PIdnUse, ctx info.TypeInfo) *in.FunctionLitProxy {
	return in.NewFunctionLitProxy(d.idName(id, ctx), d.meta(id, ctx))
}

func (d *desugarer) closureSpecD(ctx *functionContext, ti info.TypeInfo, spec *ast.PClosureSpecInstance) *in.ClosureSpec {
	var funcInfo info.TypeInfo
	var args []ast.PParameter
	var proxy in.FunctionMemberOrLitProxy
	pattern, _ := d.resolveLoweringPattern(ti, spec.Func)
	switch p := pattern.(type) {
	case *ap.ClosureSpec:
		funcInfo, args, proxy = contextInfo(p.Symb.Context()).GetTypeInfo(), p.Symb.Decl.Args.Values(), d.functionProxy(p.Id, ti)
	case *ap.Closure:
		funcInfo, args, proxy = contextInfo(p.Symb.Context()).GetTypeInfo(), p.Symb.Lit.GetArgs(), d.functionLitUseProxyD(p.Id, ti)
	default:
		util.Violation("expected closure spec or function literal")
	}
	keys, expressions := spec.ParamKeys().Values(), spec.ParamExprs().Values()
	argIndices := make(map[string]int)
	if len(keys) != 0 {
		for index, p := range args {
			if p, ok := noGhost(p).(*ast.PNamedParameter); ok { argIndices[p.Id.Name] = index + 1 }
		}
	}
	indices := make([]int, len(expressions))
	values := make([]in.Expr, len(expressions))
	for i, expr := range expressions {
		index := i + 1
		if len(keys) != 0 { index = argIndices[keys[i]] }
		indices[i], values[i] = index, resultOf(d.exprD(ctx, ti, expr))
	}
	bindings := make([]in.SourceClosureParamBinding, 0, len(values))
	for i, value := range values {
		index := indices[i]
		sourceType := value.GetTyp()
		target := d.typeD(d.loweringMiscType(funcInfo, args[index-1]), theory.InParameter, value.GetInfo())
		bindings = append(bindings, in.SourceClosureParamBinding{Index:in.SourceClosureParamIndex(index),Value:d.implicitConversion(sourceType, target, value)})
	}
	// ClosureSpec retains the actual source FunctionMemberOrLitProxy reference.
	params := in.NewSourceClosureParamMap(bindings)
	return in.NewClosureSpec(proxy, params, d.meta(spec, ti))
}

type builtInRegistration struct {
	tag st.BuiltInMemberTag
	args []in.Type
	member in.BuiltInMember
}

func sameBuiltInKey(reg builtInRegistration, tag st.BuiltInMemberTag, args []in.Type) bool {
	return reflect.DeepEqual(reg.tag, tag) && slices.EqualFunc(reg.args, args, sameType)
}

// create must depend only on tag and args (source metadata is not part of
// Scala's case-class equality). Otherwise memoizing a builtin would be unsound.
func memberProxy[M in.BuiltInMember](d *desugarer, tag st.BuiltInMemberTag, args []in.Type, create func() M) M {
    if d.scopedAttribution!=nil{return scopedBuiltinMemberProxy(d,tag,args,create)}
	for _, reg := range d.builtInMembers {
		if sameBuiltInKey(reg, tag, args) { return reg.member.(M) }
	}
	result := create()
	d.builtInMembers = append(d.builtInMembers, builtInRegistration{tag, args, result})
	return result
}

func inParameterTypes(args []in.Type) []in.Type {
	out := make([]in.Type, len(args))
	for i, t := range args { out[i] = t.WithAddressability(theory.InParameter) }
	return out
}

func (d *desugarer) builtInMethodProxy(tag st.BuiltInMethodTag, recv in.Type, args []in.Type, src sourceMeta) *in.MethodProxy {
	recv, args = recv.WithAddressability(theory.InParameter), inParameterTypes(args)
	return memberProxy(d, tag, append([]in.Type{recv}, args...), func() *in.BuiltInMethod {
		return in.NewBuiltInMethod(recv, tag, in.NewMethodProxy(tag.Identifier(), d.nm.builtInMember(tag, []in.Type{recv}), src), args, src)
	}).Name
}
func (d *desugarer) builtInFunctionProxy(tag st.BuiltInFunctionTag, args []in.Type, src sourceMeta) *in.FunctionProxy {
	args = inParameterTypes(args)
	return memberProxy(d, tag, args, func() *in.BuiltInFunction {
		return in.NewBuiltInFunction(tag, in.NewFunctionProxy(d.nm.builtInMember(tag, args), src), args, src)
	}).Name
}
func (d *desugarer) builtInFPredicateProxy(tag st.BuiltInFPredicateTag, args []in.Type, src sourceMeta) *in.FPredicateProxy {
	args = inParameterTypes(args)
	return memberProxy(d, tag, args, func() *in.BuiltInFPredicate {
		return in.NewBuiltInFPredicate(tag, in.NewFPredicateProxy(d.nm.builtInMember(tag, args), src), args, src)
	}).Name
}
func (d *desugarer) builtInMPredicateProxy(tag st.BuiltInMPredicateTag, recv in.Type, args []in.Type, src sourceMeta) *in.MPredicateProxy {
	recv, args = recv.WithAddressability(theory.InParameter), inParameterTypes(args)
	return memberProxy(d, tag, append([]in.Type{recv}, args...), func() *in.BuiltInMPredicate {
		return in.NewBuiltInMPredicate(recv, tag, in.NewMPredicateProxy(tag.Identifier(), d.nm.builtInMember(tag, []in.Type{recv}), src), args, src)
	}).Name
}

type bindingIdentity struct {
	node ast.PNode
	context info.TypeInfo
}

type functionContext struct {
	ret func([]in.Expr, sourceMeta) in.Stmt
	substitutions map[bindingIdentity]in.Expr
	scopedSubstitutions *scopedFunctionBindings
	expD func(ast.PExpression) (w[in.Expr], bool)
}

func abstraction(id ast.PIdnNode, ti info.TypeInfo) bindingIdentity {
	symbol := ti.Regular(id)
	return bindingIdentity{symbol.Rep(), contextInfo(symbol.Context()).GetTypeInfo()}
}
func emptyFunctionContext() *functionContext {
	return &functionContext{ret: func([]in.Expr, sourceMeta) in.Stmt { return in.NewSeqn(nil, reporting.ParserUnsourcedSingleton) }}
}
func (ctx *functionContext) lookup(id ast.PIdnNode, ti info.TypeInfo) (in.Expr, bool) {
	expr, ok := ctx.substitutions[abstraction(id, ti)]
	return expr, ok
}
func (ctx *functionContext) addSubst(id ast.PIdnNode, to in.Expr, ti info.TypeInfo) {
	if ctx.substitutions == nil { ctx.substitutions = make(map[bindingIdentity]in.Expr) }
	ctx.substitutions[abstraction(id, ti)] = to
}
func (ctx *functionContext) copy() *functionContext {
	return &functionContext{ret: ctx.ret, substitutions: maps.Clone(ctx.substitutions), scopedSubstitutions: ctx.scopedSubstitutions, expD: ctx.expD}
}
func (ctx *functionContext) copyWith(ret func([]in.Expr, sourceMeta) in.Stmt) *functionContext {
	return &functionContext{ret: ret, substitutions: maps.Clone(ctx.substitutions), scopedSubstitutions: ctx.scopedSubstitutions}
}
func (ctx *functionContext) copyWithExpD(expD func(ast.PExpression) (w[in.Expr], bool)) *functionContext {
	return &functionContext{ret: ctx.ret, substitutions: maps.Clone(ctx.substitutions), scopedSubstitutions: ctx.scopedSubstitutions, expD: expD}
}

// Metadata uses this TypeInfo tree's constructor input, which is already the
// rewritten package, not the separately reported parse package. The rewriter
// copies source spans into the retained PositionManager.
func (d *desugarer) meta(n ast.PNode, ti info.TypeInfo) *reporting.ParserSingle {
    if a:=d.scopedAttribution;a!=nil {
        meta,ok:=scopedDesugarMeta(a.scope,a.generation,a.owner(ti),n)
        if !ok {panic(scopedLoweringAttributionUnavailable{stage:"source metadata"})}
        return meta
    }
	pom := ti.GetTypeInfo().Tree().OriginalRoot().(*ast.PPackage).Positions
	start := startOf(pom, n)
	finish, ok := pom.Positions.GetFinish(n)
	util.ViolationCondition(ok, func() string { return fmt.Sprintf("could not find the finish position of %T", n) })
	pos := pom.Translate(start, finish)
	tag, ok := pom.Positions.Substring(start, finish)
	util.ViolationCondition(ok, func() string { return fmt.Sprintf("could not read source text of %T", n) })
	return reporting.NewParserSingle(n, reporting.Origin{Pos: pos, SourceTag: tag})
}

// NameManager scopes counters by code root. Only names that cannot escape a
// function depend on these counters; cross-package names derive from passed
// package identity or source text.
type nameManager struct {
	owner *desugarer
	scopedNames *scopedNameManagerCounters
	nonceCounter map[ast.PCodeRoot]int
	scopeCounter map[ast.PCodeRoot]int
	scopeMap map[ast.PScope]int
	dupInvCounter int
	implicitThis string
}

func newNameManager(owner *desugarer) *nameManager {
	if a:=owner.scopedAttribution;a!=nil {
		return &nameManager{owner:owner,scopedNames:newScopedNameManagerCounters(a),implicitThis:"thisItf"}
	}
	return &nameManager{
		owner: owner,
		nonceCounter: make(map[ast.PCodeRoot]int), scopeCounter: make(map[ast.PCodeRoot]int),
		scopeMap: make(map[ast.PScope]int), implicitThis: "thisItf", // Names.implicitThis
	}
}

func (m *nameManager) maybeRegister(scope ast.PScope, ctx info.ExternalTypeInfo) {
	if n:=m.scopedCounters();n!=nil {
		n.maybeRegister(m.owner,scope,ctx)
		return
	}
	if _, ok := m.scopeMap[scope]; !ok {
		root := ctx.CodeRoot(scope)
		value := m.scopeCounter[root]
		m.scopeMap[scope], m.scopeCounter[root] = value, value+1
	}
}

func (m *nameManager) name(postfix, n string, scope ast.PScope, ctx info.ExternalTypeInfo) string {
	m.maybeRegister(scope, ctx)
	if c:=m.scopedCounters();c!=nil {
		return n+"_"+postfix+strconv.Itoa(int(c.scopeID(scope)))
	}
	return n + "_" + postfix + strconv.Itoa(m.scopeMap[scope])
}

func memberDeclID(n ast.PFunctionOrMethodDecl) *ast.PIdnDef {
	switch n := n.(type) {
	case *ast.PFunctionDecl: return n.Id
	case *ast.PMethodDecl: return n.Id
	default: panic(fmt.Sprintf("unexpected function or method declaration %T", n))
	}
}

func (m *nameManager) nameWithEnclosingFunction(postfix, n string, enclosing ast.PFunctionOrMethodDecl, ctx info.ExternalTypeInfo) string {
	m.maybeRegister(enclosing, ctx)
	if c:=m.scopedCounters();c!=nil {
		id:=memberDeclID(enclosing).Name
		pkg:=c.attribution.owner(ctx).PkgInfo()
		return n+"_"+id+"_"+pkg.ViperID()+"_"+postfix+strconv.Itoa(int(c.scopeID(enclosing)))
	}
	pkg := ctx.PkgInfo()
	return n + "_" + memberDeclID(enclosing).Name + "_" + pkg.ViperID() + "_" + postfix + strconv.Itoa(m.scopeMap[enclosing])
}

func (m *nameManager) topLevelName(postfix, n string, ctx info.ExternalTypeInfo) string {
	if a:=m.owner.scopedAttribution;a!=nil {
		name,ok:=m.scopedTopLevelName(a.scope,a.generation,a.owner(ctx),postfix,n)
		if !ok{panic(scopedLoweringAttributionUnavailable{stage:"top-level source name"})}
		return name
	}
	pkg := ctx.PkgInfo()
	return n + "_" + pkg.ViperID() + "_" + postfix
}

func (m *nameManager) programInit(p *ast.PProgram, ctx info.ExternalTypeInfo) string {
	pom := ctx.GetTypeInfo().Tree().OriginalRoot().(*ast.PPackage).Positions
	return m.topLevelName(sourcebase.NamesHash(pom.ToPath(startOf(pom, p).Source).String()), "$INIT", ctx)
}
func (m *nameManager) packageImports(p *ast.PPackage, ctx info.ExternalTypeInfo) string {
	return m.topLevelName(sourcebase.NamesHash(p.Info.ID()), "$IMPORTS_FROM_FRIENDS", ctx)
}
func (m *nameManager) dupPkgInv() string {
	if c:=m.scopedCounters();c!=nil {
		c.dupInv++
		return "$IS_DUP"+strconv.Itoa(int(c.dupInv))
	}
	m.dupInvCounter++
	return "$IS_DUP" + strconv.Itoa(m.dupInvCounter)
}
func (m *nameManager) mainFuncProofObligation(ctx info.ExternalTypeInfo) string {
	return m.topLevelName("$CHECKMAIN", util.MainFuncName, ctx)
}
func (m *nameManager) variable(n string, scope ast.PScope, ctx info.ExternalTypeInfo) string {
	return m.name("V", n, scope, ctx)
}
func (m *nameManager) funcLit(n string, enclosing ast.PFunctionOrMethodDecl, ctx info.ExternalTypeInfo) string {
	return m.nameWithEnclosingFunction("F", n, enclosing, ctx)
}
func (m *nameManager) anonFuncLit(enclosing ast.PFunctionOrMethodDecl, ctx info.ExternalTypeInfo) string {
	return m.nameWithEnclosingFunction("F", "func", enclosing, ctx) + "_" + m.fresh(enclosing, ctx)
}
func (m *nameManager) global(n string, ctx info.ExternalTypeInfo) string { return m.topLevelName("G", n, ctx) }
func (m *nameManager) typ(n string, ctx info.ExternalTypeInfo) string { return m.topLevelName("T", n, ctx) }
func (m *nameManager) field(n string, _ *st.StructT) string { return n + "A" }
func (m *nameManager) function(n string, ctx info.ExternalTypeInfo) string { return m.topLevelName("F", n, ctx) }
func (m *nameManager) closureSpec(n string, ctx info.ExternalTypeInfo) string { return m.topLevelName("CS", n, ctx) }
func (m *nameManager) spec(n string, t *st.InterfaceT, ctx info.ExternalTypeInfo) string {
	return m.topLevelName("S" + m.interfaceName(t), n, ctx)
}
func (m *nameManager) method(n string, t ast.PMethodRecvType, ctx info.ExternalTypeInfo) string {
	switch t := t.(type) {
	case *ast.PMethodReceiveName: return m.topLevelName("M" + t.Typ.GetName(), n, ctx)
	case *ast.PMethodReceiveActualPointer: return m.topLevelName("PM" + t.Typ.GetName(), n, ctx)
	case *ast.PMethodReceiveGhostPointer: return m.topLevelName("PM" + t.Typ.GetName(), n, ctx)
	default: panic(fmt.Sprintf("unexpected receiver type %T", t))
	}
}
func (m *nameManager) builtInMember(tag st.BuiltInMemberTag, dependent []in.Type) string {
	parts := make([]string, len(dependent))
	for i, typ := range dependent {
		// The AST port exposes the binding for Names.serializeType. This cannot
		// be replaced by the AST pretty-printer, which uses a different encoding.
		parts[i] = in.SerializeType(typ)
	}
	return tag.Identifier() + "_BF" + strings.Join(parts, "_")
}
func (m *nameManager) inverse(n string) string { return n[:len(n)-1] }
func (m *nameManager) alias(n string, scope ast.PNode, ctx info.ExternalTypeInfo) string { return n + "_C" + m.fresh(scope, ctx) }
func (m *nameManager) refAlias(n string, scope ast.PNode, ctx info.ExternalTypeInfo) string { return n + "_R" + m.fresh(scope, ctx) }
func (m *nameManager) fresh(scope ast.PNode, ctx info.ExternalTypeInfo) string {
	if c:=m.scopedCounters();c!=nil {
		return c.fresh(m.owner,scope,ctx)
	}
	root := ctx.CodeRoot(scope)
	value := m.nonceCounter[root]
	m.nonceCounter[root] = value+1
	return "N" + strconv.Itoa(value)
}

func startOf(pom *ast.PositionManager, node ast.PNode) sourcebase.Position {
	start, ok := pom.Positions.GetStart(node)
	util.ViolationCondition(ok, func() string { return fmt.Sprintf("could not find the start position of %T", node) })
	return start
}
func relativePosition(node, root ast.PNode, ti info.TypeInfo) string {
	pom := ti.GetTypeInfo().Tree().OriginalRoot().(*ast.PPackage).Positions
	left, right := startOf(pom, node), startOf(pom, root)
	return strings.ReplaceAll(fmt.Sprintf("L$%d$%d", left.Line-right.Line, left.Column-right.Column), "-", "_")
}
func (m *nameManager) relativeId(node ast.PNode, ti info.TypeInfo) string {
	return relativePosition(node, ti.CodeRoot(node), ti)
}
func (m *nameManager) relativeIdEnclosingFuncOrMethodDecl(node ast.PNode, ti info.TypeInfo) string {
	decl, ok := ti.EnclosingFunctionOrMethod(node)
	util.ViolationCondition(ok, func() string { return fmt.Sprintf("could not find enclosing function or method of %T", node) })
	return relativePosition(node, decl, ti)
}
func (m *nameManager) continueLabel(loop ast.PGeneralForStmt, ti info.TypeInfo) string { return m.relativeId(loop, ti) + "$Continue" }
func (m *nameManager) breakLabel(loop ast.PGeneralForStmt, ti info.TypeInfo) string { return m.relativeId(loop, ti) + "$Break" }
func enclosingTargetLoop(n ast.PNode, label ast.SourceAstOption[*ast.PLabelUse], ti info.TypeInfo) ast.PGeneralForStmt {
	var loop ast.PGeneralForStmt
	var ok bool
	if label.IsDefined() { loop, ok = ti.EnclosingLabeledLoopNode(label.Get(), n) } else { loop, ok = ti.EnclosingLoopNode(n) }
	util.ViolationCondition(ok, func() string { return fmt.Sprintf("could not find target loop of %T", n) })
	return loop
}
func (m *nameManager) fetchContinueLabel(n *ast.PContinue, ti info.TypeInfo) string { return m.continueLabel(enclosingTargetLoop(n, n.Label, ti), ti) }
func (m *nameManager) fetchBreakLabel(n *ast.PBreak, ti info.TypeInfo) string { return m.breakLabel(enclosingTargetLoop(n, n.Label, ti), ti) }
func (m *nameManager) inParam(idx int, scope ast.PScope, ctx info.ExternalTypeInfo) string { return m.name("PI", "P"+strconv.Itoa(idx), scope, ctx) }
func (m *nameManager) outParam(idx int, scope ast.PScope, ctx info.ExternalTypeInfo) string { return m.name("PO", "P"+strconv.Itoa(idx), scope, ctx) }
func (m *nameManager) receiver(scope ast.PScope, ctx info.ExternalTypeInfo) string { return m.name("RECV", "R", scope, ctx) }

// Source NameManager belongs to one Desugarer. Read its actual request
// attribution, never a copied generation/scope or cached foreign context.
func (m *nameManager) sourceTextPositions(ctx info.ExternalTypeInfo) *ast.PositionManager {
	if a:=m.owner.scopedAttribution;a!=nil {
		pom,ok:=scopedDesugarPositions(a.scope,a.generation,a.owner(ctx))
		if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source text positions"})}
		return pom
	}
	return ctx.GetTypeInfo().Tree().OriginalRoot().(*ast.PPackage).Positions
}

func (m *nameManager) interfaceName(t *st.InterfaceT) string {
	if t.IsEmpty() { return "empty_interface" } // Names.emptyInterface
	pom := m.sourceTextPositions(contextInfo(t.Context()))
	hash := srcTextName(pom, nodeSlice(t.Decl().Embedded.Values()), nodeSlice(t.Decl().MethSpecs.Values()), nodeSlice(t.Decl().PredSpecs.Values()))
	return "Y$" + m.topLevelName("", hash, contextInfo(t.Context()))
}
func (m *nameManager) declaredType(t *st.DeclaredT) string {
	return m.typ(t.Decl().(*ast.PTypeDef).Left.Name, contextInfo(t.Context()))
}
func (m *nameManager) domain(t *st.DomainT) string {
	pom := m.sourceTextPositions(contextInfo(t.Context()))
	hash := srcTextName(pom, nodeSlice(t.Decl().Funcs.Values()), nodeSlice(t.Decl().Axioms.Values()))
	return "D$" + m.topLevelName("", hash, contextInfo(t.Context()))
}
func (m *nameManager) adt(t *st.DeclaredT) string { return "ADT$" + m.declaredType(t) }
func (m *nameManager) adtField(n string, _ *ast.PTypeDef) string { return n + "A" }
func (m *nameManager) label(n string) string {
	if n == "#lhs" { return "lhs" }
	return n + "_L"
}

func nodeSlice[T ast.PNode](nodes []T) []ast.PNode {
	res := make([]ast.PNode, len(nodes))
	for i, n := range nodes { res[i] = n }
	return res
}
func srcTextName(pom *ast.PositionManager, groups ...[]ast.PNode) string {
	var all []string
	for _, group := range groups {
		part := make([]string, 0, len(group))
		for _, node := range group {
			start,ok := pom.Positions.GetStart(node)
			if !ok{panic(rt.NewNoSuchElementException("None.get"))}
			finish, ok := pom.Positions.GetFinish(node)
			if !ok{panic(rt.NewNoSuchElementException("None.get"))}
			text, ok := pom.Positions.Substring(start, finish)
			if !ok{panic(rt.NewNoSuchElementException("None.get"))}
			part = append(part, strings.Map(func(r rune) rune {
				// Scala Char.isWhitespace delegates to Java Character.isWhitespace.
				if (unicode.IsSpace(r) && r != '\u00a0' && r != '\u0085' && r != '\u2007' && r != '\u202f') || r >= '\x1c' && r <= '\x1f' { return -1 }
				return r
			}, text))
		}
		slices.SortFunc(part, compareScalaStrings)
		all = append(all, part...)
	}
	return sourcebase.NamesHash(strings.Join(all, "|"))
}

type pkgInvariant struct {
	assertion in.Assertion
	duplicable bool
}
type importPreconditions struct {
	pkg *ast.PPackage
	pres []in.Assertion
}
type friendClause struct {
	src *ast.PPackage
	path string
	assertion in.Assertion
}

// packageInitSpecCollector is shared across one sequential desugaring pass.
type packageInitSpecCollector struct {
	nonDupPkgInvs map[*ast.PPackage][]in.Assertion
	dupPkgInvs map[*ast.PPackage][]in.Assertion
	importPreconditions []importPreconditions
	friendClauses []friendClause
}
func newPackageInitSpecCollector() *packageInitSpecCollector {
	return &packageInitSpecCollector{nonDupPkgInvs: make(map[*ast.PPackage][]in.Assertion), dupPkgInvs: make(map[*ast.PPackage][]in.Assertion)}
}
func (c *packageInitSpecCollector) registerPkgInvariants(pkg *ast.PPackage, invs []pkgInvariant) {
	_, hasDup := c.dupPkgInvs[pkg]
	_, hasNonDup := c.nonDupPkgInvs[pkg]
	util.ViolationCondition(!hasDup && !hasNonDup, func() string { return "invariants already registered for " + pkg.Info.ID() })
	var dups, nonDups []in.Assertion
	for _, inv := range invs {
		if inv.duplicable { dups = append(dups, inv.assertion) } else { nonDups = append(nonDups, inv.assertion) }
	}
	c.dupPkgInvs[pkg], c.nonDupPkgInvs[pkg] = dups, nonDups
}
func (c *packageInitSpecCollector) getNonDupPkgInvariants() map[*ast.PPackage][]in.Assertion { return c.nonDupPkgInvs }
func (c *packageInitSpecCollector) getDupPkgInvariants() map[*ast.PPackage][]in.Assertion { return c.dupPkgInvs }
func (c *packageInitSpecCollector) registerImportPresFromPkgUnderVerification(pkg *ast.PPackage, pres []in.Assertion) {
	c.importPreconditions = append(c.importPreconditions, importPreconditions{pkg, pres})
}
func (c *packageInitSpecCollector) getImportsFromPkgUnderVerification() map[*ast.PPackage][]in.Assertion {
	out := make(map[*ast.PPackage][]in.Assertion)
	for _, entry := range c.importPreconditions { out[entry.pkg] = append(out[entry.pkg], entry.pres...) }
	return out
}
func (c *packageInitSpecCollector) registerResourcesForFriends(src *ast.PPackage, path string, res in.Assertion) {
	c.friendClauses = append(c.friendClauses, friendClause{src, path, res})
}
func (c *packageInitSpecCollector) getFriendResourcesFromSrc(pkg *ast.PPackage) []friendClause {
	var out []friendClause
	for _, entry := range c.friendClauses { if entry.src == pkg { out = append(out, entry) } }
	return out
}
func (c *packageInitSpecCollector) getFriendResourcesForDst(path string) []friendClause {
	var out []friendClause
	for _, entry := range c.friendClauses { if entry.path == path { out = append(out, entry) } }
	return out
}

// LookupTable exposes its maps but keeps their key type names private.
// The exact field layouts allow Go to infer those types from the map arguments.
func copyDefinedTypes[K ~struct {
	Name string
	Addressability theory.Addressability
}](dst map[K]in.Type, src map[definedTypeKey]in.Type) {
	for key, typ := range src { dst[K{Name: key.name, Addressability: key.addr}] = typ }
}

func copyProofAliases[K ~string, A ~struct { Impl K; Itf K; Name string }](dst map[A]*in.FPredicateProxy, _ map[K][]in.Type, aliases map[implementationProofPredicateAliasKey]*in.FPredicateProxy) {
	for key, proxy := range aliases { dst[A{Impl: K(key.impl), Itf: K(key.itf), Name: key.name}] = proxy }
}

func setDefinedTypes(table *in.LookupTable, types map[definedTypeKey]in.Type) {
	copyDefinedTypes(table.DefinedTypes(), types)
}
func setProofAliases(table *in.LookupTable, aliases map[implementationProofPredicateAliasKey]*in.FPredicateProxy) {
	copyProofAliases(table.ImplementationProofPredicateAliases(), table.DirectInterfaceImplementations(), aliases)
}
func putStringKey[K ~string, V any](entries map[K]V, key string, value V) { entries[K(key)] = value }
func setInterfaceTables(table *in.LookupTable, implementations map[string]interfaceImplementations, receivers []receiverProxies) {
	for _, entry := range implementations { putStringKey(table.DirectInterfaceImplementations(), entry.itf.String(), entry.types) }
	for _, entry := range receivers { putStringKey(table.DirectMemberProxies(), entry.recv.String(), entry.proxies) }
}
func (d *desugarer) setMemberMaps(table *in.LookupTable) {
	maps.Copy(table.DefinedMethods(), d.definedMethods)
	maps.Copy(table.DefinedFunctions(), d.definedFunctions)
	maps.Copy(table.DefinedMPredicates(), d.definedMPredicates)
	table.RecordMPredicateOrder(d.definedMPredicateOrder)
	maps.Copy(table.DefinedFPredicates(), d.definedFPredicates)
	maps.Copy(table.DefinedFuncLiterals(), d.definedFuncLiterals)
}
func (d *desugarer) typesVector() []in.TopType {
    if d.scopedAttribution!=nil{return d.scopedTypesVector()}
	out := make([]in.TopType, 0, len(d.types))
	for _, name := range slices.Sorted(maps.Keys(d.types)) { out = append(out, d.types[name]) }
	return out
}
func (d *desugarer) lookupTable(members []in.Member) *in.LookupTable {
    if d.scopedAttribution!=nil{return d.scopedLocalLookupTable(members)}
	table := in.NewLookupTable()
	implementations := d.interfaceImplementations()
	d.setMemberMaps(table)
	setDefinedTypes(table, d.definedTypes)
	setProofAliases(table, d.implementationProofPredicateAliases)
	setInterfaceTables(table, implementations, ComputeMemberProxies(members, implementations, d.definedTypes))
	return table
}
func combineLookupTable(desugarers []*desugarer) (*in.LookupTable, []in.Member) {
    if len(desugarers)>0&&desugarers[0]!=nil&&desugarers[0].scopedAttribution!=nil{
        return combineScopedLookupTable(desugarers)
    }
    // Never combine a mixed source/ordinary table through native maps.
    for _,d:=range desugarers{
        if d!=nil&&d.scopedAttribution!=nil{
            panic(scopedLoweringAttributionUnavailable{stage:"mixed global LookupTable construction"})
        }
    }
	table := in.NewLookupTable()
	defined := make(map[definedTypeKey]in.Type)
	implementations := make(map[string]interfaceImplementations)
	var unique []builtInRegistration
	for _, d := range desugarers {
		d.setMemberMaps(table)
		maps.Copy(defined, d.definedTypes)
		setProofAliases(table, d.implementationProofPredicateAliases)
		for key, entry := range d.interfaceImplementations() {
			prev := implementations[key]
			implementations[key] = interfaceImplementations{entry.itf, sortedTypes(append(slices.Clone(prev.types), entry.types...))}
		}
		for _, reg := range d.builtInMembers {
			duplicate := false
			for _, prev := range unique {
				if sameBuiltInKey(prev, reg.tag, reg.args) {
					util.ViolationCondition(sameASTValue(reflect.ValueOf(prev.member), reflect.ValueOf(reg.member)), func() string {
						return fmt.Sprintf("built-in member is not unique, found %s,%s for key (%s,%s)",
							showInternalNode(prev.member), showInternalNode(reg.member), reg.tag.Identifier(), typeVectorString(reg.args))
					})
					duplicate = true
					break
				}
			}
			if !duplicate { unique = append(unique, reg) }
		}
	}
	setDefinedTypes(table, defined)
	var ordinary []in.Member
	for _, member := range table.DefinedMethods() { ordinary = append(ordinary, member) }
	for _, member := range table.DefinedMPredicates() { ordinary = append(ordinary, member) }
	setInterfaceTables(table, implementations, ComputeMemberProxies(ordinary, implementations, defined))

	methods, functions := make(map[string]in.Member), make(map[string]in.Member)
	mpreds, fpreds := make(map[string]in.Member), make(map[string]in.Member)
	for _, reg := range unique {
		switch m := reg.member.(type) {
		case *in.BuiltInMethod:
			table.DefinedMethods()[m.Name.UniqueName] = m
			methods[m.Name.UniqueName] = m
		case *in.BuiltInFunction:
			table.DefinedFunctions()[m.Name.Name] = m
			functions[m.Name.Name] = m
		case *in.BuiltInMPredicate:
			table.DefinedMPredicates()[m.Name.UniqueName] = m
			mpreds[m.Name.UniqueName] = m
		case *in.BuiltInFPredicate:
			table.DefinedFPredicates()[m.Name.Name] = m
			fpreds[m.Name.Name] = m
		}
	}
	var builtIns []in.Member
	for _, category := range []map[string]in.Member{methods, functions, mpreds, fpreds} {
		for _, name := range slices.Sorted(maps.Keys(category)) { builtIns = append(builtIns, category[name]) }
	}
	return table, builtIns
}

// ---- Desugar.scala:409-1027: packages, global declarations, functions, methods, predicates ----

// packageD desugars a package with a `shouldDesugar` function indicating whether a particular member
// should be desugared or skipped (Scala's default argument is `_ => true`). This function assumes that
// all imported packages are desugared before the package under verification.
func (d *desugarer) packageD(p *ast.PPackage, isImportedPkg bool, shouldDesugar func(ast.PMember) bool) *in.Program {
	// registers a package to generate proof obligations for its init code.
	d.registerPkgInitData(p, d.initSpecs, isImportedPkg)
	if !isImportedPkg {
		// The assumption that all imported packages are desugared before the package under verification comes from
		// this line of code - to generate all proof obligations related to initialization, we must have traversed all
		// packages and collected all information that is relevant for initialization.
		d.generatePkgInitProofObligations(p, d.initSpecs)
	}

    if d.scopedAttribution!=nil {
        members:=d.sourcePackageMembers(p,shouldDesugar)
        return d.sourcePackageProgram(p,members)
    }
    var dMembers []in.Member
	var consideredDecls []ast.PMember
	for _, m := range p.Declarations().Values() {
		if x, ok := noGhost(m).(ast.PMember); ok && shouldDesugar(x) {
			consideredDecls = append(consideredDecls, m)
		}
	}

	for _, m := range consideredDecls {
		switch x := noGhost(m).(type) {
		case *ast.PVarDecl:
			// Global Variable Declarations are not handled here. Instead, they are handled together with the
			// rest of the initialization code in the containing file. The corresponding proof obligations are generated
			// in method [generatePkgInitProofObligations].
			continue
		case *ast.PConstDecl:
			for _, c := range d.constDeclD(x) {
				dMembers = append(dMembers, c)
			}
			continue
		case *ast.PMethodDecl:
			dMembers = append(dMembers, d.registerMethod(x))
			continue
		case *ast.PFunctionDecl:
			// registerFunction returns nil for Scala's None (init functions).
			if f := d.registerFunction(x); f != nil {
				dMembers = append(dMembers, f)
			}
			continue
		}
		// The remaining Scala cases match the declaration itself, without NoGhost.
		switch x := m.(type) {
		case *ast.PClosureSpecDecl:
			dMembers = append(dMembers, d.registerClosureSpec(x))
		case *ast.PMPredicateDecl:
			dMembers = append(dMembers, d.registerMPredicate(x))
		case *ast.PFPredicateDecl:
			dMembers = append(dMembers, d.registerFPredicate(x))
		case *ast.PImplementationProof:
			d.registerImplementationProof(x)
		}
	}

	for _, m := range consideredDecls {
		if x, ok := noGhost(m).(*ast.PTypeDef); ok {
			d.desugarAllTypeDefVariants(x)
		}
	}

	// `AdditionalMembers.finalizedMembers ++ missingImplProofs`, evaluated left to right.
	members := append([]in.Member(nil), dMembers...)
	members = append(members, d.finalizedMembers()...)
	members = append(members, d.missingImplProofs()...)

	// built-in members are not (yet) added to the program's members or the lookup table
	// instead, they remain only accessible via this desugarer's getter function.
	// The `combine` function will treat all built-in members across packages (i.e. desugarers) and update the
	// program's members and lookup table accordingly
	table := d.lookupTable(members)

	return in.NewProgram(d.typesVector(), members, table, d.meta(p, d.info))
}

func (d *desugarer) globalVarDeclD(decl *ast.PVarDecl) *in.GlobalVarDecl {
    if d.scopedAttribution!=nil{return d.sourceGlobalVarDeclD(decl)}
	util.ViolationCondition(
		// single-assign
		decl.Left.Len() == decl.Right.Len() ||
			// all variables are declared with the default value of their types
			decl.Right.Len() == 0 ||
			// multi-assign
			decl.Right.Len() == 1,
		func() string { return "Unexpected case reached" })
	src := d.meta(decl, d.info)
	regulars := make([]st.Regular, 0, decl.Left.Len())
	for _, l := range decl.Left.Values() {
		regulars = append(regulars, d.loweringRegular(d.info, l))
	}
	gvars := make([]*in.GlobalVar, 0, len(regulars))
	for _, r := range regulars {
		switch e := r.(type) {
		case *st.GlobalVariable:
			gvars = append(gvars, d.globalVarD(e, src))
		case *st.Wildcard:
			// wildcards are considered exclusive as they cannot be referenced anywhere else
			typ := d.typeD(d.loweringIdType(d.info, e.Decl), theory.Wildcard, src)
			scope := d.loweringCodeRoot(d.info, decl).(*ast.PPackage)
			gvars = append(gvars, d.freshGlobalVar(typ, scope, contextInfo(e.Context()), src))
		default:
			util.Violation(fmt.Sprintf("Expected a global variable or wildcard, but instead got %v", e))
		}
	}
	exps := make([]w[in.Expr], 0, decl.Right.Len())
	for _, e := range decl.Right.Values() {
		exps = append(exps, d.exprD(emptyFunctionContext(), d.info, e))
	}

	// assume builds `in.Assume(in.ExprAssertion(in.GhostEqCmp(l, r)(src))(src))(src)`.
	assume := func(l *in.GlobalVar, r in.Expr) in.Stmt {
		return in.NewAssume(in.NewExprAssertion(in.NewGhostEqCmp(l, r, src), src), src)
	}
	isShared := func(v *in.GlobalVar) bool { return v.GetTyp().GetAddressability().IsShared() }

	if decl.Right.Len() == 0 {
		// assign to all variables its default value:
		assignsToDefault := make([]in.Stmt, 0, len(gvars))
		for _, v := range gvars {
			if isShared(v) {
				assignsToDefault = append(assignsToDefault,
					d.singleAss(in.NewAssigneeVar(v), in.NewDfltVal(v.GetTyp().WithAddressability(theory.Exclusive), src), src))
			} else {
				assignsToDefault = append(assignsToDefault, assume(v, in.NewDfltVal(v.GetTyp(), src)))
			}
		}
		return in.NewGlobalVarDecl(gvars, assignsToDefault, src)
	} else if decl.Right.Len() == 1 && decl.Right.Len() != decl.Left.Len() {
		// multi-assign mode:
		assigns := d.writer.Block(mapW(exps[0], func(e in.Expr) in.Stmt {
			// the desugared expression should have the same arity as the number of variables on the lhs of the assignment
			t, ok := e.(*in.Tuple)
			if !ok || len(t.Args) != len(gvars) {
				util.Violation(fmt.Sprintf("Expected this case to be unreachable, but found %v instead.", e))
			}
			stmts := make([]in.Stmt, 0, len(gvars))
			for i, l := range gvars {
				if isShared(l) {
					stmts = append(stmts, d.singleAss(in.NewAssigneeVar(l), t.Args[i], src))
				} else {
					stmts = append(stmts, assume(l, t.Args[i]))
				}
			}
			return in.NewBlock([]in.BlockDeclaration{}, stmts, src)
		}))
		return in.NewGlobalVarDecl(gvars, []in.Stmt{assigns}, src)
	}
	// single-assign mode:
	assigns := make([]in.Stmt, 0, len(gvars))
	for i, l := range gvars {
		assigns = append(assigns, d.writer.Block(mapW(exps[i], func(r in.Expr) in.Stmt {
			if isShared(l) {
				return d.singleAss(in.NewAssigneeVar(l), r, src)
			}
			return assume(l, r)
		})))
	}
	return in.NewGlobalVarDecl(gvars, assigns, src)
}

func (d *desugarer) globalVarD(v *st.GlobalVariable, src sourceMeta) *in.GlobalVar {
	addr := theory.Exclusive
	if v.Addressable() {
		addr = theory.Shared
	}
	typ := d.typeD(d.loweringIdType(contextInfo(v.Context()), v.Id()), addr, src)
	proxy := d.globalVarProxyD(v)
	return in.NewGlobalVar(proxy, typ, src)
}

func (d *desugarer) globalVarProxyD(v *st.GlobalVariable) *in.GlobalVarProxy {
	context := contextInfo(v.Context()).GetTypeInfo()
	name := d.idName(v.Id(), context)
	return in.NewGlobalVarProxy(v.Id().GetName(), name, d.meta(v.Decl, context))
}

func (d *desugarer) openInvsVar() *in.LocalVar {
	return in.NewLocalVar(
		"openInvariants",
		in.NewSetT(
			in.NewPredT([]in.Type{}, theory.ExclusiveVariable),
			theory.ExclusiveVariable),
		reporting.ParserInternalSingleton)
}

// containsCriticalRegion returns whether the subtree rooted at `n` contains a critical region. Function
// literals are not inspected, given that their bodies are desugared separately and get their own
// `openInvariants` set. The `openInvariants` set is only modified by the encoding of
// critical regions, so members whose bodies do not contain a critical region do not need
// the set at all, and loops whose bodies do not contain a critical region cannot modify it
// (and thus, do not need a loop invariant preserving its value).
func (d *desugarer) containsCriticalRegion(n ast.PNode) bool {
	switch n.(type) {
	case *ast.PCritical:
		return true
	case *ast.PClosureDecl:
		return false
	}
	for _, s := range utility.Subnodes(n) {
		if d.containsCriticalRegion(s) {
			return true
		}
	}
	return false
}

func (d *desugarer) constDeclD(block *ast.PConstDecl) []*in.GlobalConstDecl {
    if d.scopedAttribution!=nil{return d.sourceConstDeclD(block).Values()}
	var decls []*in.GlobalConstDecl
	for _, spec := range block.Specs.Values() {
		decls = append(decls, d.constSpecD(spec)...)
	}
	return decls
}

func (d *desugarer) constSpecD(decl *ast.PConstSpec) []*in.GlobalConstDecl {
    if d.scopedAttribution!=nil{return d.sourceConstSpecD(decl).Values()}
	var decls []*in.GlobalConstDecl
	for _, l := range decl.Left.Values() {
		switch sc := d.loweringRegular(d.info, l).(type) {
		case *st.SingleConstant:
			src := d.meta(sc.IdDef, d.info)
			gVar := d.globalConstD(sc, src)
			x := d.underlyingType(gVar.GetTyp())
			// The original integer guard is after the exclusive Bool/String
			// patterns and before the Permission pattern. It is not eager.
			b, isBool := x.(*in.BoolT)
			str, isString := x.(*in.StringT)
			p, isPerm := x.(*in.PermissionT)
			isExclusiveInt := func() bool {
				_, isInt := d.underlyingType(x).(*in.IntT)
				return isInt && x.GetAddressability() == theory.Exclusive
			}
			var lit in.Lit
			switch {
			case isBool && b.GetAddressability() == theory.Exclusive:
				constValue, ok := d.loweringBoolConstant(contextInfo(sc.Context()), sc.Exp)
				requireDefined(ok)
				lit = in.NewBoolLit(constValue, src)
			case isString && str.GetAddressability() == theory.Exclusive:
				constValue, ok := d.loweringStringConstant(contextInfo(sc.Context()), sc.Exp)
				requireDefined(ok)
				lit = in.NewStringLit(constValue, src)
			case isExclusiveInt():
				constValue, ok := d.loweringIntConstant(contextInfo(sc.Context()), sc.Exp)
				requireDefined(ok)
				lit = in.NewIntLit(constValue, util.UnboundedInteger, util.Decimal, src)
			case isPerm && p.GetAddressability() == theory.Exclusive:
				dividend, divisor, ok := d.loweringPermConstant(contextInfo(sc.Context()), sc.Exp)
				requireDefined(ok)
				lit = in.NewPermLit(dividend, divisor, src)
			default:
				panic(rt.NewNotImplementedError("an implementation is missing")) // `case _ => ???`
			}
			decls = append(decls, in.NewGlobalConstDecl(gVar, lit, src))
		case *st.Wildcard:
			// Constants defined with the blank identifier can be safely ignored as they
			// must be computable statically (and thus do not have side effects) and
			// they can never be read
		default:
			panic(rt.NewNotImplementedError("an implementation is missing")) // `case _ => ???`
		}
	}
	return decls
}

// requireDefined is the failure of Scala's `Option.get` on None.
func requireDefined(ok bool) {
	if !ok {
		panic(rt.NewNoSuchElementException("None.get"))
	}
}

// desugarAllTypeDefVariants desugars a defined type for each addressability modifier to register them
// with [[definedTypes]].
//
// Note: Alternatively, we could return the set of type definitions directly.
//
//	However, currently, this would require to have versions of [[typeD]].
func (d *desugarer) desugarAllTypeDefVariants(decl *ast.PTypeDef) {
	d.typeD(d.loweringDeclaredSymbType(d.info, decl), theory.Shared, d.meta(decl, d.info))
	d.typeD(d.loweringDeclaredSymbType(d.info, decl), theory.Exclusive, d.meta(decl, d.info))
}

func (d *desugarer) desugarBackendAnnotations(annotations []*ast.PBackendAnnotation) []*util.BackendAnnotation {
	res := make([]*util.BackendAnnotation, 0, len(annotations))
	for _, a := range annotations {
        if d.scopedAttribution!=nil{
            // Actual original PBackendAnnotation(key,value) constructor
            // forwards the existing values Vector, not its copied contents.
            annotation,known:=util.NewScopedSourceBackendAnnotation(a.Key,a.Values)
            if !known{panic(scopedLoweringAttributionUnavailable{stage:"source BackendAnnotation values Vector"})}
            res=append(res,annotation)
            continue
        }
        annotation := util.NewBackendAnnotation(a.Key, a.Values.Values())
		res = append(res, &annotation)
	}
	return res
}

// functionOrClosureDecl carries the Scala trait members args, result and spec of PFunctionOrClosureDecl.
// Its fourth member, body, is read through functionOrClosureBody.
type functionOrClosureDecl interface {
	ast.PFunctionOrClosureDecl
	GetArgs() []ast.PParameter
	GetResult() *ast.PResult
	GetSpec() *ast.PFunctionSpec
}

// functionOrClosureBody is PFunctionOrClosureDecl.body; PClosureSpecDecl overrides it with None.
func functionOrClosureBody(decl functionOrClosureDecl) ast.SourceAstOption[*ast.SourceBodyPair] {
	switch x := decl.(type) {
	case *ast.PFunctionDecl:
		return x.Body
	case *ast.PClosureDecl:
		return x.Body
	case *ast.PClosureSpecDecl:
		return ast.NewSourceAstNone[*ast.SourceBodyPair]()
	}
	panic(fmt.Sprintf("scala.MatchError: %v", decl))
}

// dummyReturn is `_ => _ => in.Seqn(Vector.empty)(src)`.
func dummyReturn(src sourceMeta) func([]in.Expr, sourceMeta) in.Stmt {
	return func([]in.Expr, sourceMeta) in.Stmt { return in.NewSeqn([]in.Stmt{}, src) }
}

// inParamWithSub, capturedVarWithSub and outParamWithSub are the Scala pairs returned by inParameterD and
// receiverD, capturedVarD, and outParameterD. A nil sub is Scala's None.
type inParamWithSub struct {
	par *in.ParameterIn
	sub *in.LocalVar
}

type capturedVarWithSub struct {
	par *in.ParameterIn
	sub *in.LocalVar
}

type outParamWithSub struct {
	par *in.ParameterOut
	sub *in.LocalVar
}

// inParametersD is `args.zipWithIndex map { case (p,i) => inParameterD(p, i, info) }` followed by the
// first component of `unzip`.
func (d *desugarer) inParametersD(params []ast.PParameter, ti info.TypeInfo) ([]inParamWithSub, []*in.ParameterIn) {
	withSubs := make([]inParamWithSub, 0, len(params))
	pars := make([]*in.ParameterIn, 0, len(params))
	for i, p := range params {
		par, sub := d.inParameterD(p, i, ti)
		withSubs = append(withSubs, inParamWithSub{par, sub})
		pars = append(pars, par)
	}
	return withSubs, pars
}

// outParametersD is the outParameterD counterpart of inParametersD.
func (d *desugarer) outParametersD(params []ast.PParameter, ti info.TypeInfo) ([]outParamWithSub, []*in.ParameterOut) {
	withSubs := make([]outParamWithSub, 0, len(params))
	pars := make([]*in.ParameterOut, 0, len(params))
	for i, p := range params {
		par, sub := d.outParameterD(p, i, ti)
		withSubs = append(withSubs, outParamWithSub{par, sub})
		pars = append(pars, par)
	}
	return withSubs, pars
}

// capturedVarsD is `captured map capturedVarD` for the variables captured by decl; only closures capture.
func (d *desugarer) capturedVarsD(decl functionOrClosureDecl, ti info.TypeInfo) ([]ast.PIdnNode, []capturedVarWithSub) {
	var captured []ast.PIdnNode
	if c, ok := decl.(*ast.PClosureDecl); ok {
		captured = d.loweringCapturedLocalVariables(ti, c)
	}
	withSubs := make([]capturedVarWithSub, 0, len(captured))
	for _, v := range captured {
		par, sub := d.capturedVarD(v)
		withSubs = append(withSubs, capturedVarWithSub{par, sub})
	}
	return captured, withSubs
}

// capturedAliasesD is
// `captured.map { v => in.Ref(localVarD(outerCtx, info)(v))(meta(v, info)) } zip capturedPar`.
func (d *desugarer) capturedAliasesD(captured []ast.PIdnNode, withSubs []capturedVarWithSub, outerCtx *functionContext, ti info.TypeInfo) []struct {
	F0 in.Expr
	F1 *in.ParameterIn
} {
	res := make([]struct {
		F0 in.Expr
		F1 *in.ParameterIn
	}, 0, len(captured))
	for i, v := range captured {
		res = append(res, struct {
			F0 in.Expr
			F1 *in.ParameterIn
		}{in.RefOf(d.localVarD(outerCtx, ti, v), d.meta(v, ti)), withSubs[i].par})
	}
	return res
}

// addInParameters extends ctx with `id -> p` for every named parameter.
// The substitution has to be added since otherwise the parameter is translated as an addressable variable
// TODO: another, maybe more consistent, option is to always add a context entry
func (d *desugarer) addInParameters(ctx *functionContext, params []ast.PParameter, withSubs []inParamWithSub, ti info.TypeInfo) {
	for i, param := range params {
		if n, ok := noGhost(param).(*ast.PNamedParameter); ok {
			d.loweringAddSubst(ctx, n.Id, withSubs[i].par, ti)
		}
	}
}

// addInParameterAliases extends ctx with `id -> q` for every named parameter that has an alias q.
func (d *desugarer) addInParameterAliases(ctx *functionContext, params []ast.PParameter, withSubs []inParamWithSub, ti info.TypeInfo) {
	for i, param := range params {
		if n, ok := noGhost(param).(*ast.PNamedParameter); ok && withSubs[i].sub != nil {
			d.loweringAddSubst(ctx, n.Id, withSubs[i].sub, ti)
		}
	}
}

// addOutParameters extends ctx with `id -> p` for every named result.
func (d *desugarer) addOutParameters(ctx *functionContext, outs []ast.PParameter, withSubs []outParamWithSub, ti info.TypeInfo) {
	for i, out := range outs {
		if n, ok := noGhost(out).(*ast.PNamedParameter); ok {
			d.loweringAddSubst(ctx, n.Id, withSubs[i].par, ti)
		}
	}
}

// addOutParameterAliases extends ctx with `id -> q` for every named result that has an alias q.
func (d *desugarer) addOutParameterAliases(ctx *functionContext, outs []ast.PParameter, withSubs []outParamWithSub, ti info.TypeInfo) {
	for i, out := range outs {
		if withSubs[i].sub == nil {
			continue
		}
		switch n := noGhost(out).(type) {
		case *ast.PNamedParameter:
			d.loweringAddSubst(ctx, n.Id, withSubs[i].sub, ti)
		case *ast.PUnnamedParameter:
			util.Violation("cannot have an alias for an unnamed parameter")
		}
	}
}

// addCapturedVar extends ctx with `v -> *p`.
func (d *desugarer) addCapturedVar(ctx *functionContext, v ast.PIdnNode, p in.Expr, ti info.TypeInfo) {
	src := d.meta(v, ti)
	d.loweringAddSubst(ctx, v, in.NewDeref(p, d.underlyingType(p.GetTyp()), src), ti)
}

// specificationsD is `asserts map specificationD(ctx, info)`.
func (d *desugarer) specificationsD(ctx *functionContext, ti info.TypeInfo, asserts []ast.PExpression) []in.Assertion {
	res := make([]in.Assertion, 0, len(asserts))
	for _, a := range asserts {
		res = append(res, d.specificationD(ctx, ti, a))
	}
	return res
}

// terminationMeasuresD is `sequence(measures map terminationMeasureD(ctx, info, false)).res`.
func (d *desugarer) terminationMeasuresD(ctx *functionContext, ti info.TypeInfo, measures []ast.PTerminationMeasure) []in.TerminationMeasure {
	ws := make([]w[in.TerminationMeasure], 0, len(measures))
	for _, m := range measures {
		ws = append(ws, d.terminationMeasureD(ctx, ti, false, m))
	}
	_, _, res := sequence(ws).Run()
	return res
}

// Actual predicate body Option.map, source Some allocated after callback.
func(d *desugarer)sourcePredicateBodyD(ctx *functionContext,ti info.TypeInfo,body ast.SourceAstOption[ast.PExpression])ast.SourceAstOption[in.Assertion]{
    if !ast.SourceAstOptionKnown(body){panic(scopedLoweringAttributionUnavailable{stage:"actual predicate body Option"})}
    if body.IsEmpty(){return ast.NewSourceAstNone[in.Assertion]()}
    return ast.NewSourceAstSome[in.Assertion](d.specificationD(ctx,ti,body.Get()))
}

// optSpecificationD is `body.map{ s => specificationD(ctx, info)(s) }`.
func (d *desugarer) optSpecificationD(ctx *functionContext, ti info.TypeInfo, body ast.SourceAstOption[ast.PExpression]) in.AssertionOpt {
	if body.IsEmpty() {
		return in.AssertionOpt{}
	}
	return in.AssertionOpt{Value: d.specificationD(ctx, ti, body.Get()), Defined: true}
}

// assignReturnsD is the local function `assignReturns` that functionMemberOrLitD and methodD both define.
func (d *desugarer) assignReturnsD(returnsWithSubs []outParamWithSub, decl ast.PNode) func([]in.Expr, sourceMeta) in.Stmt {
	// returnsMergedWithSubs = returnsWithSubs.map{ case (p,s) => s.getOrElse(p) }
	returnsMergedWithSubs := make([]in.AssignableVar, 0, len(returnsWithSubs))
	for _, r := range returnsWithSubs {
		if r.sub != nil {
			returnsMergedWithSubs = append(returnsMergedWithSubs, r.sub)
		} else {
			returnsMergedWithSubs = append(returnsMergedWithSubs, r.par)
		}
	}
    return d.assignReturnsFromMerged(returnsWithSubs,returnsMergedWithSubs,decl)
}
func(d *desugarer)assignReturnsFromMerged(returnsWithSubs []outParamWithSub,returnsMergedWithSubs []in.AssignableVar,decl ast.PNode)func([]in.Expr,sourceMeta)in.Stmt{
	return func(rets []in.Expr, src sourceMeta) in.Stmt {
		if len(rets) == 0 {
			return in.NewReturn(src)
		} else if len(rets) == len(returnsWithSubs) {
			stmts := make([]in.Stmt, 0, len(rets)+1)
			for i, p := range returnsMergedWithSubs {
				stmts = append(stmts, d.singleAss(in.NewAssigneeVar(p), rets[i], src))
			}
			return in.NewSeqn(append(stmts, in.NewReturn(src)), src)
		} else if len(rets) == 1 { // multi assignment
			lefts := make([]in.Assignee, 0, len(returnsMergedWithSubs))
			for _, v := range returnsMergedWithSubs {
				lefts = append(lefts, in.NewAssigneeVar(v))
			}
			return in.NewSeqn([]in.Stmt{
				d.multiassD(lefts, rets[0], decl, src),
				in.NewReturn(src),
			}, src)
		}
		util.Violation(fmt.Sprintf("found %d returns but expected 0, 1, or %d", len(rets), len(returnsWithSubs)))
		return nil
	}
}

// inParameterInits is p1' := p1; ... ; pn' := pn
func (d *desugarer) inParameterInits(withSubs []inParamWithSub) []in.Stmt {
	var inits []in.Stmt
	for _, a := range withSubs {
		if a.sub != nil {
			inits = append(inits, d.singleAss(in.NewAssigneeVar(a.sub), a.par, a.par.GetInfo()))
		}
	}
	return inits
}

// resultAssignmentsD is r1 := r1'; .... rn := rn'
func (d *desugarer) resultAssignmentsD(withSubs []outParamWithSub) []in.Stmt {
	assignments := []in.Stmt{}
	for _, r := range withSubs {
		if r.sub != nil {
			assignments = append(assignments, d.singleAss(in.NewAssigneeVar(r.par), r.sub, r.par.GetInfo()))
		}
	} // :+ in.Return()(fsrc)
	return assignments
}

// methodBodyD assembles the body shared by functionMemberOrLitD and methodD. vars are the aliases in
// declaration order, without openInvsVar; inits are the statements between initialization and the block.
func (d *desugarer) methodBodyD(ctx *functionContext, s *ast.PBlock, vars []*in.LocalVar, inits []in.Stmt, resultAssignments []in.Stmt, fsrc sourceMeta) *in.MethodBody {
	if d.containsCriticalRegion(s) {
		vars = append(vars, d.openInvsVar())
	}
	decls := make([]in.BlockDeclaration, 0, len(vars))
	body := make([]in.Stmt, 0, len(vars)+len(inits)+1)
	for _, v := range vars {
		decls = append(decls, v)
		body = append(body, in.NewInitialization(v, v.GetInfo()))
	}
	body = append(body, inits...)
	body = append(body, d.blockD(ctx, d.info, s))
	return in.NewMethodBody(decls, in.NewMethodBodySeqn(body, fsrc), resultAssignments, fsrc)
}

// pureBodyD is the `decl.body.map` of pureFunctionMemberOrLitD and pureMethodD.
func (d *desugarer) pureBodyD(ctx *functionContext, ti info.TypeInfo, body ast.SourceAstOption[*ast.SourceBodyPair], returns []*in.ParameterOut) in.ExprOpt {
	if !body.IsDefined() {
		return in.ExprOpt{}
	}
	stmts := body.Get().Second().NonEmptyStmts().Values()
	if len(stmts) == 1 {
		if ret, ok := stmts[0].(*ast.PReturn); ok && ret.Exps.Len() == 1 {
			res := d.pureExprD(ctx, ti, ret.Exps.Values()[0])
			return in.ExprOpt{Value: d.implicitConversion(res.GetTyp(), returns[0].GetTyp(), res), Defined: true}
		}
	}
	rendered := make([]string, 0, len(stmts))
	for _, s := range stmts {
		rendered = append(rendered, s.String())
	}
	util.Violation("unexpected pure function body: Vector(" + strings.Join(rendered, ", ") + ")")
	return in.ExprOpt{}
}

func (d *desugarer) functionD(decl *ast.PFunctionDecl) in.FunctionMember {
	if decl.Spec.IsPure {
		return d.pureFunctionD(decl)
	}

	name := d.functionProxyD(decl, d.info)
	fsrc := d.meta(decl, d.info)
	functionInfo := d.functionMemberOrLitD(decl, fsrc, emptyFunctionContext().copyWith(dummyReturn(fsrc)))
    if d.scopedAttribution!=nil{
        return in.NewSourceImpureFunction(name,functionInfo.sourceImpureFields(),fsrc)
    }

	return in.NewFunction(name, functionInfo.args, functionInfo.results, functionInfo.pres, functionInfo.posts,
		functionInfo.terminationMeasures, functionInfo.backendAnnotations, functionInfo.body, fsrc)
}

// functionInfo mirrors `private case class FunctionInfo`. A nil body is Scala's None.
type functionInfo struct {
	args     []*in.ParameterIn
	captured []struct {
		F0 in.Expr
		F1 *in.ParameterIn
	}
	results             []*in.ParameterOut
	pres                []in.Assertion
	posts               []in.Assertion
	terminationMeasures []in.TerminationMeasure
	backendAnnotations  []*util.BackendAnnotation
	body                *in.MethodBody
    sourceCapturedAliases in.SourceDesugarResultVector[*sourceCapturedAliasEntry]
    sourceArgs in.SourceDesugarResultVector[*in.ParameterIn]
    sourceResults in.SourceDesugarResultVector[*in.ParameterOut]
    sourcePres,sourcePosts in.SourceDesugarResultVector[in.Assertion]
    sourceTermination in.SourceDesugarResultVector[in.TerminationMeasure]
    sourceAnnotations in.SourceDesugarResultVector[*util.BackendAnnotation]
    sourceBody ast.SourceAstOption[*in.MethodBody]
}
func(f functionInfo)sourceImpureFields()in.SourceImpureMemberFields{
    return in.SourceImpureMemberFields{Args:f.sourceArgs,Results:f.sourceResults,Pres:f.sourcePres,Posts:f.sourcePosts,Termination:f.sourceTermination,Annotations:f.sourceAnnotations,Body:f.sourceBody}
}

func (d *desugarer) functionMemberOrLitD(decl functionOrClosureDecl, fsrc sourceMeta, outerCtx *functionContext) functionInfo {
    var spec *ast.PFunctionSpec
    if d.scopedAttribution==nil{spec=decl.GetSpec()}
    var outs []ast.PParameter
    var argsWithSubs []inParamWithSub
    var args []*in.ParameterIn
    var sourceArgs sourceInParameterResults
    if d.scopedAttribution!=nil{
        sourceArgs=d.sourceInParametersD(sourceFunctionOrClosureArgs(decl),d.info)
        argsWithSubs,args=sourceArgs.native()
    }else{
        outs=decl.GetResult().Outs.Values()
        argsWithSubs,args=d.inParametersD(decl.GetArgs(),d.info)
    }

    var captured []ast.PIdnNode
    var capturedWithSubs []capturedVarWithSub
    var sourceCaptured sourceCapturedResults
    if d.scopedAttribution!=nil{
        sourceCaptured=d.sourceCapturedVarsD(decl,d.info)
    }else{captured,capturedWithSubs=d.capturedVarsD(decl,d.info)}

    var returnsWithSubs []outParamWithSub
    var returns []*in.ParameterOut
    var sourceReturns sourceOutParameterResults
    var assignReturns func([]in.Expr,sourceMeta)in.Stmt
    if d.scopedAttribution!=nil{
        actualOuts:=decl.GetResult().Outs
        sourceReturns=d.sourceImpureOutParametersD(actualOuts,d.info)
        returnsWithSubs,returns=sourceReturns.native()
        outs=actualOuts.Values()
        assignReturns=d.assignReturnsFromMerged(returnsWithSubs,sourceReturns.merged.Values(),decl)
    }else{
        returnsWithSubs,returns=d.outParametersD(outs,d.info)
        assignReturns=d.assignReturnsD(returnsWithSubs,decl)
    }

	// create context for spec translation
	specCtx := outerCtx.copyWith(assignReturns)

	// extent context
	d.addInParameters(specCtx, decl.GetArgs(), argsWithSubs, d.info)

	// replace captured variables in function literals
    if d.scopedAttribution!=nil{
        d.sourceCapturedSpecBind(specCtx,sourceCaptured,d.info)
    }else{
	for i, v := range captured {
		// we use a newly-generated pointer parameter p to replace captured variable v (v -> *p)
		// p is treated as a normal argument, information about the original variable is kept in the function literal object
		d.addCapturedVar(specCtx, v, capturedWithSubs[i].par, d.info)
	}
    }

	d.addOutParameters(specCtx, outs, returnsWithSubs, d.info)

	// translate pre- and postconditions and termination measures
    var pres,posts []in.Assertion
    var terminationMeasures []in.TerminationMeasure
    var sourcePres,sourcePosts in.SourceDesugarResultVector[in.Assertion]
    var sourceTermination in.SourceDesugarResultVector[in.TerminationMeasure]
    if d.scopedAttribution!=nil{
        sourcePres=d.sourceSpecificationsD(specCtx,d.info,decl.GetSpec().SourcePresExpressions())
        sourcePosts=d.sourceSpecificationsD(specCtx,d.info,decl.GetSpec().SourcePostsExpressions())
        sourceTermination=d.sourceTerminationMeasuresD(specCtx,d.info,decl.GetSpec().TerminationMeasures)
        pres,posts,terminationMeasures=sourcePres.Values(),sourcePosts.Values(),sourceTermination.Values()
    }else{
        pres=d.specificationsD(specCtx,d.info,spec.Pres())
        posts=d.specificationsD(specCtx,d.info,spec.Posts())
        terminationMeasures=d.terminationMeasuresD(specCtx,d.info,spec.TerminationMeasures.Values())
    }

	// p1' := p1; ... ; pn' := pn
    var sourceArgInits in.SourceDesugarResultVector[in.Stmt]
    var argInits []in.Stmt
    if d.scopedAttribution!=nil{
        sourceArgInits=d.sourceArgInits(sourceArgs)
        argInits=sourceArgInits.Values()
    }else{argInits=d.inParameterInits(argsWithSubs)}

	// c1' := c1; ...; cn' := cn
    var sourceCapturedInits in.SourceDesugarResultVector[in.Stmt]
	var capturedInits []in.Stmt
    if d.scopedAttribution!=nil{
        sourceCapturedInits=d.sourceCapturedInits(sourceCaptured)
    }else{
	for _, c := range capturedWithSubs {
		capturedInits = append(capturedInits, d.singleAss(in.NewAssigneeVar(c.sub), c.par, c.par.GetInfo()))
	}
    }

	// r1 := r1'; .... rn := rn'
    var sourceAssignments in.SourceDesugarResultVector[in.Stmt]
    var resultAssignments []in.Stmt
    if d.scopedAttribution!=nil{
        sourceAssignments=d.sourceResultAssignments(sourceReturns)
        resultAssignments=sourceAssignments.Values()
    }else{resultAssignments=d.resultAssignmentsD(returnsWithSubs)}

	// create context for body translation
	ctx := outerCtx.copyWith(assignReturns)

	// extent context
	d.addInParameterAliases(ctx, decl.GetArgs(), argsWithSubs, d.info)

    if d.scopedAttribution!=nil{
        d.sourceCapturedLocalBind(ctx,sourceCaptured,d.info)
    }else{
	for i, v := range captured {
		d.addCapturedVar(ctx, v, capturedWithSubs[i].sub, d.info)
	}
    }

	d.addOutParameterAliases(ctx, outs, returnsWithSubs, d.info)

    var capturedWithAliases []sourceCapturedAliasEntry
    var sourceCapturedAliases in.SourceDesugarResultVector[*sourceCapturedAliasEntry]
    if d.scopedAttribution!=nil{
        sourceCapturedAliases=d.sourceCapturedAliasesD(sourceCaptured,outerCtx,d.info)
        capturedWithAliases=sourceCapturedAliasProjection(sourceCapturedAliases)
    }else{capturedWithAliases=d.capturedAliasesD(captured,capturedWithSubs,outerCtx,d.info)}

	var bodyOpt *in.MethodBody
    var sourceBody ast.SourceAstOption[*in.MethodBody]
	if body := functionOrClosureBody(decl); body.IsDefined() {
        if d.scopedAttribution!=nil{
            bodyOpt=d.scopedSourceImpureMethodBody(ctx,body.Get().Second(),
                func()sourceBodyVector[in.BlockDeclaration]{return sourceBodyAliasFlatten(sourceArgs.unzipped.aliases)},
                func()sourceBodyVector[in.BlockDeclaration]{return sourceBodyKnown(sourceCaptured.unzipped.aliases)},
                sourceReturns.unzipped.aliases,sourceArgInits,sourceCapturedInits,sourceAssignments,fsrc)
        }else{
		var vars []*in.LocalVar
		for _, a := range argsWithSubs {
			if a.sub != nil {
				vars = append(vars, a.sub)
			}
		}
		for _, c := range capturedWithSubs {
			vars = append(vars, c.sub)
		}
		for _, r := range returnsWithSubs {
			if r.sub != nil {
				vars = append(vars, r.sub)
			}
		}
		bodyOpt = d.methodBodyD(ctx, body.Get().Second(), vars, append(argInits, capturedInits...), resultAssignments, fsrc)
        }
        if d.scopedAttribution!=nil{sourceBody=ast.NewSourceAstSome(bodyOpt)}
	}else if d.scopedAttribution!=nil{sourceBody=ast.NewSourceAstNone[*in.MethodBody]()}

    var annotations []*util.BackendAnnotation
    var sourceAnnotations in.SourceDesugarResultVector[*util.BackendAnnotation]
    if d.scopedAttribution!=nil{
        sourceAnnotations=d.sourceBackendAnnotations(decl.GetSpec().BackendAnnotations)
        annotations=sourceAnnotations.Values()
    }else{annotations=d.desugarBackendAnnotations(spec.BackendAnnotations.Values())}
	result:=functionInfo{
		args:                args,
		captured:            capturedWithAliases,
		results:             returns,
		pres:                pres,
		posts:               posts,
		terminationMeasures: terminationMeasures,
		backendAnnotations:  annotations,
		body:                bodyOpt,
        sourceCapturedAliases:sourceCapturedAliases,
        sourcePres:sourcePres,sourcePosts:sourcePosts,sourceTermination:sourceTermination,sourceAnnotations:sourceAnnotations,sourceBody:sourceBody,
	}
    if d.scopedAttribution!=nil{
        result.sourceArgs=sourceArgs.unzipped.parameters
        result.sourceResults=sourceReturns.unzipped.parameters
    }
    return result
}

func (d *desugarer) pureFunctionD(decl *ast.PFunctionDecl) *in.PureFunction {
	name := d.functionProxyD(decl, d.info)
	fsrc := d.meta(decl, d.info)
	funcInfo := d.pureFunctionMemberOrLitD(decl, fsrc, emptyFunctionContext().copyWith(dummyReturn(fsrc)), d.info)
    if funcInfo.source!=nil{return in.NewSourcePureFunction(name,funcInfo.source.memberFields(),funcInfo.source.opaque,fsrc)}

	return in.NewPureFunction(name, funcInfo.args, funcInfo.results, funcInfo.pres,
		funcInfo.posts, funcInfo.terminationMeasures, funcInfo.backendAnnotations, funcInfo.body, funcInfo.isOpaque, fsrc)
}

// pureFunctionInfo mirrors `private case class PureFunctionInfo`.
type pureFunctionInfo struct {
    source *sourcePureFunctionFields
	args     []*in.ParameterIn
	captured []struct {
		F0 in.Expr
		F1 *in.ParameterIn
	}
	results             []*in.ParameterOut
	pres                []in.Assertion
	posts               []in.Assertion
	terminationMeasures []in.TerminationMeasure
	backendAnnotations  []*util.BackendAnnotation
	body                in.ExprOpt
	isOpaque            bool
}

// pureFunctionMemberOrLitD: ti is Scala's `info` parameter, which shadows the desugarer's own info.
func (d *desugarer) pureFunctionMemberOrLitD(decl functionOrClosureDecl, fsrc sourceMeta, outerCtx *functionContext, ti info.TypeInfo) pureFunctionInfo {
    if d.scopedAttribution!=nil{return d.sourcePureFunctionMemberOrLitD(decl,fsrc,outerCtx,ti)}
	spec := decl.GetSpec()
	outs := decl.GetResult().Outs.Values()
	if !spec.IsPure {
		panic("requirement failed")
	}

	argsWithSubs, args := d.inParametersD(decl.GetArgs(), ti)

	captured, capturedWithSubs := d.capturedVarsD(decl, ti)

	returnsWithSubs, returns := d.outParametersD(outs, ti)

	// create context for body translation
	ctx := outerCtx.copyWith(dummyReturn(fsrc))

	// extent context
	d.addInParameters(ctx, decl.GetArgs(), argsWithSubs, ti)

	for i, v := range captured {
		d.addCapturedVar(ctx, v, capturedWithSubs[i].par, ti)
	}

	d.addOutParameters(ctx, outs, returnsWithSubs, ti)

	// translate pre- and postconditions and termination measures
	pres := d.specificationsD(ctx, ti, spec.Pres())
	posts := d.specificationsD(ctx, ti, spec.Posts())
	terminationMeasure := d.terminationMeasuresD(ctx, ti, spec.TerminationMeasures.Values())

	isOpaque := spec.IsOpaque

	capturedWithAliases := d.capturedAliasesD(captured, capturedWithSubs, outerCtx, ti)

	bodyOpt := d.pureBodyD(ctx, ti, functionOrClosureBody(decl), returns)
	annotations := d.desugarBackendAnnotations(spec.BackendAnnotations.Values())

	return pureFunctionInfo{
		args:                args,
		captured:            capturedWithAliases,
		results:             returns,
		pres:                pres,
		posts:               posts,
		terminationMeasures: terminationMeasure,
		backendAnnotations:  annotations,
		body:                bodyOpt,
		isOpaque:            isOpaque,
	}
}

func (d *desugarer) methodD(decl *ast.PMethodDecl) in.MethodMember {
	if decl.Spec.IsPure {
		return d.pureMethodD(decl)
	}

	name := d.methodProxyD(decl, d.info)
	fsrc := d.meta(decl, d.info)

    var sourceReceiver *sourceInParamPair
    var recv *in.ParameterIn
    var recvSub *in.LocalVar
    if d.scopedAttribution!=nil{
        sourceReceiver=d.sourceReceiverD(decl.Receiver,d.info)
        recv,recvSub=sourceReceiver.par,sourceReceiver.nativeSub
    }else{recv,recvSub=d.receiverD(decl.Receiver,d.info)}

    var argsWithSubs []inParamWithSub
    var args []*in.ParameterIn
    var returnsWithSubs []outParamWithSub
    var returns []*in.ParameterOut
    var sourceArgs sourceInParameterResults
    var sourceReturns sourceOutParameterResults
    var assignReturns func([]in.Expr,sourceMeta)in.Stmt
    if d.scopedAttribution!=nil{
        sourceArgs=d.sourceInParametersD(decl.Args,d.info)
        argsWithSubs,args=sourceArgs.native()
        sourceReturns=d.sourceImpureOutParametersD(decl.Result.Outs,d.info)
        returnsWithSubs,returns=sourceReturns.native()
        assignReturns=d.assignReturnsFromMerged(returnsWithSubs,sourceReturns.merged.Values(),decl)
    }else{
        argsWithSubs,args=d.inParametersD(decl.Args.Values(),d.info)
        returnsWithSubs,returns=d.outParametersD(decl.Result.Outs.Values(),d.info)
        assignReturns=d.assignReturnsD(returnsWithSubs,decl)
    }

	// create context for spec translation
	specCtx := emptyFunctionContext().copyWith(assignReturns)

	// extent context
	d.addInParameters(specCtx, decl.Args.Values(), argsWithSubs, d.info)

	if r, ok := noGhost(decl.Receiver).(*ast.PNamedReceiver); ok {
		d.loweringAddSubst(specCtx, r.Id, recv, d.info)
	}

	d.addOutParameters(specCtx, decl.Result.Outs.Values(), returnsWithSubs, d.info)

	// translate pre- and postconditions and termination measures
    var pres,posts []in.Assertion
    var sourcePres,sourcePosts in.SourceDesugarResultVector[in.Assertion]
    if d.scopedAttribution!=nil{
        sourcePres=d.sourceSpecificationsD(specCtx,d.info,decl.Spec.SourcePresExpressions())
        sourcePosts=d.sourceSpecificationsD(specCtx,d.info,decl.Spec.SourcePostsExpressions())
        pres,posts=sourcePres.Values(),sourcePosts.Values()
    }else{
        pres=d.specificationsD(specCtx,d.info,decl.Spec.Pres())
        posts=d.specificationsD(specCtx,d.info,decl.Spec.Posts())
    }

	d.assertNoInterfaceReceiver(recv)
    var terminationMeasure []in.TerminationMeasure
    var sourceTermination in.SourceDesugarResultVector[in.TerminationMeasure]
    if d.scopedAttribution!=nil{
        sourceTermination=d.sourceTerminationMeasuresD(specCtx,d.info,decl.Spec.TerminationMeasures)
        terminationMeasure=sourceTermination.Values()
    }else{terminationMeasure=d.terminationMeasuresD(specCtx,d.info,decl.Spec.TerminationMeasures.Values())}

	// s' := s
	var inits []in.Stmt
    var sourceRecvInits,sourceArgInits,sourceAssignments in.SourceDesugarResultVector[in.Stmt]
    var resultAssignments []in.Stmt
    if d.scopedAttribution!=nil{
        sourceRecvInits=d.sourceReceiverInits(sourceReceiver)
        sourceArgInits=d.sourceArgInits(sourceArgs)
        // Only prior compatibility projection; source Vector concat at
        // actual MethodBody construction remains a separate consumer.
        inits=append(sourceRecvInits.Values(),sourceArgInits.Values()...)
        sourceAssignments=d.sourceResultAssignments(sourceReturns)
        resultAssignments=sourceAssignments.Values()
    }else{
        if recvSub!=nil{inits=append(inits,d.singleAss(in.NewAssigneeVar(recvSub),recv,recv.GetInfo()))}
        inits=append(inits,d.inParameterInits(argsWithSubs)...)
        resultAssignments=d.resultAssignmentsD(returnsWithSubs)
    }

	// create context for body translation
	ctx := emptyFunctionContext().copyWith(assignReturns)

	// extent context
	if r, ok := decl.Receiver.(*ast.PNamedReceiver); ok && recvSub != nil {
		d.loweringAddSubst(ctx, r.Id, recvSub, d.info)
	}

	d.addInParameterAliases(ctx, decl.Args.Values(), argsWithSubs, d.info)

	d.addOutParameterAliases(ctx, decl.Result.Outs.Values(), returnsWithSubs, d.info)

	var bodyOpt *in.MethodBody
    var sourceBody ast.SourceAstOption[*in.MethodBody]
	if body:=decl.Body;body.IsDefined() {
        if d.scopedAttribution!=nil{
            bodyOpt=d.scopedSourceImpureMethodBody(ctx,body.Get().Second(),
                func()sourceBodyVector[in.BlockDeclaration]{return sourceBodyReceiverAlias(sourceReceiver)},
                func()sourceBodyVector[in.BlockDeclaration]{return sourceBodyAliasFlatten(sourceArgs.unzipped.aliases)},
                sourceReturns.unzipped.aliases,sourceRecvInits,sourceArgInits,sourceAssignments,fsrc)
        }else{
		var vars []*in.LocalVar
		if recvSub != nil {
			vars = append(vars, recvSub)
		}
		for _, a := range argsWithSubs {
			if a.sub != nil {
				vars = append(vars, a.sub)
			}
		}
		for _, r := range returnsWithSubs {
			if r.sub != nil {
				vars = append(vars, r.sub)
			}
		}
		bodyOpt = d.methodBodyD(ctx, body.Get().Second(), vars, inits, resultAssignments, fsrc)
        }
        if d.scopedAttribution!=nil{sourceBody=ast.NewSourceAstSome(bodyOpt)}
	}else if d.scopedAttribution!=nil{sourceBody=ast.NewSourceAstNone[*in.MethodBody]()}

    var annotations []*util.BackendAnnotation
    var sourceAnnotations in.SourceDesugarResultVector[*util.BackendAnnotation]
    if d.scopedAttribution!=nil{
        sourceAnnotations=d.sourceBackendAnnotations(decl.Spec.BackendAnnotations)
        annotations=sourceAnnotations.Values()
    }else{annotations=d.desugarBackendAnnotations(decl.Spec.BackendAnnotations.Values())}

    if d.scopedAttribution!=nil{
        fields:=in.SourceImpureMemberFields{Args:sourceArgs.unzipped.parameters,Results:sourceReturns.unzipped.parameters,Pres:sourcePres,Posts:sourcePosts,Termination:sourceTermination,Annotations:sourceAnnotations,Body:sourceBody}
        return in.NewSourceImpureMethod(recv,name,fields,fsrc)
    }
	return in.NewMethod(recv, name, args, returns, pres, posts, terminationMeasure, annotations, bodyOpt, fsrc)
}

// assertNoInterfaceReceiver is `assert(interfaceType(recv.typ).isEmpty)`.
// The desugaring of termination measures assumes that this method never has an interface receiver.
// This should never occur, given that interface method signatures are desugared in method `registerInterface`.
func (d *desugarer) assertNoInterfaceReceiver(recv *in.ParameterIn) {
	if _, isItf := d.interfaceType(recv.GetTyp()); isItf {
		panic("assertion failed")
	}
}

func (d *desugarer) pureMethodD(decl *ast.PMethodDecl) *in.PureMethod {
    if d.scopedAttribution!=nil{return d.sourcePureMethodD(decl)}
	if !decl.Spec.IsPure {
		panic("requirement failed")
	}

	name := d.methodProxyD(decl, d.info)
	fsrc := d.meta(decl, d.info)

	recv, _ := d.receiverD(decl.Receiver, d.info)

	argsWithSubs, args := d.inParametersD(decl.Args.Values(), d.info)

	returnsWithSubs, returns := d.outParametersD(decl.Result.Outs.Values(), d.info)

	// create context for body translation
	ctx := emptyFunctionContext().copyWith(dummyReturn(fsrc)) // dummy assign

	// extent context
	d.addInParameters(ctx, decl.Args.Values(), argsWithSubs, d.info)

	if r, ok := noGhost(decl.Receiver).(*ast.PNamedReceiver); ok {
		d.loweringAddSubst(ctx, r.Id, recv, d.info)
	}

	d.addOutParameters(ctx, decl.Result.Outs.Values(), returnsWithSubs, d.info)

	// translate pre- and postconditions
	pres := d.specificationsD(ctx, d.info, decl.Spec.Pres())
	posts := d.specificationsD(ctx, d.info, decl.Spec.Posts())
	d.assertNoInterfaceReceiver(recv)
	terminationMeasure := d.terminationMeasuresD(ctx, d.info, decl.Spec.TerminationMeasures.Values())

	isOpaque := decl.Spec.IsOpaque

	bodyOpt := d.pureBodyD(ctx, d.info, decl.Body, returns)
	annotations := d.desugarBackendAnnotations(decl.Spec.BackendAnnotations.Values())
	return in.NewPureMethod(recv, name, args, returns, pres, posts, terminationMeasure, annotations, bodyOpt, isOpaque, fsrc)
}

func (d *desugarer) fpredicateD(decl *ast.PFPredicateDecl) *in.FPredicate {
	name := d.fpredicateProxyD(decl, d.info)
	fsrc := d.meta(decl, d.info)

    if d.scopedAttribution!=nil{
        args:=d.sourceInParametersD(decl.Args,d.info).unzipped.parameters
        ctx:=emptyFunctionContext().copyWith(dummyReturn(fsrc))
        body:=d.sourcePredicateBodyD(ctx,d.info,decl.Body)
        return in.NewSourceFPredicate(name,in.SourcePredicateMemberFields{Args:args,Body:body},fsrc)
    }

	_, args := d.inParametersD(decl.Args.Values(), d.info)

	// create context for body translation
	ctx := emptyFunctionContext().copyWith(dummyReturn(fsrc)) // dummy assign

	bodyOpt := d.optSpecificationD(ctx, d.info, decl.Body)

	return in.NewFPredicate(name, args, bodyOpt, fsrc)
}

func (d *desugarer) mpredicateD(decl *ast.PMPredicateDecl) *in.MPredicate {
	name := d.mpredicateProxyD(decl, d.info)
	fsrc := d.meta(decl, d.info)

    if d.scopedAttribution!=nil{
        recv:=d.sourceReceiverD(decl.Receiver,d.info).par
        args:=d.sourceInParametersD(decl.Args,d.info).unzipped.parameters
        ctx:=emptyFunctionContext().copyWith(dummyReturn(fsrc))
        body:=d.sourcePredicateBodyD(ctx,d.info,decl.Body)
        return in.NewSourceMPredicate(recv,name,in.SourcePredicateMemberFields{Args:args,Body:body},fsrc)
    }

	recv, _ := d.receiverD(decl.Receiver, d.info)

	_, args := d.inParametersD(decl.Args.Values(), d.info)

	// create context for body translation
	ctx := emptyFunctionContext().copyWith(dummyReturn(fsrc)) // dummy assign

	bodyOpt := d.optSpecificationD(ctx, d.info, decl.Body)

	return in.NewMPredicate(recv, name, args, bodyOpt, fsrc)
}

// ---- Statements (Desugar.scala:1028-2140) ----

// statementEffects accumulates the statements and declarations of a Scala Writer
// for-comprehension. The Scala Writer is strict: every generator is evaluated in textual
// order and flatMap concatenates `stmts` and `decls` left to right. Running a comprehension
// top to bottom against one accumulator has the same evaluation order and the same result.
type statementEffects struct {
	stmts []in.Stmt
	decls []in.BlockDeclaration
}

// bindW mirrors the generator `x <- m`.
func bindW[R any](fx *statementEffects, m w[R]) R {
	stmts, decls, res := m.Run()
	fx.stmts = append(fx.stmts, stmts...)
	fx.decls = append(fx.decls, decls...)
	return res
}

// preludeW mirrors the generator `(xPre, x) <- prelude(m)`.
func preludeW[R any](fx *statementEffects, m w[R]) ([]in.Stmt, R) {
	p := bindW(fx, util.Prelude(m))
	return p.Statements, p.Result
}

// yieldW mirrors `yield res`.
func yieldW[R any](fx *statementEffects, res R) w[R] { return write[R](fx.stmts, fx.decls, res) }

// write mirrors the generator `_ <- write(xs: _*)`.
func (fx *statementEffects) write(xs ...in.Stmt) { fx.stmts = append(fx.stmts, xs...) }

// declare mirrors the generator `_ <- declare(xs: _*)`.
func (fx *statementEffects) declare(xs ...in.BlockDeclaration) { fx.decls = append(fx.decls, xs...) }

// stmtViolation mirrors `violation(msg): Nothing` in expression position.
func stmtViolation[T any](msg string) T {
	util.Violation(msg)
	panic("unreachable")
}

// localVarDeclarations widens Vector[in.LocalVar] to Vector[in.BlockDeclaration].
func localVarDeclarations(vs []*in.LocalVar) []in.BlockDeclaration {
	out := make([]in.BlockDeclaration, 0, len(vs))
	for _, v := range vs {
		out = append(out, v)
	}
	return out
}

// widenStatementOption is the covariant Scala Option[S] -> Option[PStatement]
// projection at maybeStmtD calls (Desugar.scala 1028, 1633, 1638, 1651,
// 1666, 1817, 1906). It retains the actual source Option cell; neither
// this view nor the lowering operation constructs another Some/None.
func widenStatementOption[S ast.PStatement](o ast.SourceAstOption[S]) ast.SourceAstOption[ast.PStatement] {
	return ast.WidenSourceStatementOption(o)
}

// defaultIntLit mirrors `in.IntLit(v)(src)`, whose kind and base default to UnboundedInteger and Decimal.
func defaultIntLit(v int64, src sourceMeta) *in.IntLit {
	return in.NewIntLit(big.NewInt(v), util.UnboundedInteger, util.Decimal, src)
}

// defaultIntT mirrors `in.IntT(addressability)`, whose kind defaults to UnboundedInteger.
func defaultIntT(addressability theory.Addressability) *in.IntT {
	return in.NewIntT(addressability, util.UnboundedInteger)
}

// emptySeqn mirrors `in.Seqn(Vector.empty)(src)`.
func emptySeqn(src sourceMeta) *in.Seqn { return in.NewSeqn([]in.Stmt{}, src) }

func isPWildcard(id ast.PIdnNode) bool {
	_, ok := id.(*ast.PWildcard)
	return ok
}

func (d *desugarer) maybeStmtD(ctx *functionContext, stmt ast.SourceAstOption[ast.PStatement], src sourceMeta) w[in.Stmt] {
	if stmt.IsDefined() {
		return d.stmtD(ctx, d.info, stmt.Get())
	}
	return unit[in.Stmt](emptySeqn(src))
}

func (d *desugarer) blockD(ctx *functionContext, ti info.TypeInfo, block *ast.PBlock) in.Stmt {
    if d.scopedAttribution!=nil{return d.scopedSourceBlockD(ctx,ti,block)}
	var stmts []w[in.Stmt]
	for _, s := range block.NonEmptyStmts().Values() {
		stmts = append(stmts, d.writer.Seqn(d.stmtD(ctx, ti, s)))
	}
	dStatements := sequence(stmts)
	return d.writer.BlockV(dStatements, d.meta(block, ti))
}

func (d *desugarer) stmtD(ctx *functionContext, ti info.TypeInfo, stmt ast.PStatement) w[in.Stmt] {
    result:=d.unwrappedStmtD(ctx,ti,stmt)
    if d.scopedAttribution!=nil{return d.scopedSourceSeqn(result)}
	return d.writer.Seqn(result)
}

// leftOfAssignmentD desugars the left side of an assignment, short variable declaration, and
// normal variable declaration. If the left side is an identifier definition, a variable
// declaration and initialization is written, as well. src is the info of the enclosing statement.
func (d *desugarer) leftOfAssignmentD(ctx *functionContext, idn ast.PIdnNode, ti info.TypeInfo, t in.Type, src sourceMeta) w[in.Assignee] {
	isDef := false
	switch x := idn.(type) {
	case *ast.PIdnDef:
		isDef = true
	case *ast.PIdnUnk:
		isDef = d.loweringIsDef(ti, x)
	}

	if isPWildcard(idn) {
		return mapW(
			d.freshDeclaredExclusiveVar(t.WithAddressability(theory.Exclusive), idn, ti, src),
			func(v *in.LocalVar) in.Assignee { return in.NewAssigneeVar(v) },
		)
	}

	x := d.assignableVarOrViolation(ctx, ti, idn)
	if isDef {
		v := x.(*in.LocalVar)
		fx := &statementEffects{}
		fx.declare(v)
		fx.write(in.NewInitialization(v, src))
		return yieldW[in.Assignee](fx, in.AssigneeOf(v))
	}
	return unit[in.Assignee](in.AssigneeOf(x))
}

func (d *desugarer) leftOfAssignmentNoInit(ctx *functionContext, idn ast.PIdnNode, ti info.TypeInfo, t in.Type) *in.LocalVar {
	if isPWildcard(idn) {
		return in.NewLocalVar(d.nm.fresh(idn, ti), t, d.meta(idn, ti))
	}
	return d.assignableVarOrViolation(ctx, ti, idn).(*in.LocalVar)
}

// assignableVarOrViolation is the match on assignableVarD shared by leftOfAssignmentD and leftOfAssignmentNoInit.
func (d *desugarer) assignableVarOrViolation(ctx *functionContext, ti info.TypeInfo, idn ast.PIdnNode) in.AssignableVar {
	v, deref := d.assignableVarD(ctx, ti, idn)
	if deref != nil {
		return stmtViolation[in.AssignableVar](fmt.Sprintf("Expected an assignable variable, but got %s instead", showInternalNode(deref)))
	}
	return v
}

// showInternalNode mirrors in.Node.toString = formatted = pretty().
// violationf is the LogicException that Violation.violation(msg) throws. `panic(violationf(...))` ends a
// branch like Scala's Nothing-typed call, which util.Violation cannot express in Go. Patterns and some
// symbols have no Go counterpart of the case-class toString; their messages name the Go type (%T).
func violationf(format string, args ...any) *util.LogicException {
	return util.NewLogicException("Logic error: " + fmt.Sprintf(format, args...))
}

// typeVectorString is the toString of a Vector of types.
func typeVectorString[T any](types []T) string {
	parts := make([]string, len(types))
	for i, t := range types { parts[i] = fmt.Sprint(t) }
	return "Vector(" + strings.Join(parts, ", ") + ")"
}

func showInternalNode(n in.Node) string { return in.NewDefaultPrettyPrinter().FormatNode(n) }

// openInvsUnchangedByLoop returns a statement that snapshots the openInvariants set before a
// loop and a loop invariant stating that the set still has its snapshotted value. The
// invariant prevents loops whose body opens critical regions from havocking the value of
// openInvariants, which would prevent opening invariants in later iterations or after the
// loop. It does not impose any restrictions on the user, given that the syntax of critical
// regions guarantees that no invariant may be open for longer than one loop iteration.
//
// The openInvariants set is only assigned by the encoding of critical regions. Thus, for
// loops whose body does not contain a critical region (the common case), the set is not
// modified by the loop and its value is trivially preserved, so no snapshot and no loop
// invariant are generated (n is the loop node, whose subtree includes the loop's body).
func (d *desugarer) openInvsUnchangedByLoop(n ast.PNode, ti info.TypeInfo, src sourceMeta) w[openInvsSnapshot] {
	if !d.containsCriticalRegion(n) {
		return unit(openInvsSnapshot{init: emptySeqn(src)})
	}
	fx := &statementEffects{}
	oldOpenInvs := bindW(fx, d.freshDeclaredExclusiveVar(
		in.NewSetT(in.NewPredT([]in.Type{}, theory.Exclusive), theory.Exclusive), n, ti, src,
	))
	init := in.NewSingleAss(in.NewAssigneeVar(oldOpenInvs), d.openInvsVar(), src)
	unchanged := in.NewExprAssertion(in.NewEqCmp(oldOpenInvs, d.openInvsVar(), src), src)
	return yieldW(fx, openInvsSnapshot{init: init, unchanged: []in.Assertion{unchanged}})
}

// openInvsSnapshot is Scala's (in.Stmt, Vector[in.Assertion]).
type openInvsSnapshot struct {
	init      in.Stmt
	unchanged []in.Assertion
}

// loopTerminationMeasureD mirrors `option(spec.terminationMeasure map terminationMeasureD(ctx, info, false))`.
func (d *desugarer) loopTerminationMeasureD(ctx *functionContext, ti info.TypeInfo, spec *ast.PLoopSpec) w[in.TerminationMeasureOpt] {
	if !spec.TerminationMeasure.IsDefined() {
		return unit(in.TerminationMeasureOpt{})
	}
	return mapW(
		d.terminationMeasureD(ctx, ti, false, spec.TerminationMeasure.Get()),
		func(m in.TerminationMeasure) in.TerminationMeasureOpt {
			return in.TerminationMeasureOpt{Value: m, Defined: true}
		},
	)
}

// loopInvariantsD mirrors `sequence(spec.invariants map assertionD(ctx, info))`.
func (d *desugarer) loopInvariantsD(ctx *functionContext, ti info.TypeInfo, spec *ast.PLoopSpec) w[[]in.Assertion] {
	var ws []w[in.Assertion]
	for _, inv := range spec.Invariants.Values() {
		ws = append(ws, d.assertionD(ctx, ti, inv))
	}
	return sequence(ws)
}

// assertLoopInvariants mirrors the `assert <invariant ...>` statements emitted when the range expression is empty:
// `(spec.invariants zip dInv).map(x => in.Assert(x._2)(meta(x._1, info).createAnnotatedInfo(LoopInvariantNotEstablishedAnnotation)))`.
func (d *desugarer) assertLoopInvariants(ti info.TypeInfo, spec *ast.PLoopSpec, dInv []in.Assertion) []in.Stmt {
	var out []in.Stmt
	invariants := spec.Invariants.Values()
	for i := 0; i < len(invariants) && i < len(dInv); i++ {
		out = append(out, in.NewAssert(dInv[i],
			d.meta(invariants[i], ti).CreateAnnotatedInfo(reporting.LoopInvariantNotEstablishedAnnotation{})))
	}
	return out
}

// loopLabels holds the break and continue labels of a loop.
type loopLabels struct {
	continueProxy *in.LabelProxy
	continueLabel *in.Label
	breakProxy    *in.LabelProxy
	breakLabel    *in.Label
}

// loopLabelsD computes the labels only; the caller declares breakProxy where the source does.
func (d *desugarer) loopLabelsD(n ast.PGeneralForStmt, ti info.TypeInfo, src sourceMeta) loopLabels {
	continueLoopLabelProxy := in.NewLabelProxy(d.loweringContinueLabel(n, ti), src)
	breakLoopLabelProxy := in.NewLabelProxy(d.loweringBreakLabel(n, ti), src)
	return loopLabels{
		continueProxy: continueLoopLabelProxy,
		continueLabel: in.NewLabel(continueLoopLabelProxy, src),
		breakProxy:    breakLoopLabelProxy,
		breakLabel:    in.NewLabel(breakLoopLabelProxy, src),
	}
}

// desugarArrSliceShortRange handles for loops with a range clause of the form:
//
//	<invariants>
//	// i0 here is an int variable starting from 0 and used at the
//	// encoded loop condition
//	for i, j := range x with i0 {
//	    body
//	}
//
// In the case where x is a slice or array the following code is produced. Note
// that everything is in a new block so it can shadow variables with the same
// name declared outside. This is also the go behaviour.
//
//	c := x // save the value of the slice/array since changing it doesn't change the iteration
//	length := len(x)
//
//	if (length == 0) {
//	  havoc i
//	  assume i0 == i
//	  havoc j // [v]
//	  assert <invariant...>
//	} else {
//	  var i int = 0
//	  var i0 int = 0 // since 'i' can change in the iteration we store the true index in i0
//	  var j T = c[0] // [v]
//	  invariant 0 <= i0 && i0 <= len(c)
//	  invariant i0 < len(c) ==> i0 == i && j === c[i0] // [v] just the j == c[i0] part
//	  <invariant...>
//	  for i0 < length {
//	    <body>
//	    i0 += 1
//	    if i0 < len(c) { i = i0 ; j = c[i] /* [v] */ }
//	  }
//	}
//
// In the case where the value variable 'j' is missing all the code annotated with [v]
// is omitted
func (d *desugarer) desugarArrSliceShortRange(ctx *functionContext, ti info.TypeInfo, n *ast.PShortForRange, rng *ast.PRange, shorts []ast.PUnkLikeId, spec *ast.PLoopSpec, body *ast.PBlock, src sourceMeta) w[in.Stmt] {
	fx := &statementEffects{}
	exp := bindW(fx, d.exprD(ctx, ti, rng.Exp))

	var elemType, typ in.Type
	switch t := d.underlyingType(exp.GetTyp()).(type) {
	case *in.SliceT:
		elemType, typ = t.Elems, t
	case *in.ArrayT:
		elemType, typ = t.Elems, t
	default:
		util.Violation("Expected slice or array in for-range statement")
	}

	rangeExpSrc := d.meta(rng.Exp, ti)
	iSrc := d.meta(shorts[0], ti)

	hasValue := len(shorts) > 1 && !isPWildcard(shorts[1])

	jSrc := src
	if hasValue {
		jSrc = d.meta(shorts[1], ti)
	}

	c := bindW(fx, d.freshDeclaredExclusiveVar(exp.GetTyp().WithAddressability(theory.ExclusiveVariable), n, ti, rangeExpSrc))
	length := bindW(fx, d.freshDeclaredExclusiveVar(defaultIntT(theory.ExclusiveVariable), n, ti, rangeExpSrc))

	i := d.leftOfAssignmentNoInit(ctx, shorts[0], ti, defaultIntT(theory.ExclusiveVariable))
	fx.declare(i)
	j := i
	if hasValue {
		j = d.leftOfAssignmentNoInit(ctx, shorts[1], ti, elemType)
		fx.declare(j)
	}
	i0 := d.leftOfAssignmentNoInit(ctx, rng.Enumerated, ti, defaultIntT(theory.ExclusiveVariable))
	fx.declare(i0)

	dTerPre, dTer := preludeW(fx, d.loopTerminationMeasureD(ctx, ti, spec))
	dInvPre, dInv := preludeW(fx, d.loopInvariantsD(ctx, ti, spec))
	openInvs := bindW(fx, d.openInvsUnchangedByLoop(n, ti, src))
	addedInvariantsBefore := slices.Concat(openInvs.unchanged, []in.Assertion{
		in.NewExprAssertion(in.NewAnd(
			in.NewAtMostCmp(defaultIntLit(0, src), i0, src),
			in.NewAtMostCmp(i0, in.NewLength(c, src), src), src), src),
		in.NewImplication(
			in.NewLessCmp(i0, in.NewLength(c, src), src),
			in.NewExprAssertion(in.NewEqCmp(i0, i, src), src), src),
	})
	indexValueSrc := d.meta(rng.Exp, ti).CreateAnnotatedInfo(reporting.NoPermissionToRangeExpressionAnnotation{})
	var addedInvariantsAfter []in.Assertion
	if hasValue {
		addedInvariantsAfter = []in.Assertion{
			in.NewImplication(
				in.NewLessCmp(i0, in.NewLength(c, src), src),
				in.NewExprAssertion(in.NewGhostEqCmp(j, in.NewIndexedExp(c, i0, typ, indexValueSrc), indexValueSrc), indexValueSrc), indexValueSrc),
		}
	}

	dBody := d.blockD(ctx, ti, body)

	// handle break and continue labels
	labels := d.loopLabelsD(n, ti, src)
	fx.declare(labels.breakProxy)

	emptyBranch := slices.Concat(
		[]in.Stmt{
			// assume i == i0
			in.NewAssume(in.NewExprAssertion(in.NewEqCmp(i, i0, src), src), src),
		},
		// assert <invariant ...>
		d.assertLoopInvariants(ti, spec, dInv),
	)

	initIteration := []in.Stmt{
		// i = 0
		in.NewInitialization(i, src),
		d.singleAss(in.NewAssigneeVar(i), defaultIntLit(0, src), iSrc),
		// i0 = 0
		in.NewInitialization(i0, src),
		d.singleAss(in.NewAssigneeVar(i0), defaultIntLit(0, src), src),
	}
	// j = c[0]
	if hasValue {
		initIteration = append(initIteration,
			in.NewInitialization(j, src),
			d.singleAss(in.NewAssigneeVar(j), in.NewIndexedExp(c, defaultIntLit(0, src), typ, src), jSrc))
	}

	advance := []in.Stmt{d.singleAss(in.NewAssigneeVar(i), i0, src)}
	if hasValue {
		advance = append(advance, d.singleAss(in.NewAssigneeVar(j), in.NewIndexedExp(c, i, typ, src), src))
	}

	loop := in.NewWhile(
		in.NewLessCmp(i0, length, src),
		slices.Concat(addedInvariantsBefore, dInv, addedInvariantsAfter),
		dTer,
		in.NewBlock([]in.BlockDeclaration{labels.continueProxy},
			slices.Concat(
				[]in.Stmt{
					dBody,
					labels.continueLabel,
					// i0 += 1
					d.singleAss(in.NewAssigneeVar(i0), in.NewAdd(i0, defaultIntLit(1, src), src), src),
					// if i0 < len(c) { i = i0; j = c[i] }
					in.NewIf(
						in.NewLessCmp(i0, length, src),
						in.NewSeqn(advance, src),
						emptySeqn(src), src),
				},
				dInvPre,
				dTerPre,
			), src), src)

	enc := in.NewSeqn([]in.Stmt{
		// c := x
		d.singleAss(in.NewAssigneeVar(c), exp, rangeExpSrc),
		// length := len(c) to save for later since it can change
		d.singleAss(in.NewAssigneeVar(length), in.NewLength(c, src), src),
		openInvs.init,
		in.NewIf(
			in.NewEqCmp(length, defaultIntLit(0, src), src),
			in.NewSeqn(emptyBranch, src),
			in.NewSeqn(slices.Concat(initIteration, dInvPre, dTerPre, []in.Stmt{loop, labels.breakLabel}), src),
			src),
	}, src)

	return unit(d.writer.Block(yieldW[in.Stmt](fx, enc)))
}

// desugarArrSliceAssRange handles for loops with a range clause of the form:
//
//	<invariants>
//	for i, j = range x with i0 {
//	    body
//	}
//
// In the case where x is a slice or array the following code is produced. Note
// that everything is in a new block so it can shadow variables with the same
// name declared outside. This is also the go behaviour.
//
//	c := x // save the value of the slice/array since changing it doesn't change the iteration
//	length := len(c)
//
//	if (length == 0) {
//	  havoc i
//	  assume i0 == i
//	  havoc j // [v]
//	  assert <invariant...>
//	} else {
//	  var i int = 0
//	  var i0 int = 0 // since 'i' can change in the iteration we store the true index in i0
//	  var j T = c[0] // [v]
//	  invariant 0 <= i0 && i0 <= len(c)
//	  invariant i0 < len(c) ==> i0 == i && j === c[i0] // [v] just the j == c[i0] part
//	  <invariant...>
//	  for i0 < length {
//	    <body>
//	    i0 += 1
//	    if i0 < len(c) { i = i0 ; j = c[i] /* [v] */ }
//	  }
//	}
//
// In the case where the value variable 'j' is missing all the code annotated with [v]
// is omitted
func (d *desugarer) desugarArrSliceAssRange(ctx *functionContext, ti info.TypeInfo, n *ast.PAssForRange, rng *ast.PRange, ass []ast.PAssignee, spec *ast.PLoopSpec, body *ast.PBlock, src sourceMeta) w[in.Stmt] {
	fx := &statementEffects{}
	exp := bindW(fx, d.exprD(ctx, ti, rng.Exp))

	typ := d.underlyingType(exp.GetTyp())
	switch typ.(type) {
	case *in.SliceT, *in.ArrayT:
	default:
		util.Violation("Expected slice or array in for-range statement")
	}

	rangeExpSrc := d.meta(rng.Exp, ti)

	hasValue := len(ass) > 1 && !isPBlankIdentifier(ass[1])

	c := bindW(fx, d.freshDeclaredExclusiveVar(exp.GetTyp().WithAddressability(theory.ExclusiveVariable), n, ti, rangeExpSrc))
	length := bindW(fx, d.freshDeclaredExclusiveVar(defaultIntT(theory.ExclusiveVariable), n, ti, rangeExpSrc))

	i := bindW(fx, d.assigneeD(ctx, ass[0]))
	var j in.Assignee = in.NewAssigneeVar(c)
	if hasValue {
		j = bindW(fx, d.assigneeD(ctx, ass[1]))
	}

	i0 := d.leftOfAssignmentNoInit(ctx, rng.Enumerated, ti, defaultIntT(theory.ExclusiveVariable))
	fx.declare(i0)

	dTerPre, dTer := preludeW(fx, d.loopTerminationMeasureD(ctx, ti, spec))
	dInvPre, dInv := preludeW(fx, d.loopInvariantsD(ctx, ti, spec))
	openInvs := bindW(fx, d.openInvsUnchangedByLoop(n, ti, src))
	addedInvariantsBefore := slices.Concat(openInvs.unchanged, []in.Assertion{
		in.NewExprAssertion(in.NewAnd(
			in.NewAtMostCmp(defaultIntLit(0, src), i0, src),
			in.NewAtMostCmp(i0, in.NewLength(c, src), src), src), src),
	})
	indexValueSrc := d.meta(rng.Exp, ti).CreateAnnotatedInfo(reporting.NoPermissionToRangeExpressionAnnotation{})
	addedInvariantsAfter := []in.Assertion{
		in.NewImplication(
			in.NewLessCmp(i0, in.NewLength(c, src), src),
			in.NewExprAssertion(in.NewEqCmp(i0, in.AssigneeOp(i), src), src), src),
	}
	if hasValue {
		addedInvariantsAfter = append(addedInvariantsAfter,
			in.NewImplication(
				in.NewLessCmp(i0, in.NewLength(c, src), src),
				in.NewExprAssertion(in.NewGhostEqCmp(in.AssigneeOp(j), in.NewIndexedExp(c, i0, typ, indexValueSrc), indexValueSrc), indexValueSrc), indexValueSrc))
	}

	dBody := d.blockD(ctx, ti, body)

	// handle break and continue labels
	labels := d.loopLabelsD(n, ti, src)
	fx.declare(labels.breakProxy)

	initIteration := []in.Stmt{
		// c := x
		d.singleAss(in.NewAssigneeVar(c), exp, rangeExpSrc),
		// i = 0
		d.singleAss(i, defaultIntLit(0, src), src),
		// i0 = 0
		d.singleAss(in.NewAssigneeVar(i0), defaultIntLit(0, src), src),
	}
	// j = c[0]
	if hasValue {
		initIteration = append(initIteration, d.singleAss(j, in.NewIndexedExp(c, defaultIntLit(0, src), typ, src), src))
	}

	advance := []in.Stmt{d.singleAss(i, i0, src)}
	if hasValue {
		advance = append(advance, d.singleAss(j, in.NewIndexedExp(c, in.AssigneeOp(i), typ, src), src))
	}

	loop := in.NewWhile(
		in.NewLessCmp(i0, length, src),
		slices.Concat(addedInvariantsBefore, dInv, addedInvariantsAfter),
		dTer,
		in.NewBlock([]in.BlockDeclaration{labels.continueProxy},
			slices.Concat(
				[]in.Stmt{
					dBody,
					labels.continueLabel,
					// i0 += 1
					d.singleAss(in.NewAssigneeVar(i0), in.NewAdd(i0, defaultIntLit(1, src), src), src),
					// if i0 < len(c) { i = i0; j = c[i] }
					in.NewIf(
						in.NewLessCmp(i0, length, src),
						in.NewSeqn(advance, src),
						emptySeqn(src), src),
				},
				dInvPre,
				dTerPre,
			), src), src)

	enc := in.NewSeqn([]in.Stmt{
		// c := x
		d.singleAss(in.NewAssigneeVar(c), exp, rangeExpSrc),
		// length := len(c) to save for later since it can change
		d.singleAss(in.NewAssigneeVar(length), in.NewLength(c, src), src),
		openInvs.init,
		in.NewIf(
			in.NewEqCmp(length, defaultIntLit(0, src), src),
			// assert <invariant ...>
			in.NewSeqn(d.assertLoopInvariants(ti, spec, dInv), src),
			in.NewSeqn(slices.Concat(initIteration, dInvPre, dTerPre, []in.Stmt{loop, labels.breakLabel}), src),
			src),
	}, src)

	return unit(d.writer.Block(yieldW[in.Stmt](fx, enc)))
}

func isPBlankIdentifier(e ast.PNode) bool {
	_, ok := e.(*ast.PBlankIdentifier)
	return ok
}

// desugarMapShortRange handles for loops with a range clause of a map expression of the form:
//
//	<invariants>
//	// visited here is a set containing the already visited keys in the map
//	for k, v := range x with visited {
//	    body
//	}
//
// The following code is produced. Note
// that everything is in a new block so it can shadow variables with the same
// name declared outside. This is also the go behaviour.
//
//	c := x
//
//	if (|c| == 0) {
//	    var k : T1
//	    var v : T2 // [v]
//	    var visited : Set[T1]
//	    assert <invariant...>
//	}
//	else {
//	    var k : T1
//	    var v : T2 // [v]
//	    inhale k in domain(c)
//	    v := c[k] // [v]
//	    var visited : Set[T1] := Set()
//	    assert 0 / 1 < per // check if permission provided by user is valid
//	    while (|visited| < |domain(c)|)
//	    invariant |visited| < |domain(c)| ==> k in domain(x) && v == c[k] // [v]
//	    invariant |visited| <= |domain(c)|
//	    invariant visited subset domain(c)
//	    <invariant...>
//	    {
//	        var key : T1
//	        inhale key in domain(c) && !(key in visited)
//	        k := key
//	        v := x[k] // [v]
//	        exhale acc(x, 1/100000)
//	        <body>
//	        inhale acc(x, 1/100000)
//	        visited := visited union Set(k)
//
// In the case where the value variable 'v' is missing all the code annotated with [v]
// is omitted
func (d *desugarer) desugarMapShortRange(ctx *functionContext, ti info.TypeInfo, n *ast.PShortForRange, rng *ast.PRange, shorts []ast.PUnkLikeId, spec *ast.PLoopSpec, body *ast.PBlock, src sourceMeta) w[in.Stmt] {
	fx := &statementEffects{}
	exp := bindW(fx, d.exprD(ctx, ti, rng.Exp))

	c := bindW(fx, d.freshDeclaredExclusiveVar(exp.GetTyp().WithAddressability(theory.ExclusiveVariable), n, ti, src))

	mapT, ok := d.underlyingType(exp.GetTyp()).(*in.MapT)
	if !ok {
		util.Violation("unexpected type of range expression")
	}
	keyType := mapT.Keys.WithAddressability(theory.ExclusiveVariable)
	valType := mapT.Values.WithAddressability(theory.ExclusiveVariable)

	domain := in.NewMapKeys(c, d.underlyingType(exp.GetTyp()), src)

	visitedT := in.NewSetT(keyType, theory.ExclusiveVariable)
	visited := bindW(fx, d.leftOfAssignmentD(ctx, rng.Enumerated, ti, visitedT, src))

	perm := bindW(fx, d.freshDeclaredExclusiveVar(in.NewPermissionT(theory.ExclusiveVariable), n, ti, src))

	access := d.mapRangeAccessD(ti, rng, c, perm, src)

	hasValue := len(shorts) > 1 && !isPWildcard(shorts[1])

	dTerPre, dTer := preludeW(fx, d.loopTerminationMeasureD(ctx, ti, spec))
	dInvPre, dInv := preludeW(fx, d.loopInvariantsD(ctx, ti, spec))
	openInvs := bindW(fx, d.openInvsUnchangedByLoop(n, ti, src))
	// `range.enumerated != PWildcard()` compares case classes without fields, i.e. it is a class test
	hasVisited := !isPWildcard(rng.Enumerated)
	addedInvariants := openInvs.unchanged
	if hasVisited { // emit invariants about visited set only if we actually use a with clause and specify an identifier for it
		addedInvariants = slices.Concat(addedInvariants, visitedInvariants(visited, c, domain, src))
	}

	dBody := d.blockD(ctx, ti, body)

	// handle break and continue labels
	labels := d.loopLabelsD(n, ti, src)
	fx.declare(labels.breakProxy)

	visitedEqDomain := visitedEqDomainAssert(visited, domain, keyType, visitedT, src)

	k := d.leftOfAssignmentNoInit(ctx, shorts[0], ti, keyType)
	v := k
	if hasValue {
		v = d.leftOfAssignmentNoInit(ctx, shorts[1], ti, valType)
	}

	updateKeyValStmts := []in.Stmt{
		in.NewInhale(in.NewExprAssertion(in.NewAnd(
			in.NewContains(k, domain, src),
			in.NewNegation(in.NewContains(k, in.AssigneeOp(visited), src), src), src), src), src),
	}
	if hasValue {
		updateKeyValStmts = append(updateKeyValStmts,
			in.NewInitialization(v, src),
			d.singleAss(in.NewAssigneeVar(v), in.NewIndexedExp(c, k, d.underlyingType(exp.GetTyp()), src), src))
	}
	updateKeyVal := in.NewSeqn(updateKeyValStmts, src)

	updateVisited := d.singleAss(visited, in.NewUnion(in.AssigneeOp(visited), in.NewSetLit(keyType, []in.Expr{k}, src), visitedT, src), src)

	loopDecls := []in.BlockDeclaration{labels.continueProxy, k}
	if hasValue {
		loopDecls = append(loopDecls, v)
	}

	loop := in.NewWhile(
		in.NewLessCmp(in.NewLength(in.AssigneeOp(visited), src), in.NewLength(c, src), src),
		slices.Concat(dInv, addedInvariants), dTer, in.NewBlock(loopDecls,
			slices.Concat(
				[]in.Stmt{access.exhalePerm, updateKeyVal, dBody, labels.continueLabel, access.inhalePerm, updateVisited},
				dInvPre, dTerPre,
			), src), src)

	iteration := slices.Concat(dInvPre, dTerPre, []in.Stmt{access.initPerm, loop})
	if hasVisited { // emit assertions about visited set only if we actually use a with clause and specify an identifier for it
		iteration = append(iteration, visitedEqDomain)
	}
	iteration = append(iteration, labels.breakLabel)

	enc := in.NewSeqn([]in.Stmt{
		d.singleAss(in.NewAssigneeVar(c), exp, src),
		openInvs.init,
		in.NewIf(
			in.NewEqCmp(in.NewLength(c, src), defaultIntLit(0, src), src),
			// assert <invariant ...>
			in.NewSeqn(d.assertLoopInvariants(ti, spec, dInv), src),
			in.NewSeqn(iteration, src),
			src),
	}, src)

	return unit(d.writer.Block(yieldW[in.Stmt](fx, enc)))
}

func (d *desugarer) desugarMapAssRange(ctx *functionContext, ti info.TypeInfo, n *ast.PAssForRange, rng *ast.PRange, ass []ast.PAssignee, spec *ast.PLoopSpec, body *ast.PBlock, src sourceMeta) w[in.Stmt] {
	fx := &statementEffects{}
	exp := bindW(fx, d.exprD(ctx, ti, rng.Exp))

	mapT, ok := d.underlyingType(exp.GetTyp()).(*in.MapT)
	if !ok {
		util.Violation("unexpected type of range expression")
	}
	keyType := mapT.Keys.WithAddressability(theory.ExclusiveVariable)

	c := bindW(fx, d.freshDeclaredExclusiveVar(exp.GetTyp().WithAddressability(theory.ExclusiveVariable), n, ti, src))

	domain := in.NewMapKeys(c, d.underlyingType(exp.GetTyp()), src)

	visitedT := in.NewSetT(keyType, theory.ExclusiveVariable)
	visited := bindW(fx, d.leftOfAssignmentD(ctx, rng.Enumerated, ti, visitedT, src))

	perm := bindW(fx, d.freshDeclaredExclusiveVar(in.NewPermissionT(theory.ExclusiveVariable), n, ti, src))

	access := d.mapRangeAccessD(ti, rng, c, perm, src)

	hasValue := len(ass) > 1 && !isPBlankIdentifier(ass[1])

	dTerPre, dTer := preludeW(fx, d.loopTerminationMeasureD(ctx, ti, spec))
	dInvPre, dInv := preludeW(fx, d.loopInvariantsD(ctx, ti, spec))
	openInvs := bindW(fx, d.openInvsUnchangedByLoop(n, ti, src))
	addedInvariants := slices.Concat(openInvs.unchanged, visitedInvariants(visited, c, domain, src))

	dBody := d.blockD(ctx, ti, body)

	// handle break and continue labels
	labels := d.loopLabelsD(n, ti, src)
	fx.declare(labels.breakProxy)

	visitedEqDomain := visitedEqDomainAssert(visited, domain, keyType, visitedT, src)

	tempk := in.NewLocalVar(d.nm.fresh(n, ti), keyType, src)
	k := bindW(fx, d.assigneeD(ctx, ass[0]))
	var v in.Assignee = in.NewAssigneeVar(perm)
	if hasValue {
		v = bindW(fx, d.assigneeD(ctx, ass[1]))
	}

	updateKeyValStmts := []in.Stmt{
		in.NewInhale(in.NewExprAssertion(in.NewAnd(
			in.NewContains(tempk, domain, src),
			in.NewNegation(in.NewContains(tempk, in.AssigneeOp(visited), src), src), src), src), src),
		d.singleAss(k, tempk, src),
	}
	if hasValue {
		updateKeyValStmts = append(updateKeyValStmts,
			d.singleAss(v, in.NewIndexedExp(c, in.AssigneeOp(k), d.underlyingType(exp.GetTyp()), src), src))
	}
	updateKeyVal := in.NewSeqn(updateKeyValStmts, src)

	updateVisited := d.singleAss(visited, in.NewUnion(in.AssigneeOp(visited), in.NewSetLit(keyType, []in.Expr{in.AssigneeOp(k)}, src), visitedT, src), src)

	loop := in.NewWhile(
		in.NewLessCmp(in.NewLength(in.AssigneeOp(visited), src), in.NewLength(c, src), src),
		slices.Concat(dInv, addedInvariants), dTer, in.NewBlock([]in.BlockDeclaration{labels.continueProxy, tempk},
			slices.Concat(
				[]in.Stmt{access.exhalePerm, updateKeyVal, dBody, labels.continueLabel, access.inhalePerm, updateVisited},
				dInvPre, dTerPre,
			), src), src)

	enc := in.NewSeqn([]in.Stmt{
		d.singleAss(in.NewAssigneeVar(c), exp, src),
		openInvs.init,
		in.NewIf(
			in.NewEqCmp(in.NewLength(c, src), defaultIntLit(0, src), src),
			// assert <invariant ...>
			in.NewSeqn(d.assertLoopInvariants(ti, spec, dInv), src),
			in.NewSeqn(slices.Concat(dInvPre, dTerPre, []in.Stmt{access.initPerm, loop, visitedEqDomain, labels.breakLabel}), src),
			src),
	}, src)

	return unit(d.writer.Block(yieldW[in.Stmt](fx, enc)))
}

// mapRangeAccess holds the permission statements shared by both map range encodings.
type mapRangeAccess struct {
	initPerm   in.Stmt
	exhalePerm in.Stmt
	inhalePerm in.Stmt
}

func (d *desugarer) mapRangeAccessD(ti info.TypeInfo, rng *ast.PRange, c, perm *in.LocalVar, src sourceMeta) mapRangeAccess {
	initPerm := d.singleAss(in.NewAssigneeVar(perm), in.NewPermLit(big.NewInt(1), big.NewInt(mapExhalePermDenom), src), src)

	exhSrc := d.meta(rng.Exp, ti).CreateAnnotatedInfo(reporting.InsufficientPermissionToRangeExpressionAnnotation{})

	return mapRangeAccess{
		initPerm: initPerm,
		// exhale acc(x, p)
		exhalePerm: in.NewExhale(in.NewAccess(in.NewAccessibleExprAccess(c), perm, exhSrc), exhSrc),
		inhalePerm: in.NewInhale(in.NewAccess(in.NewAccessibleExprAccess(c), perm, exhSrc), src),
	}
}

func visitedInvariants(visited in.Assignee, c *in.LocalVar, domain *in.MapKeys, src sourceMeta) []in.Assertion {
	return []in.Assertion{
		in.NewExprAssertion(in.NewAtMostCmp(in.NewLength(in.AssigneeOp(visited), src), in.NewLength(c, src), src), src),
		in.NewExprAssertion(in.NewSubset(in.AssigneeOp(visited), domain, src), src),
	}
}

func visitedEqDomainAssert(visited in.Assignee, domain *in.MapKeys, keyType in.Type, visitedT in.Type, src sourceMeta) *in.Assert {
	return in.NewAssert(in.NewExprAssertion(in.NewEqCmp(
		in.NewSetMinus(in.AssigneeOp(visited), domain, visitedT, src),
		in.NewSetLit(keyType, []in.Expr{}, src),
		src), src), src)
}

// unwrappedStmtD is `val result = stmt match { case NoGhost(noGhost) => noGhost match {...} }` of stmtD.
func (d *desugarer) unwrappedStmtD(ctx *functionContext, ti info.TypeInfo, stmt ast.PStatement) w[in.Stmt] {
	goS := func(s ast.PStatement) w[in.Stmt] { return d.stmtD(ctx, ti, s) }
	goE := func(e ast.PExpression) w[in.Expr] { return d.exprD(ctx, ti, e) }
	goL := func(a ast.PAssignee) w[in.Assignee] { return d.assigneeD(ctx, a) }

	var src sourceMeta = d.meta(stmt, ti)

	seqnOf := func(ss []in.Stmt) in.Stmt { return in.NewSeqn(ss, src) }

	switch s := noGhost(stmt).(type) {
	case *ast.PEmptyStmt:
        if d.scopedAttribution!=nil{
            empty:=in.NewSourceDesugarResultVectorFromMappedResult[in.Stmt](nil)
            return util.SourceUnitWriter[in.Stmt,in.BlockDeclaration,in.Stmt](ast.SourceCanonicalVector0Reference(),in.NewSourceWriterSeqn(empty,src))
        }
		return unit[in.Stmt](emptySeqn(src))

	case *ast.PSeq:
        if d.scopedAttribution!=nil{
            nonEmpty:=s.NonEmptyStmts()
            items:=make([]w[in.Stmt],nonEmpty.Len())
            for i:=range items{items[i]=goS(nonEmpty.At(i))}
            return mapW(sourceLiteralDSequence(sourceLiteralDVectorFromMap(items)),func(ss sourceLiteralDVector[in.Stmt])in.Stmt{return in.NewSourceWriterSeqn(ss.source,src)})
        }
		var ws []w[in.Stmt]
		for _, x := range s.NonEmptyStmts().Values() {
			ws = append(ws, goS(x))
		}
		return mapW(sequence(ws), seqnOf)

	case *ast.PBlock:
        body:=d.blockD(ctx,ti,s)
        if d.scopedAttribution!=nil{return util.SourceUnitWriter[in.Stmt,in.BlockDeclaration](ast.SourceCanonicalVector0Reference(),body)}
		return unit(body)

	case *ast.PLabeledStmt:
		proxy := d.labelProxy(s.Label)
		fx := &statementEffects{}
		fx.declare(proxy)
		fx.write(in.NewLabel(proxy, src))
		res := bindW(fx, goS(s.Stmt))
		return yieldW(fx, res)

	case *ast.PIfStmt:
		// foldRight: the else branch is desugared first, then the clauses from last to first
		acc := d.maybeStmtD(ctx, widenStatementOption(s.Els), src)
		for idx := s.Ifs.Len() - 1; idx >= 0; idx-- {
			clause := s.Ifs.At(idx)
			fx := &statementEffects{}
			dPre := bindW(fx, d.maybeStmtD(ctx, widenStatementOption(clause.Pre), src))
			dCond := bindW(fx, goE(clause.Condition))
			dBody := d.blockD(ctx, ti, clause.Body)
			els := bindW(fx, d.writer.Seqn(acc))
			acc = yieldW[in.Stmt](fx, in.NewSeqn([]in.Stmt{dPre, in.NewIf(dCond, dBody, els, src)}, src))
		}
		return unit(d.writer.Block(acc)) // is a block because 'pre' might define new variables

	case *ast.PForStmt:
		fx := &statementEffects{}
		openInvs := bindW(fx, d.openInvsUnchangedByLoop(s, ti, src))

		dPre := bindW(fx, d.maybeStmtD(ctx, widenStatementOption(s.Pre), src))
		dCondPre, dCond := preludeW(fx, goE(s.Cond))
		dInvPre, dInv := preludeW(fx, d.loopInvariantsD(ctx, ti, s.Spec))
		dTerPre, dTer := preludeW(fx, d.loopTerminationMeasureD(ctx, ti, s.Spec))

		labels := d.loopLabelsD(s, ti, src)
		fx.declare(labels.breakProxy)

		dBody := d.blockD(ctx, ti, s.Body)
		dPost := bindW(fx, d.maybeStmtD(ctx, widenStatementOption(s.Post), src))

		loop := in.NewWhile(dCond, slices.Concat(openInvs.unchanged, dInv), dTer,
			in.NewBlock([]in.BlockDeclaration{labels.continueProxy},
				slices.Concat([]in.Stmt{dBody, labels.continueLabel, dPost}, dCondPre, dInvPre, dTerPre), src), src)
		wh := in.NewSeqn(slices.Concat(
			[]in.Stmt{openInvs.init, dPre}, dCondPre, dInvPre, dTerPre, []in.Stmt{loop, labels.breakLabel},
		), src)
		return unit(d.writer.Block(yieldW[in.Stmt](fx, wh))) // is a block because 'pre' might define new variables

	case *ast.PExpressionStmt:
		return d.expressionStmtD(ti, stmt, s.Exp, goE(s.Exp), src)

	case *ast.PAssignment:
		switch {
		case s.Left.Len() == s.Right.Len() && s.Left.Len() == 1:
			fx := &statementEffects{}
			le := bindW(fx, goL(s.Left.At(0)))
			re := bindW(fx, goE(s.Right.At(0)))
			return yieldW[in.Stmt](fx, d.singleAss(le, re, src))
		case s.Left.Len() == s.Right.Len():
			// copy results to temporary variables and then to assigned variables
			var temps []*in.LocalVar
			for _, l := range s.Left.Values() {
				temps = append(temps, d.freshExclusiveVar(d.typeD(d.loweringExprType(ti, l), theory.ExclusiveVariable, src), stmt, ti, src))
			}
			var ws []w[in.Stmt]
			for idx, l := range temps {
				ws = append(ws, mapW(goE(s.Right.At(idx)), func(re in.Expr) in.Stmt {
					return d.singleAss(in.NewAssigneeVar(l), re, src)
				}))
			}
			for idx, l := range s.Left.Values() {
				ws = append(ws, mapW(goL(l), func(le in.Assignee) in.Stmt {
					return d.singleAss(le, temps[idx], src)
				}))
			}
			fx := &statementEffects{}
			fx.declare(localVarDeclarations(temps)...)
			res := bindW(fx, mapW(sequence(ws), seqnOf))
			return yieldW(fx, res)
		case s.Right.Len() == 1:
			var ws []w[in.Assignee]
			for _, l := range s.Left.Values() {
				ws = append(ws, goL(l))
			}
			fx := &statementEffects{}
			les := bindW(fx, sequence(ws))
			re := bindW(fx, goE(s.Right.At(0)))
			return yieldW(fx, d.multiassD(les, re, stmt, src))
		default:
			return stmtViolation[w[in.Stmt]]("invalid assignment")
		}

	case *ast.PAssignmentWithOp:
		fx := &statementEffects{}
		l := bindW(fx, goL(s.Left))
		r := bindW(fx, goE(s.Right))
		return yieldW[in.Stmt](fx, d.singleAss(l, assignmentOpD(s.Op, in.AssigneeOp(l), r, src), src))

	case *ast.PShortVarDecl:
		switch {
		case s.Left.Len() == s.Right.Len():
			var ws []w[in.Stmt]
			for idx, l := range s.Left.Values() {
				fx := &statementEffects{}
				re := bindW(fx, goE(s.Right.At(idx)))
				le := bindW(fx, d.leftOfAssignmentD(ctx, l, ti, re.GetTyp(), src))
				ws = append(ws, yieldW[in.Stmt](fx, d.singleAss(le, re, src)))
			}
			return d.writer.Seqn(mapW(sequence(ws), seqnOf))
		case s.Right.Len() == 1:
			fx := &statementEffects{}
			re := bindW(fx, goE(s.Right.At(0)))
			var ws []w[in.Assignee]
			for _, l := range s.Left.Values() {
				ws = append(ws, d.leftOfAssignmentD(ctx, l, ti, d.typeD(d.loweringIdType(ti, l), theory.ExclusiveVariable, src), src))
			}
			les := bindW(fx, sequence(ws))
			return d.writer.Seqn(yieldW(fx, d.multiassD(les, re, stmt, src)))
		default:
			return stmtViolation[w[in.Stmt]]("invalid assignment")
		}

	case *ast.PVarDecl:
		return d.varDeclStmtD(ctx, ti, stmt, s, src)

	case *ast.PReturn:
		var ws []w[in.Expr]
		for _, e := range s.Exps.Values() {
			ws = append(ws, goE(e))
		}
		return mapW(sequence(ws), func(es []in.Expr) in.Stmt { return ctx.ret(es, src) })

	case ast.PGhostStatement:
		return d.ghostStmtD(ctx, s)

	case *ast.PExprSwitchStmt:
		return d.switchStmtD(ctx, ti, stmt, s.Pre, s.Exp, s.Dflt, src, func(exprVar *in.LocalVar) w[[]switchClause] {
			var ws []w[switchClause]
			for _, c := range s.Cases.Values() {
				ws = append(ws, d.switchCaseD(c, exprVar, ctx))
			}
			return sequence(ws)
		})

	case *ast.PGoStmt:
		return d.goStmtD(ctx, ti, s.Exp, src)

	case *ast.PDeferStmt:
		return d.deferStmtD(ctx, ti, s.Exp, src)

	case *ast.PSendStmt:
		fx := &statementEffects{}
		dchannel := bindW(fx, goE(s.Channel))
		dmsg := bindW(fx, goE(s.Msg))
		sendChannelProxy := d.builtInMPredicateProxy(st.SendChannelMPredTag, dchannel.GetTyp(), []in.Type{}, src)
		sendGivenPermProxy := d.builtInMethodProxy(st.SendGivenPermMethodTag, dchannel.GetTyp(), []in.Type{}, src)
		sendGotPermProxy := d.builtInMethodProxy(st.SendGotPermMethodTag, dchannel.GetTyp(), []in.Type{}, src)
		return yieldW[in.Stmt](fx, in.NewSend(dchannel, dmsg, sendChannelProxy, sendGivenPermProxy, sendGotPermProxy, src))

	case *ast.PTypeSwitchStmt:
		return d.switchStmtD(ctx, ti, stmt, s.Pre, s.Exp, s.Dflt, src, func(exprVar *in.LocalVar) w[[]switchClause] {
			var ws []w[switchClause]
			for _, c := range s.Cases.Values() {
				ws = append(ws, d.typeSwitchCaseD(c, exprVar, s.Binder, ctx))
			}
			return sequence(ws)
		})

	case *ast.POutline:
		return d.outlineD(ctx, ti, s, src)

	case *ast.PCritical:
		exprSrcIsInv := d.meta(s.Expr, ti).CreateAnnotatedInfo(reporting.IsInvariantAnnotation{})

		fx := &statementEffects{}
		e := bindW(fx, goE(s.Expr))
		// `Invariant(e)`: constructed here (rather than in the encoding of the critical
		// statement) because the built-in `Invariant` function must be registered with
		// the desugarer.
		invIsInv := in.NewPureFunctionCall(
			d.builtInFunctionProxy(st.InvariantFunctionTag, []in.Type{e.GetTyp()}, exprSrcIsInv),
			[]in.Expr{e},
			in.NewBoolT(theory.Exclusive),
			false,
			exprSrcIsInv)
		var ws []w[in.Stmt]
		for _, x := range s.Stmts.Values() {
			ws = append(ws, goS(x))
		}
		written, declared, res := sequence(ws).Run()
		// variable declarations from the region's body are propagated to the enclosing
		// block, keeping the variables accessible after the region.
		fx.declare(declared...)
		body := in.NewSeqn(slices.Concat(written, res), src)
		return yieldW[in.Stmt](fx, in.NewCritical(e, invIsInv, d.openInvsVar(), body, src))

	case *ast.PContinue:
		return unit[in.Stmt](in.NewContinue(labelUseName(s.Label), d.loweringFetchContinueLabel(s, ti), src))

	case *ast.PBreak:
		return unit[in.Stmt](in.NewBreak(labelUseName(s.Label), d.loweringFetchBreakLabel(s, ti), src))

	case *ast.PShortForRange:
		switch t := d.underlyingSourceType(d.loweringExprType(ti, s.Range.Exp)).(type) {
		case *st.SliceT, *st.ArrayT:
			return d.desugarArrSliceShortRange(ctx, ti, s, s.Range, s.Shorts.Values(), s.Spec, s.Body, src)
		case *st.MapT:
			return d.desugarMapShortRange(ctx, ti, s, s.Range, s.Shorts.Values(), s.Spec, s.Body, src)
		default:
			return stmtViolation[w[in.Stmt]](fmt.Sprintf("Type %v not supported as a range expression", t))
		}

	case *ast.PAssForRange:
		switch t := d.underlyingSourceType(d.loweringExprType(ti, s.Range.Exp)).(type) {
		case *st.SliceT, *st.ArrayT:
			return d.desugarArrSliceAssRange(ctx, ti, s, s.Range, s.Ass.Values(), s.Spec, s.Body, src)
		case *st.MapT:
			return d.desugarMapAssRange(ctx, ti, s, s.Range, s.Ass.Values(), s.Spec, s.Body, src)
		default:
			return stmtViolation[w[in.Stmt]](fmt.Sprintf("Type %v not supported as a range expression", t))
		}

	case *ast.PClosureImplProof:
		return d.closureImplProofD(ctx, s)

	default:
		panic("scala.NotImplementedError: an implementation is missing") // case _ => ???
	}
}

// labelUseName mirrors `label.map(x => x.name)`.
func labelUseName(label ast.SourceAstOption[*ast.PLabelUse]) *string {
	if label.IsEmpty() {
		return nil
	}
	name := label.Get().Name
	return &name
}

// expressionStmtD is the PExpressionStmt case of stmtD; dExp is `goE(e)`.
func (d *desugarer) expressionStmtD(ti info.TypeInfo, stmt ast.PStatement, e ast.PExpression, dExp w[in.Expr], src sourceMeta) w[in.Stmt] {
	var justLocalVars func(e in.Expr) bool
	justLocalVars = func(e in.Expr) bool {
		switch x := e.(type) {
		case *in.LocalVar:
			return true
		case *in.Tuple:
			for _, arg := range x.Args {
				if !justLocalVars(arg) {
					return false
				}
			}
			return true
		default:
			return false
		}
	}

	stmts, decls, res := dExp.Run()
	// note that `res` might contain expressions that cause proof obligations
	// thus, we can not simply drop them and go forward just with the writer's declarations & statements
	if justLocalVars(res) {
		// this is an optimization because it does not make sense to add additional temporary local variables
		// just to assign them the local variables in `res`:
		return write[in.Stmt](stmts, decls, emptySeqn(src))
	}

	// create temporary local variables to assign them the expression in `res`
	var targetTypes []st.Type
	switch t := d.loweringExprType(ti, e).(type) {
	case *st.InternalTupleT:
		targetTypes = t.Ts()
	case *st.InternalSingleMulti:
		// when an expression that can yield a single or multiple return values depending on the context
		// is executed as a stmt, we consider only the single return value
		targetTypes = []st.Type{t.Sin()}
	default:
		targetTypes = []st.Type{t}
	}
	var targets []*in.LocalVar
	for _, typ := range targetTypes {
		targets = append(targets, d.freshExclusiveVar(d.typeD(typ, theory.ExclusiveVariable, src), stmt, ti, src))
	}

	fx := &statementEffects{}
	fx.declare(localVarDeclarations(targets)...)
	dE := bindW(fx, dExp)
	switch len(targets) {
	case 0: // NOP
	case 1:
		fx.write(d.singleAss(in.NewAssigneeVar(targets[0]), dE, src))
	default:
		var lefts []in.Assignee
		for _, target := range targets {
			lefts = append(lefts, in.NewAssigneeVar(target))
		}
		fx.write(d.multiassD(lefts, dE, stmt, src))
	}
	return yieldW[in.Stmt](fx, emptySeqn(src))
}

// assignmentOpD is the match on the operator of PAssignmentWithOp.
func assignmentOpD(op ast.PAssOp, l, r in.Expr, src sourceMeta) in.Expr {
	switch op.(type) {
	case *ast.PAddOp:
		return in.NewAdd(l, r, src)
	case *ast.PSubOp:
		return in.NewSub(l, r, src)
	case *ast.PMulOp:
		return in.NewMul(l, r, src)
	case *ast.PDivOp:
		return in.NewDiv(l, r, src)
	case *ast.PModOp:
		return in.NewMod(l, r, src)
	case *ast.PBitAndOp:
		return in.NewBitAnd(l, r, src)
	case *ast.PBitOrOp:
		return in.NewBitOr(l, r, src)
	case *ast.PBitXorOp:
		return in.NewBitXor(l, r, src)
	case *ast.PBitClearOp:
		return in.NewBitClear(l, r, src)
	case *ast.PShiftLeftOp:
		return in.NewShiftLeft(l, r, src)
	case *ast.PShiftRightOp:
		return in.NewShiftRight(l, r, src)
	}
	panic(fmt.Sprintf("scala.MatchError: %v", op))
}

// varDeclStmtD is the PVarDecl case of stmtD.
func (d *desugarer) varDeclStmtD(ctx *functionContext, ti info.TypeInfo, stmt ast.PStatement, decl *ast.PVarDecl, src sourceMeta) w[in.Stmt] {
	seqnOf := func(ss []in.Stmt) in.Stmt { return in.NewSeqn(ss, src) }
	typOpt, right, left := decl.Typ, decl.Right.Values(), decl.Left.Values()

	switch {
	case len(left) == len(right):
		var ws []w[in.Stmt]
		for idx, l := range left {
			fx := &statementEffects{}
			re := bindW(fx, d.exprD(ctx, ti, right[idx]))
			typ := re.GetTyp()
			if typOpt.IsDefined() {
				typ = d.typeD(d.loweringSymbType(ti, typOpt.Get()), theory.ExclusiveVariable, src)
			}
			le := bindW(fx, d.leftOfAssignmentD(ctx, l, ti, typ, src))
			ws = append(ws, yieldW[in.Stmt](fx, d.singleAss(le, re, src)))
		}
		return d.writer.Seqn(mapW(sequence(ws), seqnOf))

	case len(right) == 1:
		fx := &statementEffects{}
		re := bindW(fx, d.exprD(ctx, ti, right[0]))
		var ws []w[in.Assignee]
		for _, l := range left {
			ws = append(ws, d.leftOfAssignmentD(ctx, l, ti, re.GetTyp(), src))
		}
		les := bindW(fx, sequence(ws))
		return d.writer.Seqn(yieldW(fx, d.multiassD(les, re, stmt, src)))

	case len(right) == 0 && typOpt.IsDefined():
		typ := d.typeD(d.loweringSymbType(ti, typOpt.Get()), theory.ExclusiveVariable, src)
		var ws []w[in.Assignee]
		for _, l := range left {
			ws = append(ws, d.leftOfAssignmentD(ctx, l, ti, typ, src))
		}
		lelems := sequence(ws)
		var relems []in.Expr
		for _, l := range left {
			relems = append(relems, in.NewDfltVal(
				d.typeD(d.loweringSymbType(ti, typOpt.Get()), theory.DefaultValue, d.meta(l, ti)), d.meta(l, ti)))
		}
		return d.writer.Seqn(mapW(lelems, func(lelemsV []in.Assignee) in.Stmt {
			ss := make([]in.Stmt, 0, len(lelemsV))
			for idx, l := range lelemsV {
				ss = append(ss, d.singleAss(l, relems[idx], src))
			}
			return in.NewSeqn(ss, src)
		}))

	default:
		return stmtViolation[w[in.Stmt]]("invalid declaration")
	}
}

// switchClause is Scala's (in.Expr, in.Stmt) of switchCaseD and typeSwitchCaseD.
type switchClause struct {
	cond in.Expr
	body in.Stmt
}

// switchStmtD is the comprehension shared verbatim by the PExprSwitchStmt and PTypeSwitchStmt
// cases of stmtD, which differ only in how the clauses are desugared.
func (d *desugarer) switchStmtD(
	ctx *functionContext, ti info.TypeInfo, stmt ast.PStatement,
	pre ast.SourceAstOption[ast.PSimpleStmt], exp ast.PExpression, dflt ast.SourceSwitchDefaultBlocksVector,
	src sourceMeta, clausesD func(exprVar *in.LocalVar) w[[]switchClause],
) w[in.Stmt] {
	fx := &statementEffects{}
	dPre := bindW(fx, d.maybeStmtD(ctx, widenStatementOption(pre), src))
	dExp := bindW(fx, d.exprD(ctx, ti, exp))
	exprVar := bindW(fx, d.freshDeclaredExclusiveVar(dExp.GetTyp().WithAddressability(theory.ExclusiveVariable), stmt, ti, dExp.GetInfo()))
	exprAss := d.singleAss(in.NewAssigneeVar(exprVar), dExp, dExp.GetInfo())
	fx.write(exprAss)
	clauses := bindW(fx, clausesD(exprVar))

	var clauseBody in.Stmt = emptySeqn(src)
	if dflt.Len() > 1 {
		util.Violation("switch statement has more than one default clause")
	} else if dflt.Len() == 1 {
		clauseBody = bindW(fx, d.stmtD(ctx, ti, dflt.At(0)))
	}

	for idx := len(clauses) - 1; idx >= 0; idx-- { // foldRight(dfltStmt)
		c := clauses[idx]
		clauseBody = in.NewIf(c.cond, c.body, clauseBody, c.body.GetInfo())
	}
	return yieldW[in.Stmt](fx, in.NewSeqn([]in.Stmt{dPre, exprAss, clauseBody}, src))
}

// goStmtD is the PGoStmt case of stmtD.
func (d *desugarer) goStmtD(ctx *functionContext, ti info.TypeInfo, exp ast.PExpression, src sourceMeta) w[in.Stmt] {
	unexpectedExprError := func() string { return fmt.Sprintf("unexpected expression %s in go statement", exp.String()) }

	inv, ok := exp.(*ast.PInvoke)
	if !ok {
		return stmtViolation[w[in.Stmt]](unexpectedExprError())
	}
	resolved, ok := d.resolveLoweringPattern(ti, inv)
	if !ok {
		return stmtViolation[w[in.Stmt]](unexpectedExprError())
	}
	switch p := resolved.(type) {
	case *ap.FunctionCall:
		// No closure calls for now
		return mapW(d.functionCallDAux(ctx, ti, p, inv, src), func(c desugaredCall) in.Stmt {
			if c.expr != nil { // Right
				switch call := c.expr.(type) {
				case *in.PureFunctionCall:
					return in.NewGoFunctionCall(call.Func, call.Args, src)
				case *in.PureMethodCall:
					return in.NewGoMethodCall(call.Recv, call.Meth, call.Args, src)
				}
			} else { // Left
				switch call := c.stmt.(type) {
				case *in.FunctionCall:
					return in.NewGoFunctionCall(call.Func, call.Args, src)
				case *in.MethodCall:
					return in.NewGoMethodCall(call.Recv, call.Meth, call.Args, src)
				}
			}
			return stmtViolation[in.Stmt](unexpectedExprError())
		})
	case *ap.ClosureCall:
		return mapW(d.closureCallDAux(ctx, ti, inv, src), func(c desugaredCall) in.Stmt {
			if c.expr != nil { // Right
				if call, ok := c.expr.(*in.PureClosureCall); ok {
					return in.NewGoClosureCall(call.Closure, call.Args, call.Spec, src)
				}
			} else if call, ok := c.stmt.(*in.ClosureCall); ok { // Left
				return in.NewGoClosureCall(call.Closure, call.Args, call.Spec, src)
			}
			return stmtViolation[in.Stmt](unexpectedExprError())
		})
	default:
		return stmtViolation[w[in.Stmt]](unexpectedExprError())
	}
}

// deferStmtD is the PDeferStmt case of stmtD.
func (d *desugarer) deferStmtD(ctx *functionContext, ti info.TypeInfo, exp ast.PDeferrable, src sourceMeta) w[in.Stmt] {
	unexpectedExprError := func() string {
		return fmt.Sprintf("unexpected expression %s in defer statement", exp.String())
	}

	switch e := exp.(type) {
	case *ast.PInvoke:
		if resolved, ok := d.resolveLoweringPattern(ti, e); ok {
			if p, ok := resolved.(ap.FunctionLikeCall); ok {
				return mapW(d.functionLikeCallDAux(ctx, ti, p, e, src), func(c desugaredCall) in.Stmt {
					if c.expr == nil { // Left
						if call, ok := c.stmt.(in.Deferrable); ok {
							return in.NewDefer(call, src)
						}
					}
					return stmtViolation[in.Stmt](unexpectedExprError())
				})
			}
		}
		return stmtViolation[w[in.Stmt]](unexpectedExprError())

	case ast.PStatement:
		return mapW(d.stmtD(ctx, ti, e), func(s in.Stmt) in.Stmt {
			if deferrable, ok := s.(in.Deferrable); ok {
				return in.NewDefer(deferrable, src)
			}
			return stmtViolation[in.Stmt](unexpectedExprError())
		})

	default:
		return stmtViolation[w[in.Stmt]](unexpectedExprError())
	}
}

// outlineD is the POutline case of stmtD.
func (d *desugarer) outlineD(ctx *functionContext, ti info.TypeInfo, n *ast.POutline, src sourceMeta) w[in.Stmt] {
	name := d.rootName(n, ti) + "$" + d.loweringRelativeIdEnclosingFuncOrMethodDecl(n, ti)
    if d.scopedAttribution!=nil{return d.sourceOutlineD(ctx,ti,n,src,name)}
	var pres, posts []in.Assertion
	for _, p := range n.Spec.Pres() {
		pres = append(pres, d.specificationD(ctx, ti, p))
	}
	for _, p := range n.Spec.Posts() {
		posts = append(posts, d.specificationD(ctx, ti, p))
	}
	var measures []w[in.TerminationMeasure]
	for _, m := range n.Spec.TerminationMeasures.Values() {
		measures = append(measures, d.terminationMeasureD(ctx, ti, false, m))
	}
	_, _, terminationMeasures := sequence(measures).Run() // the source keeps only `.res`
	annotations := d.desugarBackendAnnotations(n.Spec.BackendAnnotations.Values())

	fx := &statementEffects{}
	if !n.Spec.IsTrusted {
		body := bindW(fx, d.writer.Seqn(d.stmtD(ctx, ti, n.Body)))
		return yieldW[in.Stmt](fx, in.NewOutline(name, pres, posts, terminationMeasures, annotations, body, false, src))
	}

	contextFree := func(ids []ast.PIdnNode) []*in.LocalVar {
		var out []*in.LocalVar
		for _, id := range ids {
			out = append(out, d.localVarContextFreeD(id, ti))
		}
		return out
	}

	declared := contextFree(d.loweringFreeDeclared(ti, n))
	// The dummy body preserves the reads and writes of the real body that target free variables.
	// This is done to avoid desugaring the actual body which may fail for trusted code.
	//
	// var arguments' := arguments
	// modified := dflt
	//  where
	//    arguments is the set of free variables in the body
	//    modified  is the set of free variables in the body that are modified
	arguments := contextFree(d.loweringFreeVariables(ti, n))
	allModified := contextFree(d.loweringFreeModified(ti, n))
	var argumentsCopy []*in.LocalVar
	for _, v := range arguments {
		argumentsCopy = append(argumentsCopy, in.NewLocalVar(v.Id+"$copy", v.Typ, src))
	}
	var dummyStmts []in.Stmt
	for idx, l := range argumentsCopy {
		dummyStmts = append(dummyStmts, in.NewSingleAss(in.NewAssigneeVar(l), arguments[idx], src))
	}
	for _, l := range allModified {
		if l.Typ.GetAddressability().IsExclusive() {
			dummyStmts = append(dummyStmts, in.NewSingleAss(in.NewAssigneeVar(l), in.NewDfltVal(l.Typ, src), src))
		}
	}
	dummyBody := in.NewBlock(localVarDeclarations(argumentsCopy), dummyStmts, src)

	// since the body of an outline is not a separate scope, we have to preserve variable declarations.
	fx.declare(localVarDeclarations(declared)...)
	return yieldW[in.Stmt](fx, in.NewOutline(name, pres, posts, terminationMeasures, annotations, dummyBody, true, src))
}

func (d *desugarer) switchCaseD(switchCase *ast.PExprSwitchCase, scrutinee in.AssignableVar, ctx *functionContext) w[switchClause] {
	fx := &statementEffects{}
	var ws []w[in.Expr]
	for _, clause := range switchCase.Left.Values() {
		ws = append(ws, d.exprD(ctx, d.info, clause))
	}
	acceptExprs := bindW(fx, sequence(ws))
	var acceptCond in.Expr = in.NewBoolLit(false, d.meta(switchCase, d.info))
	for idx := len(acceptExprs) - 1; idx >= 0; idx-- { // foldRight
		expr := acceptExprs[idx]
		acceptCond = in.NewOr(in.NewEqCmp(scrutinee, expr, expr.GetInfo()), acceptCond, expr.GetInfo())
	}
	stmt := bindW(fx, d.stmtD(ctx, d.info, switchCase.Body))
	return yieldW(fx, switchClause{cond: acceptCond, body: stmt})
}

func (d *desugarer) typeSwitchCaseD(switchCase *ast.PTypeSwitchCase, scrutinee in.AssignableVar, bind ast.SourceAstOption[*ast.PIdnDef], ctx *functionContext) w[switchClause] {
	left := switchCase.Left.Values()
	body := switchCase.Body
	metaCase := d.meta(switchCase, d.info)

	fx := &statementEffects{}
	var ws []w[in.Expr]
	for _, l := range left {
		switch t := l.(type) {
		case ast.PType:
			if _, isInterface := d.underlyingSourceType(d.loweringSymbType(d.info, t)).(*st.InterfaceT); isInterface {
				util.Violation(fmt.Sprintf("Interface Types are not supported in case clauses yet, but got %s", t.String()))
			}
			ws = append(ws, mapW(d.exprAndTypeAsExpr(ctx, d.info, t), func(e in.Expr) in.Expr {
				return in.NewEqCmp(in.NewTypeOf(scrutinee, d.meta(t, d.info)), e, metaCase)
			}))
		case *ast.PNilLit:
			ws = append(ws, mapW(d.exprAndTypeAsExpr(ctx, d.info, t), func(e in.Expr) in.Expr {
				return in.NewEqCmp(scrutinee, e, metaCase)
			}))
		default:
			util.Violation(fmt.Sprintf("Expected either a type or nil, but got %s instead", l.String()))
		}
	}
	acceptExprs := bindW(fx, sequence(ws))
	var acceptCond in.Expr = in.NewBoolLit(false, metaCase)
	for idx := len(acceptExprs) - 1; idx >= 0; idx-- { // foldRight
		expr := acceptExprs[idx]
		acceptCond = in.NewOr(expr, acceptCond, expr.GetInfo())
	}

	// In clauses with a case listing exactly one type, the variable has that type;
	// otherwise, the variable has the type of the expression in the TypeSwitchGuard
	context := ctx
	var assignDecls []in.BlockDeclaration
	var init []in.Stmt
	if bind.IsDefined() {
		var typ in.Type
		switch {
		case len(left) == 1:
			switch t := left[0].(type) {
			case ast.PType:
				typ = d.typeD(d.loweringSymbType(d.info, t), theory.RValue, reporting.ParserInternalSingleton)
			case *ast.PNilLit:
				typ = scrutinee.GetTyp()
			default:
				util.Violation(fmt.Sprintf("This case should be unreachable, but got Vector(%s)", t.String()))
			}
		case len(left) > 1:
			typ = scrutinee.GetTyp()
		default:
			util.Violation("This case should be unreachable, but got Vector()")
		}
		v := in.NewLocalVar(d.idName(bind.Get(), d.info), typ, reporting.ParserInternalSingleton)
		assignDecls = []in.BlockDeclaration{v}

		context = ctx.copy()
		d.loweringAddSubst(context, bind.Get(), v, d.info)

		init = []in.Stmt{in.NewSingleAss(in.NewAssigneeVar(v), in.NewTypeAssertion(scrutinee, v.Typ, v.Info), v.Info)}
	}

	dBody := d.blockD(context, d.info, body)
	block, ok := dBody.(*in.Block)
	if !ok {
		util.Violation(fmt.Sprintf("Expected Block as result from blockD, but got %s", showInternalNode(dBody)))
	}
	stmt := in.NewBlock(slices.Concat(assignDecls, block.Decls), slices.Concat(init, block.Stmts), d.meta(body, d.info))
	return yieldW(fx, switchClause{cond: acceptCond, body: stmt})
}

func (d *desugarer) multiassD(lefts []in.Assignee, right in.Expr, astCtx ast.PNode, src sourceMeta) in.Stmt {
	freshTarget := func(typ in.Type) *in.LocalVar { return d.freshExclusiveVar(typ, astCtx, d.info, src) }
	targetLike := func(l in.Assignee) *in.LocalVar {
		return freshTarget(in.AssigneeOp(l).GetTyp().WithAddressability(theory.ExclusiveVariable))
	}
	// assignTargets is the shape of all two-target cases: the fresh variables are declared by a block
	// (declare for the fresh variables is not necessary because they are put into a block), computed,
	// and then assigned to the left-hand sides.
	assignTargets := func(resTarget, successTarget *in.LocalVar, compute ...in.Stmt) in.Stmt {
		return in.NewBlock(
			[]in.BlockDeclaration{resTarget, successTarget},
			slices.Concat(compute, []in.Stmt{
				d.singleAss(lefts[0], resTarget, src),
				d.singleAss(lefts[1], successTarget, src),
			}),
			src)
	}

	switch n := right.(type) {
	case *in.Tuple:
		if len(n.Args) == len(lefts) {
			ss := make([]in.Stmt, 0, len(lefts))
			for idx, l := range lefts {
				ss = append(ss, d.singleAss(l, n.Args[idx], src))
			}
			return in.NewSeqn(ss, src)
		}

	case *in.TypeAssertion:
		if len(lefts) == 2 {
			resTarget := targetLike(lefts[0])
			successTarget := targetLike(lefts[1])
			return assignTargets(resTarget, successTarget,
				in.NewSafeTypeAssertion(resTarget, successTarget, n.Exp, n.Arg, n.Info))
		}

	case *in.Receive:
		if len(lefts) == 2 {
			resTarget := targetLike(lefts[0])
			successTarget := freshTarget(in.NewBoolT(theory.ExclusiveVariable))
			closedProxy := d.builtInMPredicateProxy(st.ClosedMPredTag, n.Channel.GetTyp(), []in.Type{}, src)
			return assignTargets(resTarget, successTarget,
				in.NewSafeReceive(resTarget, successTarget, n.Channel, n.RecvChannel, n.RecvGivenPerm, n.RecvGotPerm, closedProxy, n.Info))
		}

	case *in.IndexedExp:
		if len(lefts) == 2 {
			switch t := n.BaseUnderlyingType.(type) {
			case *in.MapT:
				resTarget := targetLike(lefts[0])
				successTarget := freshTarget(in.NewBoolT(theory.ExclusiveVariable))
				return assignTargets(resTarget, successTarget,
					in.NewSafeMapLookup(resTarget, successTarget, n, n.Info))
			case *in.MathMapT:
				// in contrast to a lookup in a map, a lookup in a mathematical map is only well-defined if the key is
				// contained in the map. Thus, the zero value of the value type is assigned for keys that are not contained.
				resTarget := targetLike(lefts[0])
				successTarget := freshTarget(in.NewBoolT(theory.ExclusiveVariable))
				contains := in.NewContains(n.Index, in.NewMapKeys(n.Base, t, src), src)
				lookup := in.NewConditional(contains, n, in.NewDfltVal(n.GetTyp(), src), n.GetTyp(), src)
				// the results are computed before they are assigned because a target may occur in `n`
				return assignTargets(resTarget, successTarget,
					d.singleAss(in.NewAssigneeVar(resTarget), lookup, src),
					d.singleAss(in.NewAssigneeVar(successTarget), contains, src))
			}
		}
	}

	shown := make([]string, 0, len(lefts))
	for _, l := range lefts {
		shown = append(shown, showInternalNode(l))
	}
	return stmtViolation[in.Stmt](fmt.Sprintf("Multi assignment of %s to Vector(%s) is not supported",
		showInternalNode(right), strings.Join(shown, ", ")))
}

// Expressions — pinned Desugar.scala:2143–3361.

func (d *desugarer) derefD(ctx *functionContext, ti info.TypeInfo, p *ap.Deref, src sourceMeta) w[*in.Deref] {
	return mapW(d.exprD(ctx, ti, p.Base), func(e in.Expr) *in.Deref {
		return in.NewDeref(e, d.underlyingType(e.GetTyp()), src)
	})
}

func (d *desugarer) fieldSelectionD(ctx *functionContext, ti info.TypeInfo, p *ap.FieldSelection, src sourceMeta) w[*in.FieldRef] {
	return mapW(d.exprD(ctx, ti, p.Base), func(r in.Expr) *in.FieldRef {
		base := d.applyPatternMemberPathD(r,p,p.Path,src)
		f := d.structMemberD(p.Symb, theory.FieldLookup(base.GetTyp().GetAddressability()), src)
		return in.NewFieldRef(base, f, src)
	})
}

func (d *desugarer) adtSelectionD(ctx *functionContext, ti info.TypeInfo, p *ap.AdtField, src sourceMeta) w[in.Expr] {
	return mapW(d.exprD(ctx, ti, p.Base), func(base in.Expr) in.Expr {
		switch s := p.Symb.(type) {
		case *st.AdtDestructor:
			tc := contextInfo(s.Context())
			adt := d.loweringSymbType(tc, s.AdtType).(*st.AdtT)
			return in.NewAdtDestructor(base, in.NewField(d.nm.adtField(s.Decl.Id.Name, adt.Decl()),
				d.typeD(d.loweringSymbType(tc, s.Decl.Typ), theory.MathDataStructureElement, src), true, src), src)
		case *st.AdtDiscriminator:
			tc := contextInfo(s.Context())
			t := d.loweringDeclaredSymbType(tc, s.TypeDecl)
			return in.NewAdtDiscriminator(base, d.adtClauseProxy(d.nm.adt(t), s.Decl, tc.GetTypeInfo()), src)
		default:
			panic(violationf("Expected AdtDiscriminator or AdtDestructor, but got %T", s))
		}
	})
}

// desugaredCall represents Either[(Vector[LocalVar], Stmt), Expr].
// A non-nil expr is the pure branch; otherwise stmt and targets are the impure branch.
type desugaredCall struct {
	targets []*in.LocalVar
	stmt in.Stmt
	expr in.Expr
}

func (d *desugarer) functionLikeCallD(ctx *functionContext, ti info.TypeInfo, p ap.FunctionLikeCall, expr *ast.PInvoke, src sourceMeta) w[in.Expr] {
	return flatMap(d.functionLikeCallDAux(ctx, ti, p, expr, src), func(call desugaredCall) w[in.Expr] {
		if call.expr != nil { return unit[in.Expr](call.expr) }
		decls := make([]in.BlockDeclaration, len(call.targets))
		tuple := make([]in.Expr, len(call.targets))
		for i, t := range call.targets { decls[i], tuple[i] = t, t }
		var result in.Expr
		if len(tuple) == 1 { result = tuple[0] } else { result = in.NewTuple(tuple, src) }
		return write[in.Expr]([]in.Stmt{call.stmt}, decls, result)
	})
}

func (d *desugarer) functionLikeCallDAux(ctx *functionContext, ti info.TypeInfo, p ap.FunctionLikeCall, expr *ast.PInvoke, src sourceMeta) w[desugaredCall] {
	switch p := p.(type) {
	case *ap.FunctionCall:
		return d.functionCallDAux(ctx, ti, p, expr, src)
	case *ap.ClosureCall:
		return d.closureCallDAux(ctx, ti, expr, src)
	default:
		panic(fmt.Sprintf("expected function or closure call, got %T", p))
	}
}

func exprTypes(args []in.Expr) []in.Type {
	typ := make([]in.Type, len(args))
	for i, arg := range args { typ[i] = arg.GetTyp() }
	return typ
}

func (d *desugarer) functionCallDAux(ctx *functionContext, ti info.TypeInfo, p *ap.FunctionCall, expr *ast.PInvoke, src sourceMeta) w[desugaredCall] {
	callee := p.Callee
	getBuiltInFuncType := func(f ap.BuiltInFunctionKind) *st.FunctionT {
		// Source obtains the fresh AbstractType before any argument types.
		abstractType := d.loweringBuiltinType(ti, f.GetSymb().(st.BuiltInEntity).Tag())
        if d.scopedAttribution!=nil {
            var args st.ScopedSourceFrontendTypeVector
            switch base:=f.(type) {
            case *ap.BuiltInFunction:
                original,ok:=p.ScopedSourceArgs()
                if !ok{panic(scopedLoweringAttributionUnavailable{stage:"actual builtin FunctionCall argument Vector"})}
                args=st.ScopedSourceMapInvocationTypes(original,d.loweringExprTypeFunction(ti))
            case *ap.BuiltInReceivedMethod:
                args=st.ScopedSourceTypeVector1(d.loweringExprType(ti,base.Recv))
            case *ap.BuiltInMethodExpr:
                args=st.ScopedSourceTypeVector1(d.loweringSymbType(ti,base.Typ))
            default:
                panic(scopedLoweringAttributionUnavailable{stage:"actual builtin function kind"})
            }
            return d.loweringSourceBuiltinApply(abstractType,args,func()st.BuiltInMemberTag{return f.GetSymb().(st.BuiltInEntity).Tag()})
        }
		var args []st.Type
		switch f := f.(type) {
		case *ap.BuiltInFunction:
			for _, arg := range p.Args() { args = append(args, d.loweringExprType(ti, arg)) }
		case *ap.BuiltInReceivedMethod:
			args = []st.Type{d.loweringExprType(ti, f.Recv)}
		case *ap.BuiltInMethodExpr:
			args = []st.Type{d.loweringSymbType(ti, f.Typ)}
		default:
			panic(violationf("This case should be unreachable, but got %T", f))
		}
		util.ViolationCondition(d.loweringBuiltinDefined(abstractType, args), func() string {
			return "cannot type built-in member " + builtinTagProductName(f.GetSymb().(st.BuiltInEntity).Tag()) + " as it is not defined for arguments " + builtinTypeVectorString(args)
		})
		return d.loweringBuiltinApply(abstractType, args)
	}
	getFunctionProxy := func(f ap.FunctionKind, args []in.Expr) *in.FunctionProxy {
		switch f := f.(type) {
		case *ap.Function:
			return d.functionProxy(f.Id, ti)
		case *ap.BuiltInFunction:
			return d.builtInFunctionProxy(f.Symb.Tag().(st.BuiltInFunctionTag), exprTypes(args), src)
		default:
			panic(violationf("This case should be unreachable, but got %T", f))
		}
	}
	getMethodProxy := func(f ap.FunctionKind, recv in.Expr, args []in.Expr) *in.MethodProxy {
		switch f := f.(type) {
		case *ap.ReceivedMethod:
			return d.methodProxy(f.Id, ti)
		case *ap.MethodExpr:
			return d.methodProxy(f.Id, ti)
		case ap.BuiltInMethodKind:
			tag := f.GetSymb().(*st.BuiltInMethod).Tag().(st.BuiltInMethodTag)
			return d.builtInMethodProxy(tag, recv.GetTyp(), exprTypes(args), src)
		default:
			panic(violationf("This case should be unreachable, but got %T", f))
		}
	}
    convertArgs := func(args sourceCallArgumentBinding) sourceCallArgumentBinding {
        if f,ok:=callee.(ap.BuiltInFunctionKind);ok{
            ft:=getBuiltInFuncType(f)
            if args.known{return d.sourceConvertFunctionCallArguments(args,ft)}
            return sourceCallArgumentBinding{native:d.functionArguments(ft,args.values())}
        }
        symb:=callee.GetSymb().(st.WithArguments)
        if args.known{return d.sourceConvertCallArguments(args,d.sourceCallConversionParameterTypes(symb))}
        return sourceCallArgumentBinding{native:d.symbolArguments(symb,args.values())}
    }
	getSpec := func() *in.ClosureSpec {
		if spec := p.MaybeSpec(); spec.IsDefined() { return d.closureSpecD(ctx, ti, spec.Get()) }
		return nil
	}
    var dArgs w[[]in.Expr]
    var sourceDArgs w[sourceCallArgumentBinding]
    if d.scopedAttribution!=nil{
        var sourceParams st.ScopedSourceFrontendTypeVector
        if f,ok:=callee.(ap.BuiltInFunctionKind);ok{
            var known bool
            sourceParams,known=getBuiltInFuncType(f).ScopedSourceFunctionVector()
            if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual builtin function-call parameter Vector"})}
        }else{
            sourceParams=d.sourceCallParameterTypes(callee.GetSymb().(st.WithArguments))
        }
        args,known:=p.ScopedSourceArgs()
        if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual function-call invocation argument Vector"})}
        sourceDArgs=d.sourceFunctionCallArgsD(args,sourceParams,ctx,ti,src)
    }else{
        var params []st.Type
        if f, ok := callee.(ap.BuiltInFunctionKind); ok {
            params = getBuiltInFuncType(f).Args()
        } else {
            f := callee.GetSymb().(st.WithArguments)
            for _, param := range f.Args() { params = append(params, d.loweringMiscType(contextInfo(f.Context()), param)) }
        }
        dArgs=d.functionCallArgsD(p.Args(),params,ctx,ti,src)
    }
    mapArgs:=func(f func(sourceCallArgumentBinding)desugaredCall)w[desugaredCall]{
        if d.scopedAttribution!=nil{return mapW(sourceDArgs,f)}
        return mapW(dArgs,func(args []in.Expr)desugaredCall{return f(sourceCallArgumentBinding{native:args})})
    }
	var resT in.Type
	var targets []*in.LocalVar
	if f, ok := callee.(ap.BuiltInFunctionKind); ok {
		resT = d.typeD(getBuiltInFuncType(f).Result(), theory.CallResult, src)
		if _, isVoid := resT.(*in.VoidT); !isVoid { targets = []*in.LocalVar{d.freshExclusiveVar(resT, expr, ti, src)} }
	} else {
		f := callee.GetSymb().(st.WithResult)
		tc := contextInfo(f.Context())
		resT = d.typeD(d.loweringMiscType(tc, f.Result()), theory.CallResult, src)
		for _, out := range f.Result().Outs.Values() {
			targets = append(targets, d.freshExclusiveVar(d.typeD(d.loweringSymbType(tc, out.GetType()), theory.ExclusiveVariable, src), expr, ti, src))
		}
	}
	var isPure bool
	switch f := callee.GetSymb().(type) {
	case *st.Function: isPure = f.IsPure()
	case *st.Closure: isPure = f.IsPure()
	case st.Method: isPure = f.IsPure()
	case *st.DomainFunction: isPure = true
	case *st.BuiltInFunction: isPure = f.IsPure()
	case *st.BuiltInMethod: isPure = f.IsPure()
	default: panic(violationf("This case should be unreachable, but got %T", f))
	}
	functionCall := func(id *ast.PIdnUse, sourceArgs sourceCallArgumentBinding) desugaredCall {
        args:=sourceArgs.values()
		spec := getSpec()
		proxy := getFunctionProxy(callee, args)
		if spec != nil {
			object := in.NewFunctionObject(proxy, d.typeD(d.loweringIdType(ti, id), theory.RValue, src), src)
			if isPure { return desugaredCall{expr: in.NewPureClosureCall(object, args, spec, resT, src)} }
			return desugaredCall{targets: targets, stmt: in.NewClosureCall(targets, object, args, spec, src)}
		}
        if isPure {
            if sourceArgs.known{return desugaredCall{expr:in.NewSourcePureFunctionCall(proxy,sourceArgs.source,resT,expr.Reveal,src)}}
            return desugaredCall{expr:in.NewPureFunctionCall(proxy,args,resT,expr.Reveal,src)}
        }
		return desugaredCall{targets: targets, stmt: in.NewFunctionCall(targets, proxy, args, src)}
	}
	methodCall := func(recv in.Expr, proxy *in.MethodProxy, sourceArgs sourceCallArgumentBinding, spec *in.ClosureSpec) desugaredCall {
        args:=sourceArgs.values()
		if spec != nil {
			results := []in.Type{resT}
			if tuple, ok := resT.(*in.TupleT); ok { results = tuple.Ts }
			object := in.NewMethodObject(recv, proxy, in.NewFunctionT(exprTypes(args), results, theory.RValue), src)
			if isPure { return desugaredCall{expr: in.NewPureClosureCall(object, args, spec, resT, src)} }
			return desugaredCall{targets: targets, stmt: in.NewClosureCall(targets, object, args, spec, src)}
		}
        if isPure {
            if sourceArgs.known{return desugaredCall{expr:in.NewSourcePureMethodCall(recv,proxy,sourceArgs.source,resT,expr.Reveal,src)}}
            return desugaredCall{expr:in.NewPureMethodCall(recv,proxy,args,resT,expr.Reveal,src)}
        }
		return desugaredCall{targets: targets, stmt: in.NewMethodCall(targets, recv, proxy, args, src)}
	}
	type recvAndArgs struct { recv in.Expr; args sourceCallArgumentBinding }
	methodResult := func(pair recvAndArgs) desugaredCall {
		args := convertArgs(pair.args)
		proxy := getMethodProxy(callee, pair.recv, args.values())
		return methodCall(pair.recv, proxy, args, getSpec())
	}
	received := func(e ast.PExpression, p ap.Pattern, path []resolution.MemberPath) w[desugaredCall] {
		return flatMap(d.exprD(ctx, ti, e), func(r in.Expr) w[desugaredCall] {
			return mapArgs(func(args sourceCallArgumentBinding)desugaredCall {
				return methodResult(recvAndArgs{d.applyPatternMemberPathD(r,p,path,src), args})
			})
		})
	}
	methodExpr := func(p ap.Pattern, path []resolution.MemberPath) w[desugaredCall] {
		return mapArgs(func(args sourceCallArgumentBinding)desugaredCall {
            return methodResult(recvAndArgs{d.applyPatternMemberPathD(args.head(),p,path,src),args.tail()})
		})
	}
	switch c := callee.(type) {
	case *ap.Function:
		return mapArgs(func(args sourceCallArgumentBinding)desugaredCall{return functionCall(c.Id,convertArgs(args))})
	case *ap.BuiltInFunction:
		return mapArgs(func(args sourceCallArgumentBinding)desugaredCall{return functionCall(c.Id,convertArgs(args))})
	case *ap.ImplicitlyReceivedInterfaceMethod:
		tc := contextInfo(c.Symb.Context()).GetTypeInfo()
		if ti != tc { panic(violationf("invariance in desugarer violated: interface methods can only be implicitly call in the interface itself")) }
		return mapArgs(func(args sourceCallArgumentBinding)desugaredCall {
			converted := convertArgs(args)
			proxy := d.methodProxy(c.Id, tc)
			recvT := d.typeD(c.Symb.ItfType(), theory.Receiver, src)
			spec := getSpec()
			return methodCall(d.implicitThisD(recvT, src), proxy, converted, spec)
		})
	case *ap.DomainFunction:
		return mapArgs(func(args sourceCallArgumentBinding)desugaredCall {
			converted := convertArgs(args)
            proxy:=d.domainFunctionProxy(c.Symb)
            if converted.known{return desugaredCall{expr:in.NewSourceDomainFunctionCall(proxy,converted.source,resT,src)}}
            return desugaredCall{expr:in.NewDomainFunctionCall(proxy,converted.values(),resT,src)}
		})
	case *ap.ReceivedMethod:
		return received(c.Recv,c,c.Path)
	case *ap.BuiltInReceivedMethod:
		return received(c.Recv,c,c.Path)
	case *ap.MethodExpr:
		return methodExpr(c,c.Path)
	case *ap.BuiltInMethodExpr:
		return methodExpr(c,c.Path)
	default:
		panic(violationf("expected symbol with arguments and result or a built-in entity, but got %T", c))
	}
}

func (d *desugarer) closureCallDAux(ctx *functionContext, ti info.TypeInfo, expr *ast.PInvoke, src sourceMeta) w[desugaredCall] {
	s := expr.Spec.Get()
	p, _ := d.resolveLoweringPattern(ti, s.Func)
	t, ok := p.(ap.ClosureSpecTarget)
	if !ok { panic(violationf("expected closure spec or function literal")) }
	f := t.GetSymb().(st.ClosureSpecTarget)
	isPure := f.IsPure()
	spec := d.closureSpecD(ctx, ti, s)
	tc := contextInfo(f.Context())
	var params []st.Type
	for i, param := range f.Args() {
		if _, applied := spec.Params.GetAt(i+1); !applied { params = append(params, d.loweringMiscType(tc, param)) }
	}
	return flatMap(d.functionCallArgsD(expr.Args.Values(), params, ctx, ti, src), func(dArgs []in.Expr) w[desugaredCall] {
		args := d.arguments(dArgs, params)
		return mapW(d.exprD(ctx, ti, expr.Base.(ast.PExpression)), func(closure in.Expr) desugaredCall {
			if isPure {
				resT := d.typeD(d.loweringMiscType(tc, f.Result()), theory.CallResult, src)
				return desugaredCall{expr: in.NewPureClosureCall(closure, d.arguments(args, params), spec, resT, src)}
			}
			var targets []*in.LocalVar
			for _, out := range f.Result().Outs.Values() {
				targets = append(targets, d.freshExclusiveVar(d.typeD(d.loweringSymbType(tc, out.GetType()), theory.ExclusiveVariable, src), expr, ti, src))
			}
			return desugaredCall{targets: targets, stmt: in.NewClosureCall(targets, closure, d.arguments(args, params), spec, src)}
		})
	})
}

func (d *desugarer) functionCallArgsD(args []ast.PExpression, params []st.Type, ctx *functionContext, ti info.TypeInfo, src sourceMeta) w[[]in.Expr] {
	parameterCount := len(params)
	var variadic *st.VariadicT
	if parameterCount != 0 { variadic, _ = params[parameterCount-1].(*st.VariadicT) }
	res := mapW(d.expressionListD(ctx, ti, args), func(args []in.Expr) []in.Expr {
		if len(args) == 1 && parameterCount > 1 {
			if tuple, ok := args[0].(*in.Tuple); ok { return tuple.Args }
		}
		return args
	})
	if variadic == nil { return res }
    return d.functionCallVariadicArgsD(res,args,parameterCount,variadic.Elem,ti,src)
}
func (d *desugarer) functionCallVariadicArgsD(res w[[]in.Expr],args []ast.PExpression,parameterCount int,sourceElem func()st.Type,ti info.TypeInfo,src sourceMeta)w[[]in.Expr]{
	return flatMap(res, func(res []in.Expr) w[[]in.Expr] {
		elem := d.typeD(sourceElem(), theory.SliceElement, src)
		pack := func(prefix, rest []in.Expr) w[[]in.Expr] {
			// getArgsMap (Desugar.scala:2450-2453): args.zipWithIndex.map{case (arg, index) => BigInt(index) -> ..}.toMap,
			// so the construction order is the argument index order.
			bindings := make([]in.SourceIndexedExprBinding,0,len(rest))
			for i,arg:=range rest{
				k:=big.NewInt(int64(i))
				bindings=append(bindings,in.SourceIndexedExprBinding{Index:k,Value:d.implicitConversion(arg.GetTyp(),elem,arg)})
			}
			elems:=in.NewSourceIndexedExprMap(bindings)
			return flatMap(d.freshDeclaredExclusiveVar(in.NewSliceT(elem, theory.Exclusive), args[len(args)-1], ti, src), func(target *in.LocalVar) w[[]in.Expr] {
				return write([]in.Stmt{in.NewNewSliceLit(target, elem, elems, src)}, nil, append(append([]in.Expr(nil), prefix...), target))
			})
		}
		if len(res) != 0 {
			t := res[len(res)-1].GetTyp()
			if slice, ok := d.underlyingType(t).(*in.SliceT); ok && len(res) == parameterCount && sameType(slice.Elems, elem) {
				// An unpacked slice is already passed as the last argument.
				return unit(res)
			}
			if _, ok := t.(*in.TupleT); ok && len(res) == 1 && parameterCount == 1 {
				return pack(nil, res[0].(*in.Tuple).Args)
			}
		}
		switch {
		case len(res) >= parameterCount:
			return pack(res[:parameterCount-1], res[parameterCount-1:])
		case len(res) == parameterCount-1:
			return unit(append(append([]in.Expr(nil), res...), in.NewNilLit(in.NewSliceT(elem, theory.Nil), src)))
		default:
			panic(violationf("this case should be unreachable, but got %d", len(res)))
		}
	})
}

func (d *desugarer) implicitConversion(from, to in.Type, exp in.Expr) in.Expr {
	fromUt, toUt := d.underlyingType(from), d.underlyingType(to)
	_, fromInterface := fromUt.(*in.InterfaceT)
	if _, toInterface := toUt.(*in.InterfaceT); toInterface && !fromInterface {
		return in.NewToInterface(exp, toUt, exp.GetInfo())
	}
	return exp
}

// indexType returns a (mathematical) map's key type or an integer for other indexable types.
func (d *desugarer) indexType(typ in.Type) (in.Type, bool) {
	switch t := d.underlyingType(typ).(type) {
	case *in.MapT: return t.Keys, true
	case *in.MathMapT: return t.Keys, true
	case *in.ArrayT, *in.SliceT, *in.SequenceT, *in.StringT:
		return in.NewIntT(theory.RValue, util.UnboundedInteger), true
	case *in.PointerT:
		if _, ok := d.underlyingType(t.T).(*in.ArrayT); ok { return in.NewIntT(theory.RValue, util.UnboundedInteger), true }
	}
	return nil, false
}

func (d *desugarer) elementType(typ in.Type) (in.Type, bool) {
	switch t := d.underlyingType(typ).(type) {
	case *in.ArrayT: return t.Elems, true
	case *in.SliceT: return t.Elems, true
	case *in.SequenceT: return t.T, true
	case *in.SetT: return t.T, true
	case *in.MultisetT: return t.T, true
	case *in.MapT: return t.Values, true
	case *in.MathMapT: return t.Values, true
	default: return nil, false
	}
}

func (d *desugarer) membershipType(typ in.Type) (in.Type, bool) {
	switch t := d.underlyingType(typ).(type) {
	case *in.MapT, *in.MathMapT: return d.indexType(typ)
	default: return d.elementType(t)
	}
}

func (d *desugarer) singleAss(left in.Assignee, right in.Expr, src sourceMeta) *in.SingleAss {
	return in.NewSingleAss(left, d.implicitConversion(right.GetTyp(), in.AssigneeOp(left).GetTyp(), right), src)
}

func (d *desugarer) symbolArguments(symb st.WithArguments, args []in.Expr) []in.Expr {
	tc := contextInfo(symb.Context())
	ps := symb.Args()
	params := make([]st.Type, len(ps))
	for i, p := range ps { params[i] = d.loweringSymbType(tc, p.GetType()) }
	return d.arguments(args, params)
}

func (d *desugarer) functionArguments(ft *st.FunctionT, args []in.Expr) []in.Expr {
	params := ft.Args()
	if len(args) != len(params) { panic(violationf("expected same number of arguments and types")) }
	return d.arguments(args, params)
}

func (d *desugarer) predicateArguments(pt *st.PredT, args []in.Expr) []in.Expr {
	params := pt.Args()
	if len(args) != len(params) { panic(violationf("expected same number of arguments and types")) }
	return d.arguments(args, params)
}

// arguments converts the pairs in args zip params (zip stops at the shorter input).
func (d *desugarer) arguments(args []in.Expr, params []st.Type) []in.Expr {
	n := min(len(args), len(params))
	paramTypes := make([]in.Type, n)
	for i := range paramTypes { paramTypes[i] = d.typeD(params[i], theory.InParameter, args[i].GetInfo()) }
	out := make([]in.Expr, n)
	for i, to := range paramTypes { out[i] = d.implicitConversion(args[i].GetTyp(), to, args[i]) }
	return out
}

func (d *desugarer) assigneeD(ctx *functionContext, expr ast.PExpression) w[in.Assignee] {
	ti := d.info
	src := d.meta(expr, ti)
	variable := func(id ast.PIdnNode) w[in.Assignee] {
		v, ptr := d.assignableVarD(ctx, ti, id)
		if ptr != nil { return unit[in.Assignee](in.NewAssigneePointer(ptr)) }
		return unit[in.Assignee](in.NewAssigneeVar(v))
	}
	p, _ := d.resolveLoweringPattern(ti, expr)
	switch p := p.(type) {
	case *ap.LocalVariable: return variable(p.Id)
	case *ap.GlobalVariable: return variable(p.Id)
	case *ap.Deref:
		return mapW(d.derefD(ctx, ti, p, src), func(v *in.Deref) in.Assignee { return in.NewAssigneePointer(v) })
	case *ap.FieldSelection:
		return mapW(d.fieldSelectionD(ctx, ti, p, src), func(v *in.FieldRef) in.Assignee { return in.NewAssigneeField(v) })
	case *ap.IndexedExp:
		return mapW(d.indexedPatternExprD(p, ctx, ti, src), func(v *in.IndexedExp) in.Assignee { return in.NewAssigneeIndex(v) })
	case *ap.BlankIdentifier:
		return flatMap(d.exprD(ctx, ti, p.Decl), func(e in.Expr) w[in.Assignee] {
			return mapW(d.freshDeclaredExclusiveVar(e.GetTyp(), expr, ti, src), func(v *in.LocalVar) in.Assignee { return in.NewAssigneeVar(v) })
		})
	default:
		panic(violationf("unexpected ast pattern %T", p))
	}
}

func (d *desugarer) addressableD(ctx *functionContext, ti info.TypeInfo, expr ast.PExpression) w[in.Addressable] {
	src := d.meta(expr, ti)
	p, _ := d.resolveLoweringPattern(ti, expr)
	switch p := p.(type) {
	case *ap.LocalVariable:
		switch r := d.varD(ctx, ti, p.Id).(type) {
		case *in.LocalVar: return unit[in.Addressable](in.NewAddressableVar(r))
		case *in.Deref: return unit[in.Addressable](in.NewAddressablePointer(r))
		default: panic(violationf("expected variable reference but got %T", r))
		}
	case *ap.GlobalVariable: return unit[in.Addressable](in.NewAddressableGlobalVar(d.globalVarD(p.Symb, src)))
	case *ap.Deref:
		return mapW(d.derefD(ctx, ti, p, src), func(v *in.Deref) in.Addressable { return in.NewAddressablePointer(v) })
	case *ap.FieldSelection:
		return mapW(d.fieldSelectionD(ctx, ti, p, src), func(v *in.FieldRef) in.Addressable { return in.NewAddressableField(v) })
	case *ap.IndexedExp:
		return mapW(d.indexedPatternExprD(p, ctx, ti, src), func(v *in.IndexedExp) in.Addressable { return in.NewAddressableIndex(v) })
	default:
		panic(violationf("unexpected ast pattern %T ", p))
	}
}

func (d *desugarer) indexedExprD(base, index ast.PExpression, ctx *functionContext, ti info.TypeInfo, src sourceMeta) w[*in.IndexedExp] {
	return flatMap(d.exprD(ctx, ti, base), func(b in.Expr) w[*in.IndexedExp] {
		return mapW(d.exprD(ctx, ti, index), func(i in.Expr) *in.IndexedExp {
			t := d.underlyingType(b.GetTyp())
			if kt, ok := d.indexType(t); ok { i = d.implicitConversion(i.GetTyp(), kt, i) }
			return in.NewIndexedExp(b, i, t, src)
		})
	})
}

func (d *desugarer) indexedASTExprD(expr *ast.PIndexedExp, ctx *functionContext, ti info.TypeInfo) w[*in.IndexedExp] {
	return d.indexedExprD(expr.Base, expr.Index, ctx, ti, d.meta(expr, ti))
}

func (d *desugarer) indexedPatternExprD(expr *ap.IndexedExp, ctx *functionContext, ti info.TypeInfo, src sourceMeta) w[*in.IndexedExp] {
	return d.indexedExprD(expr.Base, expr.Index, ctx, ti, src)
}

func widenExpr[E in.Expr](writer w[E]) w[in.Expr] {
	return mapW(writer, func(e E) in.Expr { return e })
}

func (d *desugarer) expressionListD(ctx *functionContext, ti info.TypeInfo, args []ast.PExpression) w[[]in.Expr] {
	ws := make([]w[in.Expr], len(args))
	for i, arg := range args { ws[i] = d.exprD(ctx, ti, arg) }
	return sequence(ws)
}

func (d *desugarer) optionalExpressionD(ctx *functionContext, ti info.TypeInfo, arg ast.AstOption[ast.PExpression]) w[in.ExprOpt] {
	if !arg.Defined { return unit(in.ExprOpt{}) }
	return mapW(d.exprD(ctx, ti, arg.Value), func(e in.Expr) in.ExprOpt { return in.ExprOpt{Value: e, Defined: true} })
}

func (d *desugarer) sourceOptionalExpressionD(ctx *functionContext, ti info.TypeInfo, arg ast.SourceAstOption[ast.PExpression]) w[in.ExprOpt] {
	if arg.IsEmpty() { return unit(in.ExprOpt{}) }
	return mapW(d.exprD(ctx, ti, arg.Get()), func(e in.Expr) in.ExprOpt { return in.ExprOpt{Value: e, Defined: true} })
}

func (d *desugarer) exprD(ctx *functionContext, ti info.TypeInfo, expr ast.PExpression) w[in.Expr] {
	goE := func(e ast.PExpression) w[in.Expr] { return d.exprD(ctx, ti, e) }
	goT := func(e ast.PExpressionOrType) w[in.Expr] { return d.exprAndTypeAsExpr(ctx, ti, e) }
	goPerm := func(e ast.PExpression) w[in.Expr] { return d.permissionD(ctx, ti, e) }
	src := d.meta(expr, ti)
	if d.loweringExprType(ti, expr) == st.PermissionT {
		if res, ok := d.maybePermissionD(ctx, ti, expr); ok { return res }
	}
	if ctx.expD != nil {
		if res, ok := ctx.expD(expr); ok { return res }
	}
	binary := func(l w[in.Expr], r func() w[in.Expr], makeExpr func(in.Expr, in.Expr) in.Expr) w[in.Expr] {
		return flatMap(l, func(left in.Expr) w[in.Expr] {
			return mapW(r(), func(right in.Expr) in.Expr { return makeExpr(left, right) })
		})
	}
	plain := func(left, right ast.PExpression, makeExpr func(in.Expr, in.Expr) in.Expr) w[in.Expr] {
		return binary(goE(left), func() w[in.Expr] { return goE(right) }, makeExpr)
	}
	compare := func(left, right ast.PExpression, ordinary, permission func(in.Expr, in.Expr) in.Expr) w[in.Expr] {
		if d.loweringExprType(ti, left) == st.PermissionT || d.loweringExprType(ti, right) == st.PermissionT {
			return binary(goPerm(left), func() w[in.Expr] { return goPerm(right) }, permission)
		}
		return plain(left, right, ordinary)
	}
	equal := func(left, right ast.PExpressionOrType, makeExpr func(in.Expr, in.Expr) in.Expr) w[in.Expr] {
		if d.loweringExprOrType(ti, left) == st.PermissionT || d.loweringExprOrType(ti, right) == st.PermissionT {
			return binary(goPerm(left.(ast.PExpression)), func() w[in.Expr] { return goPerm(right.(ast.PExpression)) }, makeExpr)
		}
		return binary(goT(left), func() w[in.Expr] { return goT(right) }, makeExpr)
	}
	defined := func(t ast.PType) w[in.Expr] {
		return unit[in.Expr](in.NewDefinedTExpr(d.typeD(d.loweringSymbType(ti, t), theory.Exclusive, src).(*in.DefinedT).Name, src))
	}
	function := func(f *ap.Function) w[in.Expr] {
		name := d.idName(f.Id, ti)
		return unit[in.Expr](in.NewFunctionObject(in.NewFunctionProxy(name, src), d.typeD(d.loweringIdType(ti, f.Id), theory.RValue, src), src))
	}
	shortCircuit := func(left, right ast.PExpression, and bool) w[in.Expr] {
		if d.loweringIsPureExpression(ti, expr) {
			return plain(left, right, func(l, r in.Expr) in.Expr {
				if and { return in.NewAnd(l, r, src) }
				return in.NewOr(l, r, src)
			})
		}
		return flatMap(goE(left), func(l in.Expr) w[in.Expr] {
			rStmts, rDecls, r := goE(right).Run()
			res := d.freshExclusiveVar(in.NewBoolT(theory.Exclusive), expr, ti, src)
			fst := d.singleAss(in.NewAssigneeVar(res), l, src)
			snd := d.singleAss(in.NewAssigneeVar(res), r, src)
			rhs := in.NewBlock(rDecls, append(append([]in.Stmt(nil), rStmts...), snd), src)
			empty := in.NewBlock(nil, nil, src)
			then, els := rhs, empty
			if !and { then, els = empty, rhs }
			cond := in.NewIf(l, then, els, src)
			return flatMap(d.declaredExclusiveVar(res), func(_ *in.LocalVar) w[in.Expr] {
				return write[in.Expr]([]in.Stmt{fst, cond}, nil, res)
			})
		})
	}

	// Match the source node after applying Desugar.NoGhost.
	switch e := noGhost(expr).(type) {
	case *ast.PNamedOperand:
		p, _ := d.resolveLoweringPattern(ti, e)
		switch p := p.(type) {
		case *ap.Constant: return unit[in.Expr](d.globalConstD(p.Symb, src))
		case *ap.LocalVariable: return unit[in.Expr](d.varD(ctx, ti, e.Id))
		case *ap.GlobalVariable: return unit[in.Expr](d.globalVarD(p.Symb, src))
		case *ap.NamedType, *ap.BuiltInType: return defined(e)
		case *ap.Function: return function(p)
		case *ap.Closure:
			name := d.idName(p.Id, ti)
			return unit[in.Expr](in.NewClosureObject(in.NewFunctionLitProxy(name, src), d.typeD(d.loweringIdType(ti, p.Id), theory.RValue, src), src))
		default: panic(violationf("encountered unexpected pattern: %T", p))
		}
	case *ast.PDeref:
		p, _ := d.resolveLoweringPattern(ti, e)
		switch p := p.(type) {
		case *ap.Deref: return widenExpr(d.derefD(ctx, ti, p, src))
		case *ap.PointerType: return mapW(goT(p.Base), func(elem in.Expr) in.Expr { return in.NewPointerTExpr(elem, src) })
		default: panic(violationf("encountered unexpected pattern: %T", p))
		}
	case *ast.PReference:
		if c, ok := e.Operand.(*ast.PCompositeLit); ok {
			return flatMap(d.compositeLitD(ctx, ti, c), func(value in.Expr) w[in.Expr] {
				typ := in.NewPointerT(value.GetTyp().WithAddressability(theory.Shared), theory.Reference)
				return flatMap(d.freshDeclaredExclusiveVar(typ, expr, ti, src), func(v *in.LocalVar) w[in.Expr] {
					return write[in.Expr]([]in.Stmt{in.NewNew(v, value, src)}, nil, v)
				})
			})
		}
		return mapW(d.addressableD(ctx, ti, e.Operand), func(a in.Addressable) in.Expr {
			return in.NewRef(a, in.NewPointerT(in.AddressableOp(a).GetTyp(), theory.Reference), src)
		})
	case *ast.PDot:
		p, _ := d.resolveLoweringPattern(ti, e)
		switch p := p.(type) {
		case *ap.FieldSelection: return widenExpr(d.fieldSelectionD(ctx, ti, p, src))
		case *ap.AdtField: return d.adtSelectionD(ctx, ti, p, src)
		case *ap.Constant: return unit[in.Expr](d.globalConstD(p.Symb, src))
		case *ap.GlobalVariable: return unit[in.Expr](d.globalVarD(p.Symb, src))
		case *ap.NamedType, *ap.BuiltInType: return defined(e)
		case *ap.Function: return function(p)
		case *ap.ReceivedMethod:
			return mapW(goE(p.Recv), func(recv in.Expr) in.Expr {
				return in.NewMethodObject(d.applyPatternMemberPathD(recv,p,p.Path,src), d.methodProxy(p.Id, ti), d.typeD(d.loweringExprType(ti, e), theory.RValue, src), src)
			})
		case nil: panic(violationf("could not resolve %v", e))
		default: panic(violationf("only field selections, global constants, types and methods can be desugared to an expression, but got %T", p))
		}
	case *ast.PInvoke: return d.invokeD(ctx, ti, e)
	case *ast.PTypeAssertion:
		return mapW(goE(e.Base), func(base in.Expr) in.Expr { return in.NewTypeAssertion(base, d.typeD(d.loweringSymbType(ti, e.Typ), theory.TypeAssertionResult, src), src) })
	case *ast.PNegation: return mapW(goE(e.Operand), func(op in.Expr) in.Expr { return in.NewNegation(op, src) })
	case *ast.PEquals:
		return equal(e.Left, e.Right, func(l, r in.Expr) in.Expr { return in.NewEqCmp(l, r, src) })
	case *ast.PUnequals:
		return equal(e.Left, e.Right, func(l, r in.Expr) in.Expr { return in.NewUneqCmp(l, r, src) })
	case *ast.PGhostEquals:
		cmp := func(l, r in.Expr) in.Expr { return in.NewGhostEqCmp(l, r, src) }
		return compare(e.Left, e.Right, cmp, cmp)
	case *ast.PGhostUnequals:
		cmp := func(l, r in.Expr) in.Expr { return in.NewGhostUneqCmp(l, r, src) }
		return compare(e.Left, e.Right, cmp, cmp)
	case *ast.PLess:
		return compare(e.Left, e.Right,
			func(l, r in.Expr) in.Expr { return in.NewLessCmp(l, r, src) },
			func(l, r in.Expr) in.Expr { return in.NewPermLtCmp(l, r, src) })
	case *ast.PAtMost:
		return compare(e.Left, e.Right,
			func(l, r in.Expr) in.Expr { return in.NewAtMostCmp(l, r, src) },
			func(l, r in.Expr) in.Expr { return in.NewPermLeCmp(l, r, src) })
	case *ast.PGreater:
		return compare(e.Left, e.Right,
			func(l, r in.Expr) in.Expr { return in.NewGreaterCmp(l, r, src) },
			func(l, r in.Expr) in.Expr { return in.NewPermGtCmp(l, r, src) })
	case *ast.PAtLeast:
		return compare(e.Left, e.Right,
			func(l, r in.Expr) in.Expr { return in.NewAtLeastCmp(l, r, src) },
			func(l, r in.Expr) in.Expr { return in.NewPermGeCmp(l, r, src) })
	case *ast.PAnd:
		return shortCircuit(e.Left, e.Right, true)
	case *ast.POr:
		return shortCircuit(e.Left, e.Right, false)
	case *ast.PAdd:
		return plain(e.Left, e.Right, func(l, r in.Expr) in.Expr { return in.NewAdd(l, r, src) })
	case *ast.PSub:
		return plain(e.Left, e.Right, func(l, r in.Expr) in.Expr { return in.NewSub(l, r, src) })
	case *ast.PMul:
		return plain(e.Left, e.Right, func(l, r in.Expr) in.Expr { return in.NewMul(l, r, src) })
	case *ast.PMod:
		return plain(e.Left, e.Right, func(l, r in.Expr) in.Expr { return in.NewMod(l, r, src) })
	case *ast.PDiv:
		return plain(e.Left, e.Right, func(l, r in.Expr) in.Expr { return in.NewDiv(l, r, src) })
	case *ast.PBitAnd:
		return plain(e.Left, e.Right, func(l, r in.Expr) in.Expr { return in.NewBitAnd(l, r, src) })
	case *ast.PBitOr:
		return plain(e.Left, e.Right, func(l, r in.Expr) in.Expr { return in.NewBitOr(l, r, src) })
	case *ast.PBitXor:
		return plain(e.Left, e.Right, func(l, r in.Expr) in.Expr { return in.NewBitXor(l, r, src) })
	case *ast.PBitClear:
		return plain(e.Left, e.Right, func(l, r in.Expr) in.Expr { return in.NewBitClear(l, r, src) })
	case *ast.PShiftLeft:
		return plain(e.Left, e.Right, func(l, r in.Expr) in.Expr { return in.NewShiftLeft(l, r, src) })
	case *ast.PShiftRight:
		return plain(e.Left, e.Right, func(l, r in.Expr) in.Expr { return in.NewShiftRight(l, r, src) })
	case *ast.PBitNegation: return mapW(goE(e.Operand), func(op in.Expr) in.Expr { return in.NewBitNeg(op, src) })
	case ast.PLiteral: return d.litD(ctx, ti, e)
	case *ast.PUnfolding:
		acc := d.specificationD(ctx, ti, e.Pred).(*in.Access)
		return unit[in.Expr](in.NewUnfolding(acc, d.pureExprD(ctx, ti, e.Op), src))
	case *ast.PAsserting:
		ass := d.specificationD(ctx, ti, e.Ass)
		return unit[in.Expr](in.NewAsserting(ass, d.pureExprD(ctx, ti, e.Op), src))
	case *ast.PIndexedExp: return widenExpr(d.indexedASTExprD(e, ctx, ti))
	case *ast.PSliceExp: return d.sliceExpressionD(ctx, ti, e, src)
	case *ast.PLength: return mapW(goE(e.Exp), func(op in.Expr) in.Expr { return in.NewLength(op, src) })
	case *ast.PCapacity: return mapW(goE(e.Exp), func(op in.Expr) in.Expr { return in.NewCapacity(op, src) })
	case ast.PGhostExpression: return d.ghostExprD(ctx, ti, e)
	case *ast.PBlankIdentifier:
		typ := d.typeD(d.loweringExprType(ti, e), theory.ExclusiveVariable, src)
		return widenExpr(d.freshDeclaredExclusiveVar(typ, expr, ti, src))
	case *ast.PReceive:
		return mapW(goE(e.Operand), func(channel in.Expr) in.Expr {
			typ := channel.GetTyp()
			recvChannel := d.builtInMPredicateProxy(st.RecvChannelMPredTag, typ, nil, src)
			given := d.builtInMethodProxy(st.RecvGivenPermMethodTag, typ, nil, src)
			got := d.builtInMethodProxy(st.RecvGotPermMethodTag, typ, nil, src)
			return in.NewReceive(channel, recvChannel, given, got, src)
		})
	case *ast.PMake: return d.makeExpressionD(ctx, ti, e, src)
	case *ast.PNew:
		allocated := d.typeD(d.loweringSymbType(ti, e.Typ), theory.Exclusive, src)
		typ := in.NewPointerT(allocated.WithAddressability(theory.Shared), theory.Reference)
		return flatMap(d.freshDeclaredExclusiveVar(typ, expr, ti, src), func(v *in.LocalVar) w[in.Expr] {
			return write[in.Expr]([]in.Stmt{in.NewNew(v, in.NewDfltVal(allocated, src), src)}, nil, v)
		})
	case *ast.PPredConstructor: return d.predicateConstructorD(ctx, ti, e, src)
	case *ast.PUnpackSlice: return goE(e.Elem)
	default: panic(violationf("desugarer: %v is not supported", e))
	}
}

func (d *desugarer) sliceExpressionD(ctx *functionContext, ti info.TypeInfo, e *ast.PSliceExp, src sourceMeta) w[in.Expr] {
	return flatMap(d.exprD(ctx, ti, e.Base), func(base in.Expr) w[in.Expr] {
		ws := []w[in.ExprOpt]{d.sourceOptionalExpressionD(ctx, ti, e.Low), d.sourceOptionalExpressionD(ctx, ti, e.High), d.sourceOptionalExpressionD(ctx, ti, e.Cap)}
		return mapW(sequence(ws), func(bounds []in.ExprOpt) in.Expr {
			lo, hi, cap := bounds[0], bounds[1], bounds[2]
			t := d.underlyingType(base.GetTyp())
			switch t := t.(type) {
			case *in.SequenceT:
				switch {
				case !lo.Defined && !hi.Defined: return base
				case lo.Defined && !hi.Defined: return in.NewSequenceDrop(base, lo.Value, src)
				case !lo.Defined && hi.Defined: return in.NewSequenceTake(base, hi.Value, src)
				default: return in.NewSequenceTake(in.NewSequenceDrop(base, lo.Value, src), in.NewSub(hi.Value, lo.Value, src), src)
				}
			case *in.ArrayT, *in.SliceT:
			case *in.PointerT:
				if _, ok := t.T.(*in.ArrayT); !ok { panic(violationf("desugaring of slice expressions of base type %v is currently not supported", t)) }
			case *in.StringT:
				if cap.Defined { panic(violationf("expected dcap to be None when slicing strings, but got a capacity instead")) }
			default: panic(violationf("desugaring of slice expressions of base type %v is currently not supported", t))
			}
			l, h := lo.Value, hi.Value
			if !lo.Defined { l = in.NewIntLit(big.NewInt(0), util.UnboundedInteger, util.Decimal, src) }
			if !hi.Defined { h = in.NewLength(base, src) }
			return in.NewSlice(base, l, h, cap, t, src)
		})
	})
}

func (d *desugarer) makeExpressionD(ctx *functionContext, ti info.TypeInfo, e *ast.PMake, src sourceMeta) w[in.Expr] {
	resT := d.typeD(d.loweringSymbType(ti, e.Typ), theory.Exclusive, src)
	return flatMap(d.freshDeclaredExclusiveVar(resT, e, ti, src), func(target *in.LocalVar) w[in.Expr] {
		return flatMap(d.expressionListD(ctx, ti, e.Args.Values()), func(args []in.Expr) w[in.Expr] {
			arg := func(i int) in.ExprOpt {
				if i >= len(args) { return in.ExprOpt{} }
				return in.ExprOpt{Value: args[i], Defined: true}
			}
			elemD := func(t st.Type) in.Type { return d.typeD(t, theory.Make, src) }
			var stmt in.Stmt
			switch t := d.underlyingSourceType(d.loweringSymbType(ti, e.Typ)).(type) {
			case *st.SliceT, *st.GhostSliceT:
				stmt = in.NewMakeSlice(target, elemD(t).(*in.SliceT), args[0], arg(1), src)
			case *st.ChannelT:
				ch := elemD(t).(*in.ChannelT)
				isChannel := d.builtInMPredicateProxy(st.IsChannelMPredTag, ch, nil, src)
				bufferSize := d.builtInMethodProxy(st.BufferSizeMethodTag, ch, nil, src)
				stmt = in.NewMakeChannel(target, ch, arg(0), isChannel, bufferSize, src)
			case *st.MapT:
				stmt = in.NewMakeMap(target, elemD(t).(*in.MapT), arg(0), src)
			default: panic(violationf("This case should be unreachable, but got %v", t))
			}
			return write[in.Expr]([]in.Stmt{stmt}, nil, target)
		})
	})
}

func (d *desugarer) predicateConstructorD(ctx *functionContext, ti info.TypeInfo, e *ast.PPredConstructor, src sourceMeta) w[in.Expr] {
	base := e.Id
	var id *ast.PIdnUse
	switch b := base.(type) {
	case *ast.PFPredBase: id = b.Id
	case *ast.PDottedBase: id = b.GetID()
	default: panic(fmt.Sprintf("unexpected predicate constructor base %T", b))
	}
	construct := func(proxy in.PredicateProxy, typ *in.PredT, args []in.ExprOpt) in.Expr {
		return in.NewPredicateConstructor(proxy, typ, args, src)
	}
	getFPredProxy := func(args []in.ExprOpt) *in.FPredicateProxy {
		switch s := d.loweringRegular(ti, id).(type) {
		case *st.FPredicate: return d.fpredicateProxy(id, ti)
		case *st.BuiltInFPredicate:
			types := make([]in.Type, len(args))
			for i, arg := range args {
				if !arg.Defined { panic(violationf("unsupported predicate construction of a built-in predicate with partially applied arguments")) }
				types[i] = arg.Value.GetTyp()
			}
			return d.builtInFPredicateProxy(s.Tag().(st.BuiltInFPredicateTag), types, src)
		default: panic(violationf("This case should be unreachable, but got %v", s))
		}
	}
	getMPredProxy := func(recvT in.Type, argsT []in.Type) *in.MPredicateProxy {
		switch s := d.loweringRegular(ti, id).(type) {
		case st.MPredicate: return d.mpredicateUseProxyD(id, ti)
		case *st.BuiltInMPredicate: return d.builtInMPredicateProxy(s.Tag().(st.BuiltInMPredicateTag), recvT, argsT, src)
		default: panic(violationf("This case should be unreachable, but got %v", s))
		}
	}
	handleBase := func(f func(*in.PredT, []in.ExprOpt) w[in.Expr]) w[in.Expr] {
		ws := make([]w[in.ExprOpt], e.Args.Len())
		for i, arg := range e.Args.Values() { ws[i] = d.sourceOptionalExpressionD(ctx, ti, arg) }
		return flatMap(sequence(ws), func(args []in.ExprOpt) w[in.Expr] {
			var params []in.Type
			switch t := d.loweringMiscType(ti, base).(type) {
			case *st.FunctionT:
				if t.Result() != st.AssertionT { panic(violationf("This case should be unreachable, but got %v", t)) }
				for _, p := range t.Args() { params = append(params, d.typeD(p, theory.RValue, src)) }
			case *st.AbstractType:
				for _, arg := range args {
					if !arg.Defined { panic(violationf("non-applied arguments in abstract type")) }
					params = append(params, arg.Value.GetTyp())
				}
			default: panic(violationf("This case should be unreachable, but got %v", t))
			}
			converted := make([]in.ExprOpt, min(len(args), len(params)))
			for i := range converted {
				if arg := args[i]; arg.Defined {
					converted[i] = in.ExprOpt{Value: d.implicitConversion(arg.Value.GetTyp(), params[i], arg.Value), Defined: true}
				}
			}
			return f(in.NewPredT(params, theory.RValue), converted)
		})
	}
	functionPred := func(typ *in.PredT, args []in.ExprOpt) w[in.Expr] {
		return unit[in.Expr](construct(getFPredProxy(args), typ, args))
	}
	switch b := base.(type) {
	case *ast.PFPredBase:
		return handleBase(functionPred)
	case *ast.PDottedBase:
		p, _ := d.resolveLoweringPattern(ti, b.RecvWithId)
		switch p.(type) {
		case *ap.ReceivedPredicate:
			return handleBase(func(typ *in.PredT, args []in.ExprOpt) w[in.Expr] {
				return mapW(d.exprAndTypeAsExpr(ctx, ti, b.GetRecv()), func(recv in.Expr) in.Expr {
					rt := recv.GetTyp()
					proxy := getMPredProxy(rt, typ.Args)
					idT := in.NewPredT(append([]in.Type{rt}, typ.Args...), theory.RValue)
					return construct(proxy, idT, append([]in.ExprOpt{{Value: recv, Defined: true}}, args...))
				})
			})
		case *ap.Predicate:
			return handleBase(functionPred)
		case *ap.PredicateExpr:
			return handleBase(func(typ *in.PredT, args []in.ExprOpt) w[in.Expr] {
				return mapW(d.exprAndTypeAsExpr(ctx, ti, b.GetRecv()), func(recv in.Expr) in.Expr {
					proxy := getMPredProxy(recv.GetTyp(), typ.Args[1:])
					return construct(proxy, in.NewPredT(typ.Args, theory.RValue), args)
				})
			})
		default: panic(violationf("This case should be unreachable, but got %T", p))
		}
	default: panic(fmt.Sprintf("unexpected predicate constructor base %T", b))
	}
}

func (d *desugarer) invokeD(ctx *functionContext, ti info.TypeInfo, expr *ast.PInvoke) w[in.Expr] {
	src := d.meta(expr, ti)
	p, _ := d.resolveLoweringPattern(ti, expr)
	switch p := p.(type) {
	case ap.FunctionLikeCall:
		return d.functionLikeCallD(ctx, ti, p, expr, src)
	case *ap.Conversion:
		typ := d.loweringSymbType(ti, p.Typ)
		underlying := d.underlyingSourceType(typ)
		if d.loweringIsEffectfulConversion(ti, p) {
			t := d.typeD(underlying, theory.Exclusive, src)
			return flatMap(d.freshDeclaredExclusiveVar(t, expr, ti, src), func(v *in.LocalVar) w[in.Expr] {
				return flatMap(d.exprD(ctx, ti, p.Arg), func(arg in.Expr) w[in.Expr] {
					return write[in.Expr]([]in.Stmt{in.NewEffectfulConversion(v, t, arg, src)}, nil, v)
				})
			})
		}
		if iface, ok := underlying.(*st.InterfaceT); ok {
			return mapW(d.exprD(ctx, ti, p.Arg), func(e in.Expr) in.Expr {
				t := d.typeD(iface, e.GetTyp().GetAddressability(), src)
				return in.NewToInterface(e, t, e.GetInfo())
			})
		}
		t := d.typeD(typ, d.loweringAddressability(ti, expr), src)
		return mapW(d.exprD(ctx, ti, p.Arg), func(e in.Expr) in.Expr { return in.NewConversion(t, e, src) })
	case *ap.PredicateCall:
		panic(violationf("cannot desugar a predicate call (%v) to an expression", expr))
	default:
		panic(violationf("expected function call, predicate call, or conversion, but got %T", p))
	}
}

func (d *desugarer) applyMemberPathStepD(base in.Expr,step resolution.MemberPath,src sourceMeta)in.Expr{
    switch p:=step.(type){
    case *resolution.Underlying:
        return base
    case *resolution.Deref:
        return in.NewDeref(base,d.underlyingType(base.GetTyp()),src)
    case *resolution.Ref:
        return in.RefOf(base,src)
    case *resolution.Next:
        g:=p.Decl
        field:=d.embeddedDeclFromNodeD(g.Decl,theory.FieldLookup(base.GetTyp().GetAddressability()),g.Ghost(),contextInfo(g.Context()),src)
        return in.NewFieldRef(base,field,src)
    case *resolution.EmbeddedInterface:
        return base
    default:
        panic(fmt.Sprintf("unexpected member path step %T",p))
    }
}
func (d *desugarer) applyMemberPathD(base in.Expr,path []resolution.MemberPath,src sourceMeta)in.Expr{
    for _,step:=range path{base=d.applyMemberPathStepD(base,step,src)}
    return base
}
// The scoped lowering path never treats an arbitrary native path as the
// source Vector. Only the actual selected pattern constructor binds it.
func(d *desugarer)applyPatternMemberPathD(base in.Expr,p ap.Pattern,native []resolution.MemberPath,src sourceMeta)in.Expr{
    if d.scopedAttribution==nil{return d.applyMemberPathD(base,native,src)}
    path,known:=ap.SourcePatternMemberPath(p)
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual Desugar MemberPath Vector"})}
    result,known:=resolution.FoldSourceMemberPath(path,base,func(e in.Expr,step resolution.MemberPath)in.Expr{
        return d.applyMemberPathStepD(e,step,src)
    })
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual Desugar MemberPath foldLeft"})}
    return result
}

func (d *desugarer) exprAndTypeAsExpr(ctx *functionContext, ti info.TypeInfo, expr ast.PExpressionOrType) w[in.Expr] {
	src := d.meta(expr, ti)
	goT := func(t ast.PExpressionOrType) w[in.Expr] { return d.exprAndTypeAsExpr(ctx, ti, t) }
	switch t := expr.(type) {
	case *ast.PTypeExpr: return goT(t.Typ)
	case ast.PExpression: return d.exprD(ctx, ti, t)
	case *ast.PBoolType: return unit[in.Expr](in.NewBoolTExpr(src))
	case *ast.PStringType: return unit[in.Expr](in.NewStringTExpr(src))
	case ast.PIntegerType:
		return unit[in.Expr](in.NewIntTExpr(d.loweringSymbType(ti, t).(*st.IntT).Kind(), src))
	case *ast.PArrayType:
		return mapW(goT(t.Elem), func(elem in.Expr) in.Expr { return in.NewArrayTExpr(d.loweringEvalIntOrFail(ti, t.Len), elem, src) })
	case *ast.PSliceType:
		return mapW(goT(t.Elem), func(elem in.Expr) in.Expr { return in.NewSliceTExpr(elem, src) })
	case *ast.PSequenceType:
		return mapW(goT(t.Elem), func(elem in.Expr) in.Expr { return in.NewSequenceTExpr(elem, src) })
	case *ast.PSetType:
		return mapW(goT(t.Elem), func(elem in.Expr) in.Expr { return in.NewSetTExpr(elem, src) })
	case *ast.PMultisetType:
		return mapW(goT(t.Elem), func(elem in.Expr) in.Expr { return in.NewMultisetTExpr(elem, src) })
	case *ast.POptionType:
		return mapW(goT(t.Elem), func(elem in.Expr) in.Expr { return in.NewOptionTExpr(elem, src) })
	default:
		// Struct and interface type expressions are not supported upstream here.
		panic(violationf("encountered unsupported type expression: %v", t))
	}
}

func (d *desugarer) litD(ctx *functionContext, ti info.TypeInfo, lit ast.PLiteral) w[in.Expr] {
	src := d.meta(lit, ti)
    single:=func(value in.Expr)w[in.Expr]{
        if d.scopedAttribution!=nil{return util.SourceUnitWriter[in.Stmt,in.BlockDeclaration](ast.SourceCanonicalVector0Reference(),value)}
        return unit[in.Expr](value)
    }
	switch l := lit.(type) {
	case *ast.PIntLit: return single(in.NewIntLit(l.Lit, util.UnboundedInteger, l.Base, src))
	case *ast.PBoolLit: return single(in.NewBoolLit(l.Lit, src))
	case *ast.PStringLit: return single(in.NewStringLit(l.Lit, src))
	case *ast.PNilLit:
		t, ok := d.loweringNilType(ti, l)
		if !ok { t = st.NewActualPointerT(st.BooleanT) }
		return single(in.NewNilLit(d.typeD(t, theory.Literal, src), src))
	case *ast.PFunctionLit: return d.registerFunctionLit(ctx, ti, l)
	case *ast.PCompositeLit: return d.compositeLitD(ctx, ti, l)
	default: panic(fmt.Sprintf("unexpected literal %T", l))
	}
}

func (d *desugarer) functionLitD(ctx *functionContext, lit *ast.PFunctionLit) *in.FunctionLit {
	f := d.functionMemberOrLitD(lit.Decl, d.meta(lit, d.info), ctx)
	src := d.meta(lit, d.info)
	name := d.functionLitProxyD(lit, d.info)
    if d.scopedAttribution!=nil{
        args:=f.sourceArgs
        captured:=f.sourceCapturedAliases
        fields:=in.SourceImpureMemberFields{Args:args,Results:f.sourceResults,Pres:f.sourcePres,Posts:f.sourcePosts,Termination:f.sourceTermination,Annotations:f.sourceAnnotations,Body:f.sourceBody}
        return in.NewSourceImpureFunctionLit(name,captured,fields,src)
    }
	return in.NewFunctionLit(name, f.args, f.captured, f.results, f.pres, f.posts, f.terminationMeasures, f.backendAnnotations, f.body, src)
}

func (d *desugarer) pureFunctionLitD(ctx *functionContext, ti info.TypeInfo, lit *ast.PFunctionLit) *in.PureFunctionLit {
	f := d.pureFunctionMemberOrLitD(lit.Decl, d.meta(lit, ti), ctx, ti)
	name := d.functionLitProxyD(lit, ti)
    if f.source!=nil{return in.NewSourcePureFunctionLit(name,f.source.captured,f.source.memberFields(),d.meta(lit,ti))}
	return in.NewPureFunctionLit(name, f.args, f.captured, f.results, f.pres, f.posts, f.terminationMeasures, f.backendAnnotations, f.body, d.meta(lit, ti))
}

func (d *desugarer) capturedVarD(v ast.PIdnNode) (*in.ParameterIn, *in.LocalVar) {
	ti := d.info
	src := d.meta(v, ti)
	refAlias := d.nm.refAlias(d.idName(v, ti), d.loweringScope(ti, v), ti)
	// Actual and ghost source pointers share the same internal pointer representation.
	param := in.NewParameterIn(refAlias, d.typeD(st.NewActualPointerT(d.loweringIdType(ti, v)), theory.InParameter, src), src)
	local := in.NewLocalVar(d.nm.alias(refAlias, d.loweringScope(ti, v), ti), param.GetTyp(), src)
	return param, local
}

func (d *desugarer) compositeLitD(ctx *functionContext, ti info.TypeInfo, lit *ast.PCompositeLit) w[in.Expr] {
	switch t := lit.Typ.(type) {
	case *ast.PImplicitSizeArrayType:
		length := big.NewInt(int64(lit.Lit.Elems.Len()))
		elem := d.typeD(d.loweringSymbType(ti, t.Elem), theory.ArrayElement(theory.Literal), d.meta(lit, ti))
		return d.literalValD(ctx, ti, lit.Lit, in.NewArrayT(length, elem, theory.Literal))
	case ast.PType:
		return d.literalValD(ctx, ti, lit.Lit, d.typeD(d.loweringSymbType(ti, t), theory.Literal, d.meta(lit, ti)))
	default:
		panic(fmt.Sprintf("unexpected composite literal type %T", t))
	}
}

func (d *desugarer) underlyingSourceType(t st.Type) st.Type {
	if t, ok := t.(*st.DeclaredT); ok {
		var right ast.PType
		switch decl := t.Decl().(type) {
		case *ast.PTypeDef: right = decl.Right
		case *ast.PTypeAlias: right = decl.Right
		default: panic(fmt.Sprintf("unexpected declared type node %T", decl))
		}
		return d.underlyingSourceType(d.loweringSymbType(contextInfo(t.Context()), right))
	}
	return t
}

// compositeKind retains the input type for structs (which may be named), and
// the validated underlying variant for all literal constructor dispatches.
type compositeKind struct {
	typ in.Type
	underlying in.Type
}

func (d *desugarer) compositeTypeD(t in.Type) compositeKind {
	switch u := d.underlyingType(t).(type) {
	case *in.StructT, *in.ArrayT, *in.SliceT, *in.MultisetT, *in.SequenceT, *in.SetT, *in.MapT, *in.MathMapT, *in.AdtClauseT:
		return compositeKind{typ: t, underlying: u}
	default:
		panic(violationf("expected composite type but got %v", t))
	}
}

func (d *desugarer) underlyingType(typ in.Type) in.Type {
	if t, ok := typ.(*in.DefinedT); ok {
        if d.scopedAttribution!=nil{
            return d.underlyingType(d.scopedDefinedType(t))
        }
		base, present := d.definedTypes[definedTypeKey{name: t.Name, addr: t.GetAddressability()}]
		if !present { panic(fmt.Sprintf("missing translation of defined type %s (%v)", t.Name, t.GetAddressability())) }
		return d.underlyingType(base)
	}
	return typ
}

func (d *desugarer) isStructType(typ in.Type) bool {
	_, ok := d.structType(typ)
	return ok
}

func (d *desugarer) structType(typ in.Type) (*in.StructT, bool) {
	t, ok := d.underlyingType(typ).(*in.StructT)
	return t, ok
}

func (d *desugarer) interfaceType(typ in.Type) (*in.InterfaceT, bool) {
	t, ok := d.underlyingType(typ).(*in.InterfaceT)
	return t, ok
}

func (d *desugarer) compositeValD(ctx *functionContext, ti info.TypeInfo, expr ast.PCompositeVal, typ in.Type) w[in.Expr] {
	if !typ.GetAddressability().IsExclusive() { panic(violationf("Literals always have exclusive types, but got %v", typ)) }
	return mapW(d.compositeValueForType(ctx, ti, expr, typ), func(exp in.Expr) in.Expr {
		return d.implicitConversion(exp.GetTyp(), typ, exp)
	})
}

// The struct argument path has the same value expansion as compositeValD, but
// does not assert exclusivity for an expression-valued field.
func (d *desugarer) compositeValueForType(ctx *functionContext, ti info.TypeInfo, expr ast.PCompositeVal, typ in.Type) w[in.Expr] {
	switch e := expr.(type) {
	case *ast.PExpCompositeVal: return d.exprD(ctx, ti, e.Exp)
	case *ast.PLitCompositeVal: return d.literalValD(ctx, ti, e.Lit, typ)
	default: panic(fmt.Sprintf("unexpected composite value %T", e))
	}
}

// Source keyElementIndices(lit.elems).zip(elemsD).toMap.
func literalIndexMap(indices []*big.Int, vals []in.Expr) in.SourceIndexedExprMap {
    n:=min(len(indices),len(vals))
    bindings:=make([]in.SourceIndexedExprBinding,0,n)
    for i,k:=range indices[:n]{bindings=append(bindings,in.SourceIndexedExprBinding{Index:k,Value:vals[i]})}
    return in.NewSourceIndexedExprMap(bindings)
}

func (d *desugarer) literalValD(ctx *functionContext, ti info.TypeInfo, lit *ast.PLiteralValue, t in.Type) w[in.Expr] {
	if !t.GetAddressability().IsExclusive() { panic(violationf("Literals always have exclusive types, but got %v", t)) }
	src := d.meta(lit, ti)
	kind := d.compositeTypeD(t)
	signature := func(fields []*in.Field) []compositeField {
		out := make([]compositeField, len(fields))
		for i, f := range fields { out[i] = compositeField{d.nm.inverse(f.Name), f.Typ} }
		return out
	}
	elements := func(t in.Type) w[[]in.Expr] {
		ws := make([]w[in.Expr], lit.Elems.Len())
		for i, e := range lit.Elems.Values() { ws[i] = d.compositeValD(ctx, ti, e.Exp, t) }
		return sequence(ws)
	}
	switch t := kind.underlying.(type) {
	case *in.StructT:
        if d.scopedAttribution!=nil{
            signature:=d.sourceStructLiteralSignature(t.Fields)
            return mapW(d.sourceStructLitLikeArguments(ctx,ti,lit,signature),func(args sourceLiteralDVector[in.Expr])in.Expr{
                return in.NewSourceStructLit(kind.typ,args.source,src)
            })
        }
		return mapW(d.structLitLikeArguments(ctx, ti, lit, signature(t.Fields.Values())), func(args []in.Expr) in.Expr {
			return in.NewStructLit(kind.typ, args, src)
		})
	case *in.AdtClauseT:
        if d.scopedAttribution!=nil{
            fields,known:=t.SourceAdtClauseFields()
            if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual ADT literal fields Vector"})}
            signature:=d.sourceStructLiteralSignature(fields)
            proxy:=in.NewAdtClauseProxy(t.Name,t.AdtT.Name,src)
            return mapW(d.sourceStructLitLikeArguments(ctx,ti,lit,signature),func(args sourceLiteralDVector[in.Expr])in.Expr{
                return in.NewSourceAdtConstructorLit(t.AdtT.DefinedType(),proxy,args.source,src)
            })
        }
		fields := signature(t.Fields)
		proxy := in.NewAdtClauseProxy(t.Name, t.AdtT.Name, src)
		return mapW(d.structLitLikeArguments(ctx, ti, lit, fields), func(args []in.Expr) in.Expr {
			defined := in.NewDefinedT(t.AdtT.DefinedName, t.AdtT.GetAddressability())
			return in.NewAdtConstructorLit(defined, proxy, args, src)
		})
	case *in.ArrayT:
		if t.GetAddressability() != theory.Literal { panic(violationf("Literals have to be exclusive")) }
        if d.scopedAttribution!=nil{
            return mapW(d.sourceLiteralElementsD(ctx,ti,lit,t.Elems),func(vals sourceLiteralDVector[in.Expr])in.Expr{
                elems:=d.sourceLiteralIndexMap(ti,lit.Elems,vals)
                return in.NewArrayLit(t.Length,t.Elems,elems,src)
            })
        }
		return mapW(elements(t.Elems), func(vals []in.Expr) in.Expr {
			elems := literalIndexMap(d.loweringKeyElementIndices(ti,lit.Elems), vals)
			return in.NewArrayLit(t.Length, t.Elems, elems, src)
		})
	case *in.SliceT:
		if t.GetAddressability() != theory.Literal { panic(violationf("Literals have to be exclusive")) }
        if d.scopedAttribution!=nil{
            return flatMap(d.sourceLiteralElementsD(ctx,ti,lit,t.Elems.WithAddressability(theory.Exclusive)),func(vals sourceLiteralDVector[in.Expr])w[in.Expr]{
                return flatMap(d.freshDeclaredExclusiveVar(t,lit,ti,src),func(target *in.LocalVar)w[in.Expr]{
                    elems:=d.sourceLiteralIndexMap(ti,lit.Elems,vals)
                    stmt:=in.NewNewSliceLit(target,t.Elems,elems,src)
                    written:=util.SourceWriteWriterOne[in.Stmt,in.BlockDeclaration](ast.SourceCanonicalVector0Reference(),in.Stmt(stmt))
                    return mapW(written,func(struct{})in.Expr{return target})
                })
            })
        }
		return flatMap(elements(t.Elems.WithAddressability(theory.Exclusive)), func(vals []in.Expr) w[in.Expr] {
			return flatMap(d.freshDeclaredExclusiveVar(t, lit, ti, src), func(target *in.LocalVar) w[in.Expr] {
				elems := literalIndexMap(d.loweringKeyElementIndices(ti,lit.Elems), vals)
				stmt := in.NewNewSliceLit(target, t.Elems, elems, src)
				return write[in.Expr]([]in.Stmt{stmt}, nil, target)
			})
		})
	case *in.SequenceT:
        if d.scopedAttribution!=nil{
            return mapW(d.sourceLiteralElementsD(ctx,ti,lit,t.T),func(vals sourceLiteralDVector[in.Expr])in.Expr{
                entries:=d.sourceLiteralIndexMap(ti,lit.Elems,vals)
                var length *big.Int
                if entries.Len()==0{length=big.NewInt(0)}else{
                    length=new(big.Int).Add(entries.SourceMaxIndexValue(),big.NewInt(1))
                }
                return in.NewSequenceLit(length,t.T,entries,src)
            })
        }
		return mapW(elements(t.T), func(vals []in.Expr) in.Expr {
			entries := literalIndexMap(d.loweringKeyElementIndices(ti,lit.Elems), vals)
			var last *big.Int
			for _,entry := range entries.SourceEntries() {
				k:=entry.Index
				if last == nil || k.Cmp(last) > 0 { last = k }
			}
			length := new(big.Int)
			if last != nil { length.Add(last, big.NewInt(1)) }
			return in.NewSequenceLit(length, t.T, entries, src)
		})
	case *in.SetT:
        if d.scopedAttribution!=nil{
            return mapW(d.sourceLiteralElementsD(ctx,ti,lit,t.T),func(vals sourceLiteralDVector[in.Expr])in.Expr{
                return in.NewSourceSetLit(t.T,vals.source,src)
            })
        }
		return mapW(elements(t.T), func(vals []in.Expr) in.Expr { return in.NewSetLit(t.T, vals, src) })
	case *in.MultisetT:
        if d.scopedAttribution!=nil{
            return mapW(d.sourceLiteralElementsD(ctx,ti,lit,t.T),func(vals sourceLiteralDVector[in.Expr])in.Expr{
                return in.NewSourceMultisetLit(t.T,vals.source,src)
            })
        }
		return mapW(elements(t.T), func(vals []in.Expr) in.Expr { return in.NewMultisetLit(t.T, vals, src) })
	case *in.MapT:
        if d.scopedAttribution!=nil{
            return flatMap(d.sourceLiteralMapEntriesD(ctx,ti,lit,t.Keys,t.Values),func(entries sourceLiteralDVector[*literalMapEntry])w[in.Expr]{
                return flatMap(d.freshDeclaredExclusiveVar(t,lit,ti,src),func(target *in.LocalVar)w[in.Expr]{
                    stmt:=in.NewSourceNewMapLit(target,t.Keys,t.Values,entries.source,src)
                    written:=util.SourceWriteWriterOne[in.Stmt,in.BlockDeclaration](ast.SourceCanonicalVector0Reference(),in.Stmt(stmt))
                    return mapW(written,func(struct{})in.Expr{return target})
                })
            })
        }
		return flatMap(d.handleMapEntries(ctx, ti, lit, t.Keys, t.Values), func(entries []literalMapEntry) w[in.Expr] {
			return flatMap(d.freshDeclaredExclusiveVar(t, lit, ti, src), func(target *in.LocalVar) w[in.Expr] {
				stmt := in.NewNewMapLit(target, t.Keys, t.Values, entries, src)
				return write[in.Expr]([]in.Stmt{stmt}, nil, target)
			})
		})
	case *in.MathMapT:
        if d.scopedAttribution!=nil{
            return mapW(d.sourceLiteralMapEntriesD(ctx,ti,lit,t.Keys,t.Values),func(entries sourceLiteralDVector[*literalMapEntry])in.Expr{
                return in.NewSourceMathMapLit(t.Keys,t.Values,entries.source,src)
            })
        }
		return mapW(d.handleMapEntries(ctx, ti, lit, t.Keys, t.Values), func(entries []literalMapEntry) in.Expr {
			return in.NewMathMapLit(t.Keys, t.Values, entries, src)
		})
	default:
		panic(fmt.Sprintf("unexpected composite kind %T", t))
	}
}

type compositeField struct { name string; typ in.Type }

func (d *desugarer) structLitLikeArguments(ctx *functionContext, ti info.TypeInfo, lit *ast.PLiteralValue, signature []compositeField) w[[]in.Expr] {
	src := d.meta(lit, ti)
	convert := func(e ast.PCompositeVal, typ in.Type) w[in.Expr] {
		return mapW(d.compositeValueForType(ctx, ti, e, typ), func(v in.Expr) in.Expr {
			return d.implicitConversion(v.GetTyp(), typ, v)
		})
	}
	for _, e := range lit.Elems.Values() {
		if !e.Key.IsDefined() {
			ws := make([]w[in.Expr], min(len(signature), lit.Elems.Len()))
			for i := range ws { ws[i] = convert(lit.Elems.At(i).Exp, signature[i].typ) }
			return sequence(ws)
		}
	}
	types := make(map[string]in.Type, len(signature))
	for _, f := range signature { types[f.name] = f.typ }
	values := make(map[string]w[in.Expr], lit.Elems.Len())
	for _, e := range lit.Elems.Values() {
		key, ok := e.Key.Get().(*ast.PIdentifierKey)
		if !ok { panic(violationf("expected identifier as a key")) }
		name := key.Id.Name
		t, ok := types[name]
		if !ok { panic(fmt.Sprintf("unknown literal field %s", name)) }
		values[name] = convert(e.Exp, t)
	}
	ws := make([]w[in.Expr], len(signature))
	for i, f := range signature {
		if v, ok := values[f.name]; ok { ws[i] = v } else { ws[i] = unit[in.Expr](in.NewDfltVal(f.typ, src)) }
	}
	return sequence(ws)
}

// Alias the exact tuple layout used by the landed map literal constructors.
type literalMapEntry = struct { F0 in.Expr; F1 in.Expr }

func (d *desugarer) handleMapEntries(ctx *functionContext, ti info.TypeInfo, lit *ast.PLiteralValue, keys, values in.Type) w[[]literalMapEntry] {
	if !keys.GetAddressability().IsExclusive() { panic(violationf("Map literal keys always have exclusive types, but got %v", keys)) }
	if !values.GetAddressability().IsExclusive() { panic(violationf("Map literal values always have exclusive types, but got %v", values)) }
	ws := make([]w[literalMapEntry], lit.Elems.Len())
	for i, e := range lit.Elems.Values() {
		if !e.Key.IsDefined() { panic(violationf("unexpected pattern, missing key in map literal")) }
		var key w[in.Expr]
		switch k := e.Key.Get().(type) {
		case ast.PCompositeVal:
			key = d.compositeValD(ctx, ti, k, keys)
		case *ast.PIdentifierKey:
			switch s := d.loweringRegular(ti, k.Id).(type) {
			case st.Variable: key = unit[in.Expr](d.varD(ctx, ti, k.Id))
			case st.Constant: key = unit[in.Expr](d.globalConstD(s, d.meta(k, ti)))
			default: panic(violationf("unexpected key %v", k))
			}
		default: panic(fmt.Sprintf("unexpected map key %T", k))
		}
		ws[i] = flatMap(key, func(k in.Expr) w[literalMapEntry] {
			entryKey := d.implicitConversion(k.GetTyp(), keys, k)
			return mapW(d.compositeValD(ctx, ti, e.Exp, values), func(v in.Expr) literalMapEntry { return literalMapEntry{entryKey, v} })
		})
	}
	return sequence(ws)
}

// Desugar.scala:3362–3580 — type, deferred member, and implementation registration.

type implementationProofPredicateAliasKey struct {
	impl string
	itf string
	name string
}

type registrationState struct {
	types map[string]in.TopType
	definedTypes map[definedTypeKey]in.Type
	definedTypesSet map[definedTypeKey]struct{}
	definedFunctions map[string]in.FunctionLikeMember
	definedMethods map[string]in.MethodLikeMember
	definedMPredicates map[string]in.MPredicateLikeMember
	// definedMPredicateOrder is the insertion order of definedMPredicates; a name may repeat.
	definedMPredicateOrder []string
	definedFPredicates map[string]in.FPredicateLikeMember
	definedFuncLiterals map[string]in.FunctionLitLike
	registeredInterfaces map[string]struct{}
	registeredDomains map[string]struct{}
	registeredAdts map[string]struct{}
	additionalMembers []in.Member
	computationsBeforeFinalize []func()
    sourceAdditionalMembers *sourceAdditionalMemberList
    sourceFinalizingComputations *sourceFinalizingComputationList
	membersFinalized bool
	interfaceImplementationsCache map[string]interfaceImplementations
    scopedInterfaceImplementationsCache *scopedLoweredInterfaceMap
	implementationProofPredicateAliases map[implementationProofPredicateAliasKey]*in.FPredicateProxy
	sortedGlobalVariableDeclsCache map[*ast.PProgram][]*in.GlobalVarDecl
}

func newRegistrationState() registrationState {
	return registrationState{
		types: make(map[string]in.TopType),
		definedTypes: make(map[definedTypeKey]in.Type),
		definedTypesSet: make(map[definedTypeKey]struct{}),
		definedFunctions: make(map[string]in.FunctionLikeMember),
		definedMethods: make(map[string]in.MethodLikeMember),
		definedMPredicates: make(map[string]in.MPredicateLikeMember),
		definedFPredicates: make(map[string]in.FPredicateLikeMember),
		definedFuncLiterals: make(map[string]in.FunctionLitLike),
		registeredInterfaces: make(map[string]struct{}),
		registeredDomains: make(map[string]struct{}),
		registeredAdts: make(map[string]struct{}),
		implementationProofPredicateAliases: make(map[implementationProofPredicateAliasKey]*in.FPredicateProxy),
		sortedGlobalVariableDeclsCache: make(map[*ast.PProgram][]*in.GlobalVarDecl),
	}
}

func registerType[T interface { in.Type; in.TopType }](d *desugarer, t T) T {
    if d.scopedAttribution!=nil{
        d.registerScopedTopType(t)
        return t
    }
	// The key abbreviates structural equality, which excludes source metadata.
	base := fmt.Sprintf("%T:%s", t, t.String())
	key := base
	for i := 1; ; i++ {
		prior, exists := d.types[key]
		if !exists {
			d.types[key] = t
			return t
		}
		if sameType(prior.(in.Type), t) {
			return t
		}
		key = fmt.Sprintf("%s\x00%d", base, i)
	}
}

func (d *desugarer) registerDefinedType(t *st.DeclaredT, addr theory.Addressability, src sourceMeta) *in.DefinedT {
    if d.scopedAttribution!=nil{return d.registerScopedDefinedType(t,addr,src)}
	name := d.nm.declaredType(t)
	register := func(addr theory.Addressability) {
		k := definedTypeKey{name: name, addr: addr}
		if _, ok := d.definedTypesSet[k]; ok {
			return
		}
		// Mark before lowering the RHS: the declaration can be recursive.
		d.definedTypesSet[k] = struct{}{}
		var rhs ast.PType
		switch decl := t.Decl().(type) {
		case *ast.PTypeDef:
			rhs = decl.Right
		case *ast.PTypeAlias:
			rhs = decl.Right
		default:
			panic(fmt.Sprintf("unexpected type declaration %T", decl))
		}
		d.definedTypes[k] = d.typeD(d.loweringSymbType(contextInfo(t.Context()), rhs), theory.Underlying(addr), src)
	}
	register(addr)
	// underlyingType expects both variants to have been registered.
	register(!addr)
	return in.NewDefinedT(name, addr)
}

func (d *desugarer) registerInterface(t *st.InterfaceT, dT *in.InterfaceT) {
    var xInfo info.TypeInfo
    var itfT in.Type
    if d.scopedAttribution!=nil{
        names:=d.requireScopedRegisteredNames()
        if !d.scopedRegisterName(&names.interfaces,dT.Name,func()info.TypeInfo{return contextInfo(t.Context()).GetTypeInfo()}){return}
        itfT=dT.WithAddressability(theory.Exclusive)
        xInfo=contextInfo(t.Context()).GetTypeInfo()
    }else{
        xInfo=contextInfo(t.Context()).GetTypeInfo()
        if _,ok:=d.registeredInterfaces[dT.Name];ok||d.info!=xInfo{return}
        d.registeredInterfaces[dT.Name]=struct{}{}
        itfT=dT.WithAddressability(theory.Exclusive)
    }
	for _, p := range t.Decl().PredSpecs.Values() {
		src := d.meta(p, xInfo)
		proxy := d.mpredicateSigProxyD(p, xInfo)
		recv := d.implicitThisD(itfT, src)
        var mem *in.MPredicate
        if d.scopedAttribution!=nil{
            args:=d.sourceInParametersD(p.Args,xInfo).unzipped.parameters
            mem=in.NewSourceMPredicate(recv,proxy,in.SourcePredicateMemberFields{Args:args,Body:ast.NewSourceAstNone[in.Assertion]()},src)
        }else{
            _,args:=d.inParametersD(p.Args.Values(),xInfo)
            mem=in.NewMPredicate(recv,proxy,args,in.AssertionOpt{},src)
        }
        if d.scopedAttribution!=nil{
            d.scopedMembers.registerInterfacePredicate(d,proxy,mem)
        }else{
            d.definedMPredicates[proxy.UniqueName]=mem
            d.definedMPredicateOrder=append(d.definedMPredicateOrder,proxy.UniqueName)
            d.addMember(mem)
        }
	}
	for _, m := range t.Decl().MethSpecs.Values() {
		src := d.meta(m, xInfo)
		proxy := d.methodSigProxyD(m, xInfo)
		recv := d.implicitThisD(itfT, src)
		_, args := d.inParametersD(m.Args.Values(), xInfo)
		_, returns := d.outParametersD(m.Result.Outs.Values(), xInfo)
		specCtx := emptyFunctionContext().copyWith(dummyReturn(src))
		pres := d.specificationsD(specCtx, d.info, m.Spec.Pres())
		posts := d.specificationsD(specCtx, d.info, m.Spec.Posts())
		measures := make([]w[in.TerminationMeasure], m.Spec.TerminationMeasures.Len())
		for i, measure := range m.Spec.TerminationMeasures.Values() {
			measures[i] = d.terminationMeasureD(specCtx, d.info, true, measure)
		}
		terminationMeasures := resultOf(sequence(measures))
		annotations := d.desugarBackendAnnotations(m.Spec.BackendAnnotations.Values())
		var mem in.MethodMember
		if m.Spec.IsPure {
			mem = in.NewPureMethod(recv, proxy, args, returns, pres, posts,
				terminationMeasures, annotations, in.ExprOpt{}, m.Spec.IsOpaque, src)
		} else {
			mem = in.NewMethod(recv, proxy, args, returns, pres, posts,
				terminationMeasures, annotations, nil, src)
		}
        if d.scopedAttribution!=nil{
            d.scopedMembers.registerInterfaceMethod(d,proxy,mem)
        }else{
            d.definedMethods[proxy.UniqueName]=mem
            d.addMember(mem)
        }
	}
}

// Scala prepends both lists. Appending here and traversing backwards preserves
// their order, including the snapshot of the pending computations at finalization.
func (d *desugarer) addMember(m in.Member) {
    if d.scopedAttribution!=nil{
        d.sourceAdditionalMembers=&sourceAdditionalMemberList{head:m,tail:d.sourceAdditionalMembers}
        return
    }
	d.additionalMembers = append(d.additionalMembers, m)
}

func (d *desugarer) addFinalizingComputation(f func()) {
    if d.scopedAttribution!=nil{
        d.sourceFinalizingComputations=&sourceFinalizingComputationList{head:f,tail:d.sourceFinalizingComputations}
        return
    }
	d.computationsBeforeFinalize = append(d.computationsBeforeFinalize, f)
}

func (d *desugarer) finalizedMembers() []in.Member {
    if d.scopedAttribution!=nil{
        return sourceAdditionalMemberValues(d.sourceFinalizedMembers())
    }
	if d.membersFinalized {
		panic("additional members already finalized")
	}
	pending := d.computationsBeforeFinalize
	for i := len(pending) - 1; i >= 0; i-- {
		pending[i]()
	}
	d.membersFinalized = true
	result := make([]in.Member, len(d.additionalMembers))
	for i, m := range d.additionalMembers {
		result[len(result)-1-i] = m
	}
	return result
}

func (d *desugarer) registerDomain(t *st.DomainT, dT *in.DomainT) {
    if d.scopedAttribution!=nil{
        names:=d.requireScopedRegisteredNames()
        if !d.scopedRegisterName(&names.domains,dT.Name,func()info.TypeInfo{return contextInfo(t.Context()).GetTypeInfo()}){return}
    }else{
        if _,ok:=d.registeredDomains[dT.Name];ok||d.info!=contextInfo(t.Context()).GetTypeInfo(){return}
        d.registeredDomains[dT.Name]=struct{}{}
    }
	d.addFinalizingComputation(func() {
        if d.scopedAttribution!=nil{d.sourceRegisterDomainDefinition(t,dT);return}
		xInfo := contextInfo(t.Context()).GetTypeInfo()
		funcs := make([]*in.DomainFunc, t.Decl().Funcs.Len())
		for i, f := range t.Decl().Funcs.Values() {
			src := d.meta(f, xInfo)
			proxy := d.domainFunctionProxy(st.NewDomainFunction(f, t.Decl(), t.Context()))
			_, args := d.inParametersD(f.Args.Values(), xInfo)
			_, returns := d.outParametersD(f.Result.Outs.Values(), xInfo)
			funcs[i] = in.NewDomainFunc(proxy, args, returns[0], src)
		}
		axioms := make([]*in.DomainAxiom, t.Decl().Axioms.Len())
		for i, ax := range t.Decl().Axioms.Values() {
			src := d.meta(ax, xInfo)
			axioms[i] = in.NewDomainAxiom(d.pureExprD(emptyFunctionContext().copyWith(dummyReturn(src)), d.info, ax.Exp), src)
		}
		d.addMember(in.NewDomainDefinition(dT.Name, funcs, axioms, d.meta(t.Decl(), xInfo)))
	})
}

func (d *desugarer) registerImplementationProof(decl *ast.PImplementationProof) {
	ti := d.info
	src := d.meta(decl, ti)
	subT := d.loweringSymbType(ti, decl.SubT)
	dSubT := d.typeD(subT, theory.Exclusive, src)
	superT := d.loweringSymbType(ti, decl.SuperT)
	dSuperT, ok := d.interfaceType(d.typeD(superT, theory.Exclusive, src))
	if !ok {
		panic(rt.NewNoSuchElementException("None.get"))
	}
    if d.scopedAttribution!=nil{
        d.scopedMembers.registerImplementationProofAliases(d,decl,ti,dSubT,dSuperT)
    }else{
        for _,al:=range decl.Alias.Values(){
            pat,_:=d.resolveLoweringPattern(ti,al.Right)
            p,ok:=pat.(*ap.Predicate)
            if !ok{util.Violation("Right-hand side of an predicate assignment in an implementation proof must be a predicate")}
            key:=implementationProofPredicateAliasKey{dSubT.String(),dSuperT.String(),al.Left.Name}
            d.implementationProofPredicateAliases[key]=d.fpredicateProxyD(p.Symb.Decl,contextInfo(p.Symb.Context()).GetTypeInfo())
        }
    }
	for _, mp := range decl.MemberProofs.Values() {
		subSymb, _, ok := d.loweringGetMember(ti, subT, mp.Id.Name)
		if !ok {
			panic(rt.NewNoSuchElementException("None.get"))
		}
		subProxy := d.methodProxyFromSymb(rt.As[*st.MethodImpl](subSymb))
		superSymb, _, ok := d.loweringGetMember(ti, superT, mp.Id.Name)
		if !ok {
			panic(rt.NewNoSuchElementException("None.get"))
		}
		superProxy := d.methodProxyFromSymb(rt.As[*st.MethodSpec](superSymb))
		src := d.meta(mp, ti)
		recv, _ := d.inParameterD(mp.Receiver, 0, ti)
		_, args := d.inParametersD(mp.Args.Values(), ti)
		_, returns := d.outParametersD(mp.Result.Outs.Values(), ti)
		ctx := emptyFunctionContext().copyWith(dummyReturn(src))
		if mp.IsPure {
			var body in.ExprOpt
			if mp.Body.IsDefined() {
				stmts := mp.Body.Get().Second().NonEmptyStmts().Values()
				if len(stmts) != 1 {
					util.Violation(fmt.Sprintf("unexpected pure function body: %v", stmts))
				}
				ret, ok := stmts[0].(*ast.PReturn)
				if !ok || ret.Exps.Len() != 1 {
					util.Violation(fmt.Sprintf("unexpected pure function body: %v", stmts))
				}
				body = in.ExprOpt{Value: d.pureExprD(ctx, ti, ret.Exps.Values()[0]), Defined: true}
			}
			d.addMember(in.NewPureMethodSubtypeProof(subProxy, dSuperT, superProxy, recv, args, returns, body, src))
		} else {
			var body *in.Block
			if mp.Body.IsDefined() {
				body = rt.As[*in.Block](d.blockD(ctx, ti, mp.Body.Get().Second()))
			}
			d.addMember(in.NewMethodSubtypeProof(subProxy, dSuperT, superProxy, recv, args, returns, body, src))
		}
	}
}

func (d *desugarer) interfaceImplementations() map[string]interfaceImplementations {
    if d.scopedAttribution!=nil {
        // The actual typed source map and internal SortedSet conversion
        // are a separate lowering prerequisite. Never silently read the
        // ordinary TypeInfo/printed-key Go map in selected scoped mode.
        panic(scopedLoweringAttributionUnavailable{stage:"source interface implementation lookup table"})
    }
	if d.interfaceImplementationsCache != nil {
		return d.interfaceImplementationsCache
	}
	out := make(map[string]interfaceImplementations)
	src := reporting.ParserUnsourcedSingleton
	for itfT, implTs := range d.info.InterfaceImplementations() {
		itf, ok := d.interfaceType(d.typeD(itfT, theory.Exclusive, src))
		if !ok {
			panic("implementation table key is not an interface")
		}
		impls := make([]in.Type, 0, len(implTs))
		for impl := range implTs {
			impls = append(impls, d.typeD(impl, theory.Exclusive, src))
		}
		out[itf.String()] = interfaceImplementations{itf: itf, types: sortedTypes(impls)}
	}
	d.interfaceImplementationsCache = out
	return out
}

func (d *desugarer) missingImplProofs() []in.Member {
    if d.scopedAttribution!=nil{return d.sourceMissingImplProofs().Values()}
	var out []in.Member
	for _, missing := range d.loweringMissingImplProofs(d.info) {
		implSymb, itfSymb := missing.Impl, missing.Spec
		subProxy := d.methodProxyFromSymb(implSymb)
		superT, ok := d.interfaceType(d.typeD(missing.Itf, theory.Exclusive, reporting.ParserUnsourcedSingleton))
		if !ok {
			panic(rt.NewNoSuchElementException("None.get"))
		}
		superProxy := d.methodProxyFromSymb(itfSymb)
		recv, _ := d.receiverD(implSymb.Decl.Receiver, contextInfo(implSymb.Context()).GetTypeInfo())
		// Source zipWithIndex.map resolves the actual implementation owner
		// inside each parameter conversion, not before any proxy lowering.
		argDecls := implSymb.Args()
		args := make([]*in.ParameterIn, 0, len(argDecls))
		for idx, arg := range argDecls {
			param, _ := d.inParameterD(arg, idx, contextInfo(implSymb.Context()).GetTypeInfo())
			args = append(args, param)
		}
		resultDecls := implSymb.Result().Outs.Values()
		results := make([]*in.ParameterOut, 0, len(resultDecls))
		for idx, result := range resultDecls {
			param, _ := d.outParameterD(result, idx, contextInfo(implSymb.Context()).GetTypeInfo())
			results = append(results, param)
		}
		src := d.meta(implSymb.Decl, contextInfo(implSymb.Context()).GetTypeInfo()).CreateAnnotatedInfo(
			reporting.AutoImplProofAnnotation{SubT: fmt.Sprint(missing.Typ), SuperT: missing.Itf.String()})
		if itfSymb.IsPure() {
			out = append(out, in.NewPureMethodSubtypeProof(subProxy, superT, superProxy, recv, args, results, in.ExprOpt{}, src))
		} else {
			out = append(out, in.NewMethodSubtypeProof(subProxy, superT, superProxy, recv, args, results, nil, src))
		}
	}
	return out
}

// Desugar.scala:3590–3904 — package/file initialization proof obligations.

func (d *desugarer) generatePkgInitProofObligations(pkgUnderVerification *ast.PPackage, initSpecs *packageInitSpecCollector) {
	// The source Vector flatMap/filter/map phases finish before translating
	// any assertion, and the translations all finish before addMember.
	var duplicable []ast.PExpression
	for _, p := range pkgUnderVerification.Programs.Values() {
		for _, inv := range p.PkgInvariants.Values() {
			if inv.Duplicable {
				duplicable = append(duplicable, inv.Inv)
			}
		}
	}
	dupTranslations := make([]*in.Function, 0, len(duplicable))
	for _, inv := range duplicable {
		dupTranslations = append(dupTranslations, d.genCheckAssertionIsDup(inv))
	}
	for _, f := range dupTranslations {
		d.addMember(f)
	}
	// Likewise, source fileInitTranslations is a strict Vector.map before
	// the following foreach; nested lowering may itself add members.
	fileInitTranslations := make([]*in.Function, 0, pkgUnderVerification.Programs.Len())
	for _, p := range pkgUnderVerification.Programs.Values() {
		fileInitTranslations = append(fileInitTranslations, d.checkProgramInitContract(p))
	}
	for _, f := range fileInitTranslations {
		d.addMember(f)
	}
    addImportObligation:=func(pkg *ast.PPackage,resources []in.Assertion){
        src:=d.meta(pkgUnderVerification,d.info).CreateAnnotatedInfo(reporting.ImportPreNotEstablished{})
        if f:=d.checkPkgImportObligations(pkgUnderVerification,pkg,resources,initSpecs,src);f!=nil{
            d.addMember(f)
        }
    }
    if d.scopedAttribution!=nil {
        grouped,ok:=d.scopedInitSpecs.getImportsFromPkgUnderVerification()
        if !ok {panic(scopedLoweringAttributionUnavailable{stage:"package import source groupMap"})}
        if !grouped.Each(func(entry scalachamp.MapEntry[*ast.PPackage,[]in.Assertion])bool{
            addImportObligation(entry.Key,entry.Value);return true
        }){panic(scopedLoweringAttributionUnavailable{stage:"package import obligations source order"})}
    }else{
        for pkg,resources:=range initSpecs.getImportsFromPkgUnderVerification(){addImportObligation(pkg,resources)}
    }
	if f := d.generateMainFuncProofObligation(pkgUnderVerification, initSpecs); f != nil {
		d.addMember(f)
	}
}

func (d *desugarer) genCheckAssertionIsDup(e ast.PExpression) *in.Function {
	src := d.meta(e, d.info)
	assertion := d.specificationD(emptyFunctionContext(), d.info, e)
	proxy := in.NewFunctionProxy(d.nm.dupPkgInv(), src)
	return in.NewFunction(proxy, nil, nil, []in.Assertion{assertion}, []in.Assertion{assertion, assertion},
		nil, nil, in.NewMethodBody(nil, in.NewMethodBodySeqn(nil, src), nil, src), src)
}

func (d *desugarer) sortedGlobalVariableDecls(p *ast.PProgram) []*in.GlobalVarDecl {
	if decls, ok := d.sortedGlobalVariableDeclsCache[p]; ok {
		return decls
	}
	// Reuse the lowered declarations so wildcard identifiers are generated only once.
    var decls []*ast.PVarDecl
    if a:=d.scopedAttribution;a!=nil {
        var ok bool
        decls,ok=a.owner(d.info).ScopedDesugarGlobalDeclsSortedByDepsIn(a.scope,p)
        if !ok {panic(scopedLoweringAttributionUnavailable{stage:"global variable declaration dependency order"})}
    } else {
        decls=d.info.GlobalVarDeclsSortedByDeps()(p)
    }
	out := make([]*in.GlobalVarDecl, len(decls))
	for i, decl := range decls {
		out[i] = d.globalVarDeclD(decl)
	}
	d.sortedGlobalVariableDeclsCache[p] = out
	return out
}

func (d *desugarer) registerPkgInitData(pkg *ast.PPackage, initSpecs *packageInitSpecCollector, isImportedPkg bool) {
	// Source: programs.map(sortedGlobalVariableDecls).flatten, then foreach.
	globalDeclsByProgram := make([][]*in.GlobalVarDecl, 0, pkg.Programs.Len())
	for _, p := range pkg.Programs.Values() {
		globalDeclsByProgram = append(globalDeclsByProgram, d.sortedGlobalVariableDecls(p))
	}
	var globalDecls []*in.GlobalVarDecl
	for _, decls := range globalDeclsByProgram {
		globalDecls = append(globalDecls, decls...)
	}
	for _, decl := range globalDecls {
		d.addMember(decl)
	}
	if !isImportedPkg {
        if a:=d.scopedAttribution;a!=nil {
            owner:=a.owner(d.info)
            for _,imp:=range pkg.Imports().Values(){
                target,ok:=d.scopedInitSpecs.prepareImportPreconditionTarget(a.scope,owner,imp)
                if !ok {panic(scopedLoweringAttributionUnavailable{stage:"package import precondition target"})}
                pres:=d.specificationsD(emptyFunctionContext(),d.info,imp.ImportPres().Values())
                if !d.scopedInitSpecs.registerImportPresFromPkgUnderVerification(target,pres){
                    panic(scopedLoweringAttributionUnavailable{stage:"package import precondition registration"})
                }
            }
        }else{
            deps := d.info.DependentTypeInfo()
            for _, imp := range pkg.Imports().Values() {
                tI := deps[frontend.RegularImport{ImportPath: imp.ImportPath()}]
                importedPkg := tI.GetTypeInfo().Tree().OriginalRoot().(*ast.PPackage)
                pres := d.specificationsD(emptyFunctionContext(), d.info, imp.ImportPres().Values())
                initSpecs.registerImportPresFromPkgUnderVerification(importedPkg, pres)
            }
        }
	}
	ctx := emptyFunctionContext()
	var pkgInvs []*ast.PPkgInvariant
	for _, p := range pkg.Programs.Values() {
		pkgInvs = append(pkgInvs, p.PkgInvariants.Values()...)
	}
	invs := make([]pkgInvariant, 0, len(pkgInvs))
	for _, inv := range pkgInvs {
		invs = append(invs, pkgInvariant{assertion: d.specificationD(ctx, d.info, inv.Inv), duplicable: inv.Duplicable})
	}
    if a:=d.scopedAttribution;a!=nil {
        if !d.scopedInitSpecs.registerPkgInvariants(a.scope,a.owner(d.info),pkg,invs){
            panic(scopedLoweringAttributionUnavailable{stage:"package source invariant registration"})
        }
    }else{initSpecs.registerPkgInvariants(pkg,invs)}
	fullPathOfPkg := pkg.Info.UniquePath
	// Source flatMap of the friend clauses, then strict map of every path
	// and assertion, before the foreach that registers their resources.
	var friends []*ast.PFriendPkgDecl
	for _, p := range pkg.Programs.Values() {
		friends = append(friends, p.Friends.Values()...)
	}
    if a:=d.scopedAttribution;a!=nil {
        // Source maps Path.resolve.normalize and each assertion before
        // foreach calls Path.toString and registers. Preserve the Path
        // carrier through that phase, not a pre-stringified tuple.
        type scopedFriendResource struct{path *rt.Path; assertion in.Assertion}
        resources:=make([]scopedFriendResource,0,len(friends))
        for _,friend:=range friends {
            path,ok:=scopedFriendPath(fullPathOfPkg,friend.Path)
            if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source friend path provider"})}
            assertion:=d.specificationD(emptyFunctionContext(),d.info,friend.Assertion)
            resources=append(resources,scopedFriendResource{path,assertion})
        }
        owner:=a.owner(d.info)
        for _,resource:=range resources{
            if !d.scopedInitSpecs.registerResourcesForFriends(a.scope,owner,pkg,resource.path.String(),resource.assertion){
                panic(scopedLoweringAttributionUnavailable{stage:"source friend resource registration"})
            }
        }
        return
    }
	friendResources := make([]friendClause, 0, len(friends))
	for _, friend := range friends {
		path := friend.Path
		if !filepath.IsAbs(path) {
			path = filepath.Join(fullPathOfPkg, path)
		}
		path = filepath.Clean(path)
		if path == "." {
			path = "" // Paths.get(...).normalize() renders an empty relative path as "".
		}
		assertion := d.specificationD(emptyFunctionContext(), d.info, friend.Assertion)
		friendResources = append(friendResources, friendClause{src: pkg, path: path, assertion: assertion})
	}
	for _, resource := range friendResources {
		initSpecs.registerResourcesForFriends(resource.src, resource.path, resource.assertion)
	}
}

func (d *desugarer) checkPkgImportObligations(pkgUnderVerification, importedPackage *ast.PPackage,
	importPresOfImportedPackage []in.Assertion, initSpecs *packageInitSpecCollector, src sourceMeta) *in.Function {
	var pres []in.Assertion
    if d.scopedAttribution!=nil {
        friends,ok:=d.scopedInitSpecs.getFriendResourcesFromSrc(importedPackage)
        if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source friend resources from import"})}
        for _,friend:=range friends{
            if friend.path==pkgUnderVerification.Info.UniquePath{pres=append(pres,friend.assertion)}
        }
    }else{
        for _,friend:=range initSpecs.getFriendResourcesFromSrc(importedPackage){
            if friend.path==pkgUnderVerification.Info.UniquePath{pres=append(pres,friend.assertion)}
        }
    }
	if len(pres) == 0 && len(importPresOfImportedPackage) == 0 {
		return nil
	}
	// A precondition-only obligation still checks its well-formedness.
    if a:=d.scopedAttribution;a!=nil {
        // Source evaluates the measure, then FunctionProxy's name, then
        // posts.map(_.withInfo(src)), before constructing the Function.
        measure:=in.NewNonItfTupleTerminationMeasure(nil,in.ExprOpt{},src)
        name,ok:=d.nm.scopedPackageImports(a.scope,a.generation,a.owner(d.info),d.scopedInitSpecs,importedPackage)
        if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source package import name"})}
        proxy:=in.NewFunctionProxy(name,src)
        posts:=make([]in.Assertion,len(importPresOfImportedPackage))
        for i,post:=range importPresOfImportedPackage{
            posts[i]=in.WithInfo(post,src).(in.Assertion)
        }
        return in.NewFunction(proxy,nil,nil,pres,posts,[]in.TerminationMeasure{measure},nil,
            in.NewMethodBody(nil,in.NewMethodBodySeqn(nil,src),nil,src),src)
    }
	posts := make([]in.Assertion, len(importPresOfImportedPackage))
	for i, a := range importPresOfImportedPackage {
		posts[i] = in.WithInfo(a, src).(in.Assertion)
	}
	measure := in.NewNonItfTupleTerminationMeasure(nil, in.ExprOpt{}, src)
	return in.NewFunction(in.NewFunctionProxy(d.nm.packageImports(importedPackage, d.info), src), nil, nil,
		pres, posts, []in.TerminationMeasure{measure}, nil,
		in.NewMethodBody(nil, in.NewMethodBodySeqn(nil, src), nil, src), src)
}

func (d *desugarer) generateMainFuncProofObligation(pkgUnderVerification *ast.PPackage, initSpecs *packageInitSpecCollector) *in.Function {
	if pkgUnderVerification.PackageClause.ID.Name != "main" {
		return nil
	}
	for _, decl := range pkgUnderVerification.Declarations().Values() {
		mainFunc, ok := decl.(*ast.PFunctionDecl)
		if !ok || mainFunc.Id.Name != util.MainFuncName {
			continue
		}
		src := d.meta(mainFunc, d.info)
		var mainPkgInitPosts []in.Assertion
        if d.scopedAttribution!=nil {
            var ok bool
            mainPkgInitPosts,ok=d.scopedInitSpecs.allNonDupPkgInvariants()
            if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source main package init invariant order"})}
        }else{
            for _,invs:=range initSpecs.getNonDupPkgInvariants(){mainPkgInitPosts=append(mainPkgInitPosts,invs...)}
        }
		mainFuncPreD := d.specificationsD(emptyFunctionContext(), d.info, mainFunc.Spec.Pres())
		for i, a := range mainFuncPreD {
			annotated := a.GetInfo().(*reporting.ParserSingle).CreateAnnotatedInfo(reporting.MainPreNotEstablished{})
			mainFuncPreD[i] = in.WithInfo(a, annotated).(in.Assertion)
		}
		proxy := in.NewFunctionProxy(d.loweringMainFuncProofObligation(d.info), src)
		return in.NewFunction(proxy, nil, nil, mainPkgInitPosts, mainFuncPreD, nil, nil,
			in.NewMethodBody(nil, in.NewMethodBodySeqn(nil, src), nil, src), src)
	}
	return nil
}

func (d *desugarer) checkProgramInitContract(p *ast.PProgram) *in.Function {
	sortedGlobs := d.sortedGlobalVariableDecls(p)
	// Errors in the initializer are reported at the file's package clause.
	src := d.meta(p.PackageClause, d.info)
	proxy := in.NewFunctionProxy(d.loweringProgramInit(p, d.info), src)
	var importPres []ast.PExpression
	for _, imp := range p.Imports.Values() {
		importPres = append(importPres, imp.ImportPres().Values()...)
	}
	progPres := d.specificationsD(emptyFunctionContext(), d.info, importPres)
	pkgInvariants := make([]in.Assertion, p.PkgInvariants.Len())
	for i, inv := range p.PkgInvariants.Values() {
		pkgInvariants[i] = d.specificationD(emptyFunctionContext(), d.info, inv.Inv)
	}
	resourcesForFriends := make([]in.Assertion, p.Friends.Len())
	for i, friend := range p.Friends.Values() {
		resourcesForFriends[i] = d.specificationD(emptyFunctionContext(), d.info, friend.Assertion)
	}
    var importedInvariants []in.Assertion
    if a:=d.scopedAttribution;a!=nil {
        var ok bool
        importedInvariants,ok=d.scopedInitSpecs.importedNonDupPkgInvariants(a.scope,a.owner(d.info))
        if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source imported invariant map filter"})}
    }else{
        directlyImported:=make(map[*ast.PPackage]struct{})
        for _,tI:=range d.info.DependentTypeInfo(){
            directlyImported[tI.GetTypeInfo().Tree().Root().(*ast.PPackage)]=struct{}{}
        }
        for pkg,invs:=range d.initSpecs.getNonDupPkgInvariants(){
            if _,ok:=directlyImported[pkg];ok{importedInvariants=append(importedInvariants,invs...)}
        }
    }
	var initBlocks []*ast.PFunctionDecl
	needsOpenInvs := false
	for _, decl := range p.Declarations.Values() {
		if f, ok := decl.(*ast.PFunctionDecl); ok && f.Id.Name == util.InitFuncName {
			initBlocks = append(initBlocks, f)
			needsOpenInvs = needsOpenInvs || d.containsCriticalRegion(f)
		}
	}
	var decls []in.BlockDeclaration
	if needsOpenInvs {
		decls = []in.BlockDeclaration{d.openInvsVar()}
	}
	pres := append(progPres, importedInvariants...)
	posts := append(append(append([]in.Assertion(nil), importedInvariants...), pkgInvariants...), resourcesForFriends...)
	measure := in.NewNonItfTupleTerminationMeasure(nil, in.ExprOpt{}, src)
	var stmts []in.Stmt
	// Only shared globals declared in this file are initialized here.
	for _, glob := range sortedGlobs {
		for _, v := range glob.Left {
			if v.Typ.GetAddressability().IsShared() {
				stmts = append(stmts, in.NewInitialization(v, v.GetInfo()))
			}
		}
	}
	for _, glob := range sortedGlobs {
		stmts = append(stmts, glob.DeclStmts...)
	}
	// Exhale and re-inhale imported invariants after the declaration operations.
	for _, inv := range importedInvariants {
		stmts = append(stmts, in.NewExhale(inv, src))
	}
	for _, inv := range importedInvariants {
		stmts = append(stmts, in.NewInhale(inv, src))
	}
	if len(initBlocks) > 1 {
		util.Violation("at most one init block is supported right now")
	}
	for _, block := range initBlocks {
		if block.Body.IsDefined() {
			stmts = append(stmts, d.blockD(emptyFunctionContext(), d.info, block.Body.Get().Second()))
		}
	}
	body := in.NewMethodBody(decls, in.NewMethodBodySeqn(stmts, src), nil, src)
	return in.NewFunction(proxy, nil, nil, pres, posts, []in.TerminationMeasure{measure}, nil, body, src)
}

// Desugar.scala:3906–3970 — callable and predicate member registration.

func (d *desugarer) registerMethod(decl *ast.PMethodDecl) in.MethodMember {
    if d.scopedAttribution!=nil{return d.scopedMembers.registerMethod(d,decl)}
	method := d.methodD(decl)
	proxy := d.methodProxyD(decl, d.info)
	d.definedMethods[proxy.UniqueName] = method
	return method
}

func (d *desugarer) registerFunction(decl *ast.PFunctionDecl) in.FunctionMember {
    if d.scopedAttribution!=nil{
        member:=d.scopedMembers.registerFunction(d,decl)
        if member.IsEmpty(){return nil}
        return member.Get()
    }
	if decl.Id.Name == util.InitFuncName {
		return nil // init functions are inlined in the file obligation, not callable.
	}
	fn := d.functionD(decl)
	proxy := d.functionProxyD(decl, d.info)
	d.definedFunctions[proxy.Name] = fn
	return fn
}

func (d *desugarer) registerClosureSpec(decl *ast.PClosureSpecDecl) in.FunctionMember {
    if d.scopedAttribution!=nil{return d.scopedMembers.registerClosureSpec(d,decl)}
	proxy := in.NewFunctionProxy(d.idName(decl.Id, d.info), d.meta(decl, d.info))
	fsrc := d.meta(decl, d.info)
	ctx := emptyFunctionContext().copyWith(dummyReturn(fsrc))
	var spec in.FunctionMember
	if decl.Spec.IsPure {
		f := d.pureFunctionMemberOrLitD(decl, fsrc, ctx, d.info)
		spec = in.NewPureFunction(proxy, f.args, f.results, f.pres, f.posts, f.terminationMeasures,
			f.backendAnnotations, in.ExprOpt{}, false, fsrc)
	} else {
		f := d.functionMemberOrLitD(decl, fsrc, ctx)
		spec = in.NewFunction(proxy, f.args, f.results, f.pres, f.posts, f.terminationMeasures,
			f.backendAnnotations, nil, fsrc)
	}
	d.definedFunctions[proxy.Name] = spec
	return spec
}

func (d *desugarer) registerMPredicate(decl *ast.PMPredicateDecl) *in.MPredicate {
    if d.scopedAttribution!=nil{return d.scopedMembers.registerMPredicate(d,decl)}
	proxy := d.mpredicateProxyD(decl, d.info)
	mp := d.mpredicateD(decl)
	d.definedMPredicates[proxy.UniqueName] = mp
	d.definedMPredicateOrder = append(d.definedMPredicateOrder, proxy.UniqueName)
	return mp
}

func (d *desugarer) registerFPredicate(decl *ast.PFPredicateDecl) *in.FPredicate {
    if d.scopedAttribution!=nil{return d.scopedMembers.registerFPredicate(d,decl)}
	proxy := d.fpredicateProxyD(decl, d.info)
	fp := d.fpredicateD(decl)
	d.definedFPredicates[proxy.Name] = fp
	return fp
}

func (d *desugarer) registerFunctionLit(ctx *functionContext, ti info.TypeInfo, lit *ast.PFunctionLit) w[in.Expr] {
    if d.scopedAttribution!=nil{return d.scopedMembers.registerFunctionLit(d,ctx,ti,lit)}
	if lit.Decl.Spec.IsPure {
		f := d.pureFunctionLitD(ctx, ti, lit)
		d.definedFuncLiterals[f.Name.Name] = f
		return unit[in.Expr](f)
	}
	f := d.functionLitD(ctx, lit)
	d.definedFuncLiterals[f.Name.Name] = f
	return unit[in.Expr](f)
}

// Desugar.scala:3972–4088 — ADT registration and type lowering.

func (d *desugarer) fieldDeclAdtD(name string, typ st.Type, _ info.ExternalTypeInfo, adt *st.AdtT, src sourceMeta) *in.Field {
	fieldName := d.nm.adtField(name, adt.Decl())
	return in.NewField(fieldName, d.typeD(typ, theory.MathDataStructureElement, src), true, src)
}

func (d *desugarer) registerAdt(t *st.AdtT, aT *in.AdtT) {
    if d.scopedAttribution!=nil{
        names:=d.requireScopedRegisteredNames()
        if !d.scopedRegisterName(&names.adts,aT.Name,func()info.TypeInfo{return contextInfo(t.Context()).GetTypeInfo()}){return}
    }else{
        if _,ok:=d.registeredAdts[aT.Name];ok||d.info!=contextInfo(t.Context()).GetTypeInfo(){return}
        d.registeredAdts[aT.Name]=struct{}{}
    }
	d.addFinalizingComputation(func() {
        if d.scopedAttribution!=nil{
            xInfo:=contextInfo(t.Context()).GetTypeInfo()
            adtDecl:=t.AdtDecl()
            decls:=adtDecl.Clauses
            types,known:=t.ScopedSourceAdtClausesVector()
            if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual ADT registration clause Vector"})}
            type clausePair struct{decl *ast.PAdtClause;typ *st.AdtClauseT}
            pairs:=make([]*clausePair,min(decls.Len(),types.Len()))
            for i:=range pairs{pairs[i]=&clausePair{decls.At(i),types.At(i)}}
            zipped:=sourceLiteralDVectorFromMap(pairs)
            clauses:=make([]*in.AdtClause,len(pairs))
            for i,pair:=range zipped.values(){
                src:=d.meta(pair.decl,xInfo)
                proxy:=d.adtClauseProxy(aT.Name,pair.decl,xInfo)
                v,known:=pair.typ.ScopedSourceAdtFieldsVector()
                if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual ADT registration field Vector"})}
                var fields []*in.Field
                if !v.Each(func(name string,typ st.Type)bool{
                    fields=append(fields,d.fieldDeclAdtD(name,typ,contextInfo(t.Context()),t,src))
                    return true
                }){panic(scopedLoweringAttributionUnavailable{stage:"actual ADT registration field map"})}
                clauses[i]=in.NewSourceAdtClause(proxy,in.NewSourceStructFieldsVectorFromMappedResult(fields),src)
            }
            completed:=in.NewSourceAdtDefinitionClausesFromMap(clauses)
            d.addMember(in.NewSourceAdtDefinition(aT.Name,completed,d.meta(t.Decl(),xInfo)))
            return
        }
		ctx := contextInfo(t.Context())
		xInfo := ctx.GetTypeInfo()
		decls, types := t.AdtDecl().Clauses.Values(), t.Clauses()
		count := min(len(decls), len(types)) // Scala zip stops at the shorter operand.
		clauses := make([]*in.AdtClause, count)
		for i := 0; i < count; i++ {
			decl := decls[i]
			src := d.meta(decl, xInfo)
			proxy := d.adtClauseProxy(aT.Name, decl, xInfo)
			entries := types[i].Fields()
			fields := make([]*in.Field, len(entries))
			for j, f := range entries {
				fields[j] = d.fieldDeclAdtD(f.Name, f.Type, ctx, t, src)
			}
			clauses[i] = in.NewAdtClause(proxy, fields, src)
		}
		d.addMember(in.NewAdtDefinition(aT.Name, clauses, d.meta(t.Decl(), xInfo)))
	})
}

func (d *desugarer) embeddedTypeD(t ast.PEmbeddedType, addr theory.Addressability, src sourceMeta) in.Type {
	switch t := t.(type) {
	case *ast.PEmbeddedName:
		return d.typeD(d.loweringSymbType(d.info, t.Typ), addr, src)
	case *ast.PEmbeddedPointer:
		return registerType(d, in.NewPointerT(d.typeD(d.loweringSymbType(d.info, t.Typ), theory.PointerBase, src), addr))
	default:
		panic(fmt.Sprintf("unexpected embedded type %T", t))
	}
}

func (d *desugarer) typeD(t st.Type, addr theory.Addressability, src sourceMeta) in.Type {
	// The base port exposes Scala's case objects as singleton values.
	switch t {
	case st.VoidType:
		return in.VoidTSingleton
	case st.BooleanT:
		return in.NewBoolT(addr)
	case st.StringT:
		return in.NewStringT(addr)
	case st.Float32T:
		return in.NewFloat32T(addr)
	case st.Float64T:
		return in.NewFloat64T(addr)
	case st.SortT:
		return in.SortTSingleton
	}
	if st.IsPermissionT(t) {
		return in.NewPermissionT(addr)
	}
	switch t := t.(type) {
	case *st.DeclaredT:
		return registerType(d, d.registerDefinedType(t, addr, src))
	case *st.IntT:
		return in.NewIntT(addr, t.Kind())
	case *st.ArrayT:
		return in.NewArrayT(t.Length(), d.typeD(t.Elem(), theory.ArrayElement(addr), src), addr)
	case *st.SliceT:
		return in.NewSliceT(d.typeD(t.Elem(), theory.SliceElement, src), addr)
	case *st.MapT:
		return in.NewMapT(d.typeD(t.Key(), theory.MapKey, src), d.typeD(t.Elem(), theory.MapValue, src), addr)
	case *st.GhostSliceT:
		return in.NewSliceT(d.typeD(t.Elem(), theory.SliceElement, src), addr)
	case *st.OptionT:
		return in.NewOptionT(d.typeD(t.Elem(), theory.MathDataStructureElement, src), addr)
	case st.PointerT:
		return registerType(d, in.NewPointerT(d.typeD(t.Elem(), theory.PointerBase, src), addr))
	case *st.ChannelT:
		return in.NewChannelT(d.typeD(t.Elem(), theory.ChannelElement, src), addr)
	case *st.SequenceT:
		return in.NewSequenceT(d.typeD(t.Elem(), theory.MathDataStructureElement, src), addr)
	case *st.SetT:
		return in.NewSetT(d.typeD(t.Elem(), theory.MathDataStructureElement, src), addr)
	case *st.MultisetT:
		return in.NewMultisetT(d.typeD(t.Elem(), theory.MathDataStructureElement, src), addr)
	case *st.MathMapT:
		return in.NewMathMapT(d.typeD(t.Key(), theory.MathDataStructureElement, src), d.typeD(t.Elem(), theory.MathDataStructureElement, src), addr)
	case *st.StructT:
		return registerType(d, in.NewStructT(d.structD(t, addr, src), t.IsGhost(), addr))
	case *st.AdtT:
		adtName := d.nm.adt(t.DeclaredType())
		definedName := d.nm.declaredType(t.DeclaredType())
		res := registerType(d, in.NewAdtT(adtName, definedName, addr))
		d.registerAdt(t, res)
		return res
	case *st.AdtClauseT:
		ctx := contextInfo(t.Context())
		// Translating the enclosing ADT also registers its definition.
		adt := d.typeD(d.loweringSymbType(ctx, t.AdtDecl()), addr, src).(*in.AdtT)
        if d.scopedAttribution!=nil{
            entries,known:=t.ScopedSourceAdtFieldsVector()
            if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual ADT fields source Vector"})}
            var fields []*in.Field
            if !entries.Each(func(name string,typ st.Type)bool{
                fields=append(fields,in.NewField(d.nm.adtField(name,t.TypeDecl()),d.typeD(typ,theory.MathDataStructureElement,src),true,src))
                return true
            }){panic(scopedLoweringAttributionUnavailable{stage:"actual ADT field map"})}
            v:=in.NewSourceStructFieldsVectorFromMappedResult(fields)
            return in.NewSourceAdtClauseT(d.idName(t.Decl().Id,ctx.GetTypeInfo()),adt,v,addr)
        }
		entries := t.Fields()
		fields := make([]*in.Field, len(entries))
		for i, f := range entries {
			fields[i] = in.NewField(d.nm.adtField(f.Name, t.TypeDecl()),
				d.typeD(f.Type, theory.MathDataStructureElement, src), true, src)
		}
		return in.NewAdtClauseT(d.idName(t.Decl().Id, ctx.GetTypeInfo()), adt, fields, addr)
	case *st.PredT:
        if d.scopedAttribution!=nil&&t.ScopedSourcePredVectorMarked(){
            args,known:=t.ScopedSourcePredVector();if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual frontend PredT args Vector"})}
            return in.NewSourcePredT(d.sourceFrontendTypeVectorD(args,theory.RValue,src),theory.RValue)
        }
		return in.NewPredT(d.typeVectorD(t.Args(), theory.RValue, src), theory.RValue)
	case *st.FunctionT:
        if d.scopedAttribution!=nil&&t.ScopedSourceFunctionVectorMarked(){
            // Actual Type.FunctionT(args,result) extractor retains the
            // original argument Vector and result occurrence before
            // the separate result pattern match.
            args,known:=t.ScopedSourceFunctionVector()
            if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual frontend FunctionT args Vector"})}
            result:=t.Result()
            var res st.ScopedSourceFrontendTypeVector
            if tuple,matched:=result.(*st.InternalTupleT);matched{
                var known bool
                res,known=tuple.ScopedSourceTupleVector()
                if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual frontend FunctionT result tuple Vector"})}
            }else{res=st.ScopedSourceTypeVector1(result)}
            vArgs:=d.sourceFrontendTypeVectorD(args,theory.RValue,src)
            vRes:=d.sourceFrontendTypeVectorD(res,theory.RValue,src)
            return in.NewSourceFunctionT(vArgs,vRes,addr)
        }
		result := []st.Type{t.Result()}
		if tuple, ok := t.Result().(*st.InternalTupleT); ok {
			result = tuple.Ts()
		}
		return in.NewFunctionT(d.typeVectorD(t.Args(), theory.RValue, src), d.typeVectorD(result, theory.RValue, src), addr)
	case *st.InterfaceT:
		res := registerType(d, in.NewInterfaceT(d.nm.interfaceName(t), addr))
		d.registerInterface(t, res)
		return res
	case *st.DomainT:
		res := registerType(d, in.NewDomainT(d.nm.domain(t), addr))
		d.registerDomain(t, res)
		return res
	case *st.InternalTupleT:
        if d.scopedAttribution!=nil&&t.ScopedSourceTupleVectorMarked(){
            ts,known:=t.ScopedSourceTupleVector();if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual frontend InternalTupleT type Vector"})}
            return in.NewSourceTupleT(d.sourceFrontendTypeVectorD(ts,theory.MathDataStructureElement,src),addr)
        }
		return in.NewTupleT(d.typeVectorD(t.Ts(), theory.MathDataStructureElement, src), addr)
	case *st.VariadicT:
		return in.NewSliceT(d.typeD(t.Elem(), theory.SliceElement, src), addr)
	default:
		util.Violation(fmt.Sprintf("got unexpected type %v", t))
		panic("unreachable")
	}
}

// Actual selected frontend Type Vector map; input is its retained
// source owner, not an unqualified native type slice.
func(d *desugarer)sourceFrontendTypeVectorD(types st.ScopedSourceFrontendTypeVector,addr theory.Addressability,src sourceMeta)in.SourceDesugarResultVector[in.Type]{
    n,known:=types.ScopedSourceSize()
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual frontend type Vector.map"})}
    mapped:=make([]in.Type,n)
    for i:=range mapped{mapped[i]=d.typeD(types.ScopedSourceAt(i),addr,src)}
    return in.NewSourceDesugarResultVectorFromMappedResult(mapped)
}
func (d *desugarer) typeVectorD(types []st.Type, addr theory.Addressability, src sourceMeta) []in.Type {
	out := make([]in.Type, len(types))
	for i, t := range types {
		out[i] = d.typeD(t, addr, src)
	}
	return out
}

// Desugar.scala:4092–4216 — identifiers, aliases, and variables.

func (d *desugarer) idName(id ast.PIdnNode, ti info.TypeInfo) string {
	sym := d.loweringRegular(ti, id)
	switch e := sym.(type) {
	case *st.Function:
		return d.nm.function(id.GetName(), contextInfo(e.Context()))
	case *st.ClosureSpec:
		return d.nm.closureSpec(id.GetName(), contextInfo(e.Context()))
	case *st.MethodImpl:
		return d.nm.method(id.GetName(), desugarReceiverType(e.Decl.Receiver), contextInfo(e.Context()))
	case *st.MethodSpec:
		return d.nm.spec(id.GetName(), e.ItfType(), contextInfo(e.Context()))
	case *st.FPredicate:
		return d.nm.function(id.GetName(), contextInfo(e.Context()))
	case *st.MPredicateImpl:
		return d.nm.method(id.GetName(), desugarReceiverType(e.Decl.Receiver), contextInfo(e.Context()))
	case *st.MPredicateSpec:
		return d.nm.spec(id.GetName(), e.ItfType(), contextInfo(e.Context()))
	case *st.DomainFunction:
		return d.nm.function(id.GetName(), contextInfo(e.Context()))
	case *st.GlobalVariable:
		return d.nm.global(id.GetName(), contextInfo(e.Context()))
	case st.Variable:
		return d.nm.variable(id.GetName(), d.loweringScope(ti, id), contextInfo(e.Context()))
	case *st.Closure:
		name := id.GetName()
		enclosing, ok := d.loweringEnclosingFunctionOrMethod(ti, id)
		if !ok {
			panic(rt.NewNoSuchElementException("None.get"))
		}
		return d.nm.funcLit(name, enclosing, contextInfo(e.Context()))
	case *st.SingleConstant:
		return d.nm.global(id.GetName(), contextInfo(e.Context()))
	case *st.Embbed, *st.Field:
		util.Violation(fmt.Sprintf("expected that fields and embedded field are desugared by using embeddedDeclD resp. fieldDeclD but idName was called with %v", id))
	case *st.NamedType:
		return d.nm.typ(id.GetName(), contextInfo(e.Context()))
	case *st.AdtClause:
		return d.nm.function(id.GetName(), contextInfo(e.Context()))
	default:
		panic(rt.NewNotImplementedError("an implementation is missing"))
	}
	panic("unreachable")
}

func desugarReceiverType(p ast.PReceiver) ast.PMethodRecvType {
	switch p := p.(type) {
	case *ast.PNamedReceiver:
		return p.Typ
	case *ast.PUnnamedReceiver:
		return p.Typ
	default:
		panic(fmt.Sprintf("unexpected receiver %T", p))
	}
}

func (d *desugarer) rootName(n ast.PNode, ti info.TypeInfo) string {
	var id ast.PIdnNode
	switch root := d.loweringCodeRoot(d.info, n).(type) {
	case *ast.PMethodDecl:
		id = root.Id
	case *ast.PFunctionDecl:
		id = root.Id
	case *ast.PMPredicateDecl:
		id = root.Id
	case *ast.PFPredicateDecl:
		id = root.Id
	case *ast.PClosureSpecDecl:
		id = root.Id
	case *ast.PMethodSig:
		id = root.Id
	case *ast.PMPredicateSig:
		id = root.Id
	case *ast.PDomainFunction:
		id = root.Id
	case *ast.PClosureDecl:
		enclosing, ok := d.loweringEnclosingFunctionOrMethod(d.info, root)
		if !ok {
			util.Violation("Could not find a function or method declaration enclosing the closure declaration.")
		}
		id = enclosing.GetID()
	default:
		panic(fmt.Sprintf("unexpected code root %T", root)) // Axiom or method implementation proof.
	}
	return d.idName(id, ti)
}

func (d *desugarer) globalConstD(c st.Constant, src sourceMeta) in.GlobalConst {
	sc, ok := c.(*st.SingleConstant)
	if !ok {
		panic(fmt.Sprintf("unexpected constant %T", c))
	}
	ctx := contextInfo(sc.Context())
	typ := d.typeD(d.loweringIdType(ctx, sc.IdDef), theory.Constant, src)
	return in.NewGlobalConstVal(d.idName(sc.IdDef, ctx.GetTypeInfo()), typ, src)
}

func (d *desugarer) varD(ctx *functionContext, ti info.TypeInfo, id ast.PIdnNode) in.Expr {
	_, isVariable := d.loweringRegular(ti, id).(st.Variable)
	rt.Require(isVariable, nil)
	if v, ok := d.loweringLookupSubst(ctx, id, ti); ok {
		switch v := v.(type) {
		case in.Var:
			return in.WithInfo(v, d.meta(id, ti)).(in.Expr)
		case *in.Deref:
			if _, ok := v.Exp.(in.Var); ok {
				return v
			}
		}
		util.Violation(fmt.Sprintf("expected a variable or the dereference of a pointer but got %v", v))
	}
	return d.localVarContextFreeD(id, ti)
}

func (d *desugarer) assignableVarD(ctx *functionContext, ti info.TypeInfo, id ast.PIdnNode) (in.AssignableVar, *in.Deref) {
	switch e := d.loweringRegular(ti, id).(type) {
	case *st.GlobalVariable:
		return d.globalVarD(e, d.meta(id, ti)), nil
	case st.Variable:
		if v, ok := d.loweringLookupSubst(ctx, id, ti); ok {
			switch v := v.(type) {
			case in.AssignableVar:
				return v, nil
			case *in.Deref:
				if _, ok := v.Exp.(in.Var); ok {
					return nil, v
				}
			}
			util.Violation("expected an assignable variable or the dereference of a variable")
		}
		return d.localVarContextFreeD(id, ti), nil
	default:
		util.Violation(fmt.Sprintf("Expected a variable, but got %v instead", e))
		panic("unreachable")
	}
}

func (d *desugarer) freshExclusiveVar(typ in.Type, scope ast.PNode, ti info.ExternalTypeInfo, src sourceMeta) *in.LocalVar {
	if typ.GetAddressability() != theory.ExclusiveVariable {
		panic("fresh exclusive variable requires an exclusive type")
	}
	return in.NewLocalVar(d.nm.fresh(scope, ti), typ, src)
}

func (d *desugarer) freshGlobalVar(typ in.Type, scope *ast.PPackage, ti info.ExternalTypeInfo, src sourceMeta) *in.GlobalVar {
	name := d.nm.fresh(scope, ti)
	proxy := in.NewGlobalVarProxy(name, d.nm.global(name, ti), d.meta(scope, ti.GetTypeInfo()))
	return in.NewGlobalVar(proxy, typ, src)
}

func (d *desugarer) freshDeclaredExclusiveVar(typ in.Type, scope ast.PNode, ti info.ExternalTypeInfo, src sourceMeta) w[*in.LocalVar] {
	return d.declaredExclusiveVar(d.freshExclusiveVar(typ, scope, ti, src))
}

func (d *desugarer) declaredExclusiveVar(v *in.LocalVar) w[*in.LocalVar] {
    if d.scopedAttribution!=nil{
        declared:=util.SourceDeclareWriterOne[in.Stmt,in.BlockDeclaration](ast.SourceCanonicalVector0Reference(),in.BlockDeclaration(v))
        return mapW(declared,func(struct{})*in.LocalVar{return v})
    }
	return util.CreateWriter[in.Stmt, in.BlockDeclaration](nil, []in.BlockDeclaration{v}, v)
}

func (d *desugarer) localVarD(ctx *functionContext, ti info.TypeInfo, id ast.PIdnNode) in.Expr {
	_, isVariable := d.loweringRegular(ti, id).(st.Variable)
	rt.Require(isVariable, nil)
	if v, ok := d.loweringLookupSubst(ctx, id, ti); ok {
		switch v := v.(type) {
		case *in.LocalVar:
			return v
		case *in.Deref:
			if _, ok := v.Exp.(*in.LocalVar); ok {
				return v
			}
		}
		util.Violation("expected local variable")
	}
	return d.localVarContextFreeD(id, ti)
}

func (d *desugarer) localVarContextFreeD(id ast.PIdnNode, ti info.TypeInfo) *in.LocalVar {
	_, isVariable := d.loweringRegular(ti, id).(st.Variable)
	rt.Require(isVariable, nil)
	src := d.meta(id, ti)
	typ := d.typeD(d.loweringIdType(ti, id), d.loweringAddressableVar(ti, id), d.meta(id, ti))
	return in.NewLocalVar(d.idName(id, ti), typ, src)
}

func (d *desugarer) labelProxy(label ast.PLabelNode) *in.LabelProxy {
	return in.NewLabelProxy(d.nm.label(label.GetName()), d.meta(label, d.info))
}

// Desugar.scala:4222–4318 — parameters, receivers, and struct fields.

func (d *desugarer) inParameterD(p ast.PParameter, idx int, ti info.TypeInfo) (*in.ParameterIn, *in.LocalVar) {
	src := d.meta(p, ti)
	switch a := noGhost(p).(type) {
	case *ast.PNamedParameter:
		param := in.NewParameterIn(d.idName(a.Id, ti), d.typeD(d.loweringSymbType(ti, a.Typ), theory.InParameter, src), src)
		return param, d.localAlias(d.localVarContextFreeD(a.Id, ti), a.Id, ti)
	case *ast.PUnnamedParameter:
		param := in.NewParameterIn(d.nm.inParam(idx, d.loweringCodeRoot(ti, p), ti), d.typeD(d.loweringSymbType(ti, a.Typ), theory.InParameter, src), src)
		return param, nil
	default:
		util.Violation(fmt.Sprintf("This case should be unreachable, but got %v", p))
		panic("unreachable")
	}
}

func (d *desugarer) outParameterD(p ast.PParameter, idx int, ti info.TypeInfo) (*in.ParameterOut, *in.LocalVar) {
	src := d.meta(p, ti)
	switch a := noGhost(p).(type) {
	case *ast.PNamedParameter:
		param := in.NewParameterOut(d.idName(a.Id, ti), d.typeD(d.loweringSymbType(ti, a.Typ), theory.OutParameter, src), src)
		return param, d.localAlias(d.localVarContextFreeD(a.Id, ti), a.Id, ti)
	case *ast.PUnnamedParameter:
		param := in.NewParameterOut(d.nm.outParam(idx, d.loweringCodeRoot(ti, p), ti), d.typeD(d.loweringSymbType(ti, a.Typ), theory.OutParameter, src), src)
		return param, nil
	default:
		util.Violation(fmt.Sprintf("This case should be unreachable, but got %v", p))
		panic("unreachable")
	}
}

func (d *desugarer) receiverD(p ast.PReceiver, ti info.TypeInfo) (*in.ParameterIn, *in.LocalVar) {
	src := d.meta(p, ti)
	switch p := p.(type) {
	case *ast.PNamedReceiver:
		param := in.NewParameterIn(d.idName(p.Id, ti), d.typeD(d.loweringSymbType(ti, p.Typ), theory.Receiver, src), src)
		return param, d.localAlias(d.localVarContextFreeD(p.Id, ti), p.Id, ti)
	case *ast.PUnnamedReceiver:
		return in.NewParameterIn(d.nm.receiver(d.loweringCodeRoot(ti, p), ti), d.typeD(d.loweringSymbType(ti, p.Typ), theory.Receiver, src), src), nil
	default:
		panic(fmt.Sprintf("unexpected receiver %T", p))
	}
}

func (d *desugarer) localAlias(v *in.LocalVar, scope ast.PNode, ti info.ExternalTypeInfo) *in.LocalVar {
	return in.NewLocalVar(d.nm.alias(v.Id, scope, ti), v.Typ, v.GetInfo())
}

func (d *desugarer) structD(t *st.StructT, addr theory.Addressability, src sourceMeta) in.SourceStructFieldsVector {
	entries := t.Clauses().Entries()
	fields := make([]*in.Field, len(entries))
	for i, entry := range entries {
		switch clause := entry.Clause.(type) {
		case *st.StructFieldT:
			fields[i] = d.fieldDeclD(entry.Name, clause, theory.Field(addr), t, src)
		case *st.StructEmbeddedT:
			fields[i] = d.embeddedDeclD(entry.Name, clause, theory.Field(addr), t, src)
		default:
			panic(fmt.Sprintf("unexpected struct clause %T", clause))
		}
	}
	return in.NewSourceStructFieldsVectorFromBuilderResult(fields)
}

func (d *desugarer) structMemberD(m st.StructMember, addr theory.Addressability, src sourceMeta) *in.Field {
	switch m := m.(type) {
	case *st.Field:
		return d.fieldDeclFromNodeD(m.Decl, addr, m.Ghost(), contextInfo(m.Context()), src)
	case *st.Embbed:
		return d.embeddedDeclFromNodeD(m.Decl, addr, m.Ghost(), contextInfo(m.Context()), src)
	default:
		panic(fmt.Sprintf("unexpected struct member %T", m))
	}
}

func (d *desugarer) embeddedDeclD(name string, embedded *st.StructEmbeddedT, addr theory.Addressability, t *st.StructT, src sourceMeta) *in.Field {
	return in.NewField(d.nm.field(name, t), d.typeD(embedded.Typ(), addr, src), embedded.IsGhost(), src)
}

func (d *desugarer) embeddedDeclFromNodeD(decl *ast.PEmbeddedDecl, addr theory.Addressability, ghost bool, ti info.ExternalTypeInfo, src sourceMeta) *in.Field {
	t, ok := d.loweringStruct(ti, decl)
	// Source constructs the name/embedded pair before struct.get.
	name := decl.Id.Name
	embedded := st.NewStructEmbeddedT(d.loweringMiscType(ti, decl.Typ), ghost)
	if !ok { panic(rt.NewNoSuchElementException("None.get")) }
	return d.embeddedDeclD(name, embedded, addr, t, src)
}

func (d *desugarer) fieldDeclD(name string, field *st.StructFieldT, addr theory.Addressability, t *st.StructT, src sourceMeta) *in.Field {
	return in.NewField(d.nm.field(name, t), d.typeD(field.Typ(), addr, src), field.IsGhost(), src)
}

func (d *desugarer) fieldDeclFromNodeD(decl *ast.PFieldDecl, addr theory.Addressability, ghost bool, ti info.ExternalTypeInfo, src sourceMeta) *in.Field {
	t, ok := d.loweringStruct(ti, decl)
	// The source constructs the name/field pair before struct.get.
	name := decl.Id.Name
	field := st.NewStructFieldT(d.loweringSymbType(ti, decl.Typ), ghost)
	if !ok { panic(rt.NewNoSuchElementException("None.get")) }
	return d.fieldDeclD(name, field, addr, t, src)
}

// Ghost statements, ghost expressions, assertions, access, permissions, triggers.
// Pinned Desugar.scala:4319–5157 (Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06).
//
// Conventions shared with the other fragments: w[R] is util.Writer[in.Stmt, in.BlockDeclaration, R];
// unit/sequence/mapW/flatMap/resultOf/defaultIntLit/mapSlice come from the core/statements fragments;
// `d.exprD(ctx, ti, e)` is the expression desugarer; `d.meta(n, ti)` returns *reporting.ParserSingle.
// Scala's `for` comprehensions over writers are written as flatMap/mapW nests in the same
// left-to-right sum order that flatMap produces. Scala pattern matches that fall through to
// `exprD(...) map (in.ExprAssertion(_))` ("a boolean expression") are preserved verbatim.

// ---------------------------------------------------------------------------
// Ghost statements
// ---------------------------------------------------------------------------

// ghostStmtD mirrors `def ghostStmtD(ctx: FunctionContext)(stmt: PGhostStatement): Writer[in.Stmt]`.
func (d *desugarer) ghostStmtD(ctx *functionContext, stmt ast.PGhostStatement) w[in.Stmt] {
	ti := d.info
	goA := func(ass ast.PExpression) w[in.Assertion] { return d.assertionD(ctx, ti, ass) }
	src := d.meta(stmt, ti)

	switch s := stmt.(type) {
	case *ast.PAssert:
		return mapW(goA(s.Exp), func(e in.Assertion) in.Stmt { return in.NewAssert(e, src) })
	case *ast.PRefute:
		return mapW(goA(s.Exp), func(e in.Assertion) in.Stmt { return in.NewRefute(e, src) })
	case *ast.PAssume:
		return mapW(goA(s.Exp), func(e in.Assertion) in.Stmt { return in.NewAssume(e, src) })
	case *ast.PInhale:
		return mapW(goA(s.Exp), func(e in.Assertion) in.Stmt { return in.NewInhale(e, src) })
	case *ast.PExhale:
		return mapW(goA(s.Exp), func(e in.Assertion) in.Stmt { return in.NewExhale(e, src) })
	case *ast.PFold:
		return d.foldUnfoldD(ctx, s.Exp, src, true)
	case *ast.PUnfold:
		return d.foldUnfoldD(ctx, s.Exp, src, false)
	case *ast.PAssertByProof:
		return flatMap(d.exprD(ctx, ti, s.Exp), func(cond in.Expr) w[in.Stmt] {
			return mapW(d.stmtD(ctx, ti, s.Block), func(b in.Stmt) in.Stmt {
				return in.NewAssertByProof(in.NewExprAssertion(cond, src), b, src)
			})
		})
	case *ast.PAssertByContra:
		return flatMap(d.exprD(ctx, ti, s.Exp), func(cond in.Expr) w[in.Stmt] {
			return mapW(d.stmtD(ctx, ti, s.Block), func(b in.Stmt) in.Stmt {
				return in.NewAssertByContra(in.NewExprAssertion(cond, src), b, src)
			})
		})
	case *ast.POpenDupPkgInv:
		// open the current package's invariant.
        var dupInvs []in.Assertion
        if a:=d.scopedAttribution;a!=nil {
            var ok bool
            dupInvs,ok=d.scopedInitSpecs.dupPkgInvariantsForOwner(a.scope,a.owner(ti))
            if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source duplicable package invariant lookup"})}
        }else{
            currPkg:=ti.Tree().OriginalRoot()
            var ok bool
            dupInvs,ok=d.initSpecs.getDupPkgInvariants()[currPkg]
            util.ViolationCondition(ok,func() string{return "no duplicable invariants registered for the current package"})
        }
		inhales := make([]in.Stmt, 0, len(dupInvs))
		for _, i := range dupInvs {
			inhales = append(inhales, in.NewInhale(i, src))
		}
		return unit[in.Stmt](in.NewBlock(nil, inhales, src))
	case *ast.PPackageWand:
		// `b <- option(blockOpt map stmtD(ctx, info))`: no proof script yields a unit writer
		// whose result is the zero Stmt (Scala None).
		return flatMap(goA(s.Wand), func(ww in.Assertion) w[in.Stmt] {
			var b w[in.Stmt]
			if s.ProofScript.IsDefined() {
				b = d.stmtD(ctx, ti, s.ProofScript.Get())
			} else {
				b = unit[in.Stmt](nil)
			}
			return mapW(b, func(block in.Stmt) in.Stmt {
				wand, isWand := ww.(*in.MagicWand)
				if !isWand {
					util.Violation("Expected a magic wand, but got " + showAssertion(ww))
				}
				return in.NewPackageWand(wand, stmtOptFromNilable(block), src)
			})
		})
	case *ast.PApplyWand:
		return mapW(goA(s.Wand), func(ww in.Assertion) in.Stmt {
			wand, ok := ww.(*in.MagicWand)
			if !ok {
				util.Violation("Expected a magic wand, but got " + showAssertion(ww))
			}
			return in.NewApplyWand(wand, src)
		})
	case *ast.PAssignSuchThat:
		t := d.typeD(d.loweringSymbType(ti, s.Typ), theory.ExclusiveVariable, src)
		return flatMap(d.declaredExclusiveVar(in.NewLocalVar(d.idName(s.Left, ti), t, d.meta(s.Left, ti))), func(v *in.LocalVar) w[in.Stmt] {
			return mapW(d.exprD(ctx, ti, s.Cond), func(dCond in.Expr) in.Stmt {
				return in.NewAssignSuchThat(v, dCond, src)
			})
		})
	case *ast.PExplicitGhostStatement:
		return d.stmtD(ctx, ti, s.Actual)
	case *ast.PMatchStatement:
		goC := func(clause *ast.PMatchStmtCase) w[*in.PatternMatchCaseStmt] {
			// Scala: `val body = block(for { s <- sequence(clause.stmt map { s => seqn(stmtD(ctx, info)(s)) }) } yield in.Seqn(s)(src))`.
			// The writer here is Writer[Writer[in.Stmt]]: `block` runs the outer writer and keeps
			// the inner Seqn as the block's result, so the inner statements are nested, not spliced.
			seqnWriters := make([]w[in.Stmt], 0, clause.Stmt.Len())
			for _, s := range clause.Stmt.Values() {
				seqnWriters = append(seqnWriters, d.writer.Seqn(d.stmtD(ctx, ti, s)))
			}
			inner := mapW(sequence(seqnWriters), func(ss []in.Stmt) in.Stmt { return in.NewSeqn(ss, src) })
			stmts, decls, body := inner.Run()
			block := d.writer.Block(write(stmts, decls, body))
			return mapW(d.matchPatternD(ctx, ti, clause.Pattern), func(eM in.MatchPattern) *in.PatternMatchCaseStmt {
				return in.NewPatternMatchCaseStmt(eM, block, src)
			})
		}
		return flatMap(d.exprD(ctx, ti, s.Exp), func(e in.Expr) w[in.Stmt] {
			return mapW(sequence(mapSlice(s.Clauses.Values(), goC)), func(cs []*in.PatternMatchCaseStmt) in.Stmt {
				return in.NewPatternMatchStmt(e, cs, s.Strict, src)
			})
		})
	default:
		// Scala `case _ => ???`
		panic("not implemented: ghostStmtD " + stmt.String())
	}
}

// foldUnfoldD is the PFold / PUnfold arm of ghostStmtD. The well-definedness checks guarantee that a
// pred expr instance in a Fold/Unfold is in format predName{p1,...,pn}(a1, ...., am).
func (d *desugarer) foldUnfoldD(ctx *functionContext, exp ast.PExpression, src sourceMeta, fold bool) w[in.Stmt] {
	ti := d.info
	if b, ok := d.resolvePredExprInstance(ti, exp); ok {
		return mapW(d.assertionD(ctx, ti, exp), func(e in.Assertion) in.Stmt {
			access := e.(*in.Access)
			predExpInstance := access.E.(*in.AccessiblePredExpr).Op
			args := d.predicateArguments(b.Typ, predExpInstance.Args)
			base := predExpInstance.Base.(*in.PredicateConstructor)
			if fold {
				return in.NewPredExprFold(base, args, access.P, src)
			}
			return in.NewPredExprUnfold(base, args, access.P, src)
		})
	}
	return mapW(d.assertionD(ctx, ti, exp), func(e in.Assertion) in.Stmt {
		if fold {
			return in.NewFold(e.(*in.Access), src)
		}
		return in.NewUnfold(e.(*in.Access), src)
	})
}

// resolvePredExprInstance mirrors `info.resolve(exp.pred) match { case Some(b: ap.PredExprInstance) => ... }`.
// Scala's `exp.pred` exists only on PPredicateAccess and throws elsewhere; a non-PPredicateAccess
// therefore takes the `case _` arm, which this reports as (nil, false).
func (d *desugarer) resolvePredExprInstance(ti info.TypeInfo, exp ast.PExpression) (*ap.PredExprInstance, bool) {
	acc, ok := exp.(*ast.PPredicateAccess)
	if !ok {
		return nil, false
	}
	p, ok := d.resolveLoweringPattern(ti, acc.Pred)
	if !ok {
		return nil, false
	}
	b, ok := p.(*ap.PredExprInstance)
	return b, ok
}

// stmtOptFromNilable converts the Go nilable Stmt used for Scala's Option[Stmt].
func stmtOptFromNilable(s in.Stmt) in.StmtOpt {
	if s == nil {
		return in.StmtOpt{}
	}
	return in.StmtOpt{Value: s, Defined: true}
}

// showAssertion renders an internal assertion for a violation message (Scala string interpolation).
func showAssertion(a in.Assertion) string { return a.String() }

// matchPatternD mirrors `def matchPatternD(ctx: FunctionContext, info: TypeInfo)(expr: PMatchPattern): Writer[in.MatchPattern]`.
func (d *desugarer) matchPatternD(ctx *functionContext, ti info.TypeInfo, expr ast.PMatchPattern) w[in.MatchPattern] {
	src := d.meta(expr, ti)

	switch p := expr.(type) {
	case *ast.PMatchValue:
		return mapW(d.exprD(ctx, ti, p.Lit), func(e in.Expr) in.MatchPattern { return in.NewMatchValue(e, src) })
	case *ast.PMatchBindVar:
		return unit[in.MatchPattern](in.NewMatchBindVar(d.idName(p.Idn, ti), d.typeD(d.loweringIdType(ti, p.Idn), theory.Exclusive, src), src))
	case *ast.PMatchAdt:
		clauseType := d.typeD(d.loweringSymbType(ti, p.Clause), theory.Exclusive, src)
		return mapW(sequence(mapSlice(p.Fields.Values(), func(m ast.PMatchPattern) w[in.MatchPattern] { return d.matchPatternD(ctx, ti, m) })), func(fieldsD []in.MatchPattern) in.MatchPattern {
			return in.NewMatchAdt(clauseType.(*in.AdtClauseT), fieldsD, src)
		})
	case *ast.PMatchWildcard:
		return unit[in.MatchPattern](in.NewMatchWildcard(src))
	default:
		panic("not implemented: matchPatternD " + expr.String())
	}
}

// ---------------------------------------------------------------------------
// Specification entailment proofs
// ---------------------------------------------------------------------------

// closureImplProofD mirrors `private def closureImplProofD(ctx: FunctionContext)(proof: PClosureImplProof): Writer[in.Stmt]`.
//
// Desugars a specification entailment proof (proof c implements spec{params} { BODY }), as follows:
//   - Declare a fresh variable for all the arguments and results of spec.
//   - If c is a closure variable, assign it to a new fresh variable and replace it within the body.
//   - If c has the shape `recv.methodName`, assign recv to a new fresh variable and replace it within the body.
//   - Assign the parameters to the fresh variable corresponding to the related argument.
//   - Replace all argument and result names inside the body with the newly-generated variables.
//   - Replace all argument names inside the pre- and postcondition of spec. These modified pre- and
//     postconditions are part of the internal node [[in.SpecImplementationProof]]
//   - Replace any `return` statements with an assignment.
func (d *desugarer) closureImplProofD(ctx *functionContext, proof *ast.PClosureImplProof) w[in.Stmt] {
	ti := d.info
	target, ok := d.resolveLoweringPattern(ti, proof.Impl.Spec.Func)
	if !ok {
		util.Violation("expected closure spec or function literal")
	}
	var symb st.ClosureSpecTarget
	switch t := target.(type) {
	case *ap.ClosureSpec:
		symb = t.Symb
	case *ap.Closure:
		symb = t.Symb
	default:
		util.Violation("expected closure spec or function literal")
	}
	funcTypeInfo := contextInfo(symb.Context()).GetTypeInfo()

	// Generate a new local variable for an argument or result of the spec function.
	localVarFromParam := func(p ast.PParameter) *in.LocalVar {
		src := d.meta(p, funcTypeInfo)
		typ := d.typeD(d.loweringMiscType(funcTypeInfo, p), theory.InParameter, src)
		return in.NewLocalVar(d.nm.fresh(proof, ti), typ, src)
	}

	argSubs := mapSlice(symb.Args(), localVarFromParam)
	retSubs := mapSlice(symb.Result().Outs.Values(), localVarFromParam)

	// We replace a return statement inside the proof with the equivalent assignment to the result variables.
	var assignReturns func(rets []in.Expr, src sourceMeta) in.Stmt
	assignReturns = func(rets []in.Expr, src sourceMeta) in.Stmt {
		switch {
		case len(rets) == 0:
			return in.NewSeqn(nil, src)
		case len(rets) == len(retSubs):
			asss := make([]in.Stmt, 0, len(rets))
			for i, v := range retSubs {
				asss = append(asss, d.singleAss(in.NewAssigneeVar(retSubs[i]), v, src))
			}
			return in.NewSeqn(asss, src)
		case len(rets) == 1:
			if tuple, isTuple := rets[0].(*in.Tuple); isTuple {
				return assignReturns(tuple.Args, src) // Scala @tailrec
			}
			return d.multiassD(mapSlice(retSubs, func(v *in.LocalVar) in.Assignee { return in.NewAssigneeVar(v) }), rets[0], proof.Block, src)
		default:
			util.Violation(fmt.Sprintf("found %d returns but expected 0, 1, or %d", len(rets), len(retSubs)))
			return nil
		}
	}
	_ = assignReturns

	// Depending on the shape of c in `proof c implements ...`, get:
	// - the receiver, if c corresponds to a received method
	// - the closure expression, if c is the name of a closure variable
	// - nothing, if c is a function name
	var recvOrClosure ast.PExpression
	resolvedClosure, hasPattern := d.resolveLoweringPattern(ti, proof.Impl.Closure)
	if !hasPattern { resolvedClosure = nil }
	switch r := resolvedClosure.(type) {
	case *ap.ReceivedMethod:
		recvOrClosure = r.Recv
	case *ap.BuiltInReceivedMethod:
		recvOrClosure = r.Recv
	case *ap.Function:
		recvOrClosure = nil
	default:
		if _, isNamed := proof.Impl.Closure.(*ast.PNamedOperand); !isNamed {
			recvOrClosure = nil
		} else {
			recvOrClosure = proof.Impl.Closure
		}
	}

	// Create a local variable, as an alias of c (or recv, if c has the form recv.methodName)
	var recvOrClosureAlias *in.LocalVar
	if recvOrClosure != nil {
		src := d.meta(recvOrClosure, ti)
		typ := d.typeD(d.loweringExprType(ti, recvOrClosure), theory.InParameter, src)
		recvOrClosureAlias = in.NewLocalVar(d.nm.fresh(proof, ti), typ, src)
	}

	// If the expression matches [[recvOrClosure]], replace it with [[recvOrClosureAlias]]
	replaceRecvOrClosure := func(exp ast.PExpression) (w[in.Expr], bool) {
		if recvOrClosure != nil && exp == recvOrClosure {
			return unit[in.Expr](recvOrClosureAlias), true
		}
		return w[in.Expr]{}, false
	}

	newCtx := ctx.copyWith(assignReturns).copyWithExpD(replaceRecvOrClosure)
	// We need to substitute the argument and result names with the corresponding fresh variables.
	addNamed := func(s *in.LocalVar, p ast.PParameter) {
		switch q := noGhost(p).(type) {
		case *ast.PNamedParameter:
			d.loweringAddSubst(newCtx, q.Id, s, funcTypeInfo)
		}
	}
	for i, p := range symb.Args() {
		addNamed(argSubs[i], p)
	}
	for i, p := range symb.Result().Outs.Values() {
		addNamed(retSubs[i], p)
	}

	src := d.meta(proof, ti)

	spec := d.closureSpecD(newCtx, ti, proof.Impl.Spec)

	// Declare all the aliases
	declarations := make([]in.BlockDeclaration, 0, len(argSubs)+len(retSubs)+1)
	for _, v := range argSubs {
		declarations = append(declarations, v)
	}
	for _, v := range retSubs {
		declarations = append(declarations, v)
	}
	if recvOrClosureAlias != nil {
		declarations = append(declarations, recvOrClosureAlias)
	}
	// Assign the parameter values to the corresponding argument aliases
	assignments := make([]in.Stmt, 0, len(argSubs)+1)
	if recvOrClosure != nil {
		assignments = append(assignments, d.singleAss(in.NewAssigneeVar(recvOrClosureAlias), resultOf(d.exprD(ctx, ti, recvOrClosure)), d.meta(recvOrClosure, ti)))
	}
	for idx, v := range argSubs {
		if exp, has := spec.Params.GetAt(idx+1); has {
			assignments = append(assignments, d.singleAss(in.NewAssigneeVar(v), exp, src))
		}
	}

	fSpec := symb.Spec()

	// Desugar the precondition of spec, replacing the argument and results with their aliases
	pres := make([]in.Assertion, 0, len(fSpec.Pres))
	for _, pre := range fSpec.Pres {
		pres = append(pres, d.specificationD(newCtx, funcTypeInfo, pre))
	}

	// For the postcondition, we need to replace all old() expressions with labeled old expressions,
	// and add a label at the beginning of the proof body
	postsCtx := newCtx.copy()
	oldLabelProxy := in.NewLabelProxy(d.nm.label(d.nm.fresh(proof, ti)), src)
	oldLabel := in.NewLabel(oldLabelProxy, src)
	replaceOldLabel := func(old *ast.POld) w[in.Expr] {
		return mapW(d.exprD(postsCtx, funcTypeInfo, old.Operand), func(operand in.Expr) in.Expr {
			return in.NewLabeledOld(oldLabelProxy, operand, src)
		})
	}
	postsCtx = postsCtx.copyWithExpD(func(exp ast.PExpression) (w[in.Expr], bool) {
		if old, isOld := exp.(*ast.POld); isOld {
			return replaceOldLabel(old), true
		}
		return replaceRecvOrClosure(exp)
	})
	posts := make([]in.Assertion, 0, len(fSpec.Posts))
	for _, post := range fSpec.Posts {
		posts = append(posts, d.specificationD(postsCtx, funcTypeInfo, post))
	}

	// Desugar the proof as a block containing all the aliases declarations and assignments, and
	// the corresponding internal proof node.
	proofW := flatMap(d.exprD(newCtx, ti, proof.Impl.Closure), func(closure in.Expr) w[*in.SpecImplementationProof] {
		spec := d.closureSpecD(newCtx, ti, proof.Impl.Spec)
		return mapW(d.stmtD(newCtx, funcTypeInfo, proof.Block), func(body in.Stmt) *in.SpecImplementationProof {
			block := in.NewBlock(nil, []in.Stmt{oldLabel, body}, d.meta(proof.Block, funcTypeInfo))
			return in.NewSpecImplementationProof(closure, spec, block, pres, posts)
		})
	})
	return mapW(proofW, func(p *in.SpecImplementationProof) in.Stmt {
		decls := append(append([]in.BlockDeclaration(nil), declarations...), oldLabelProxy)
		stmts := append(append([]in.Stmt(nil), assignments...), p)
		return in.NewBlock(decls, stmts, src)
	})
}

// ---------------------------------------------------------------------------
// Ghost expressions
// ---------------------------------------------------------------------------

// letBinding is Scala's (in.LocalVar, in.Expr) pair produced by letBindingsD.
type letBinding struct {
	left  *in.LocalVar
	right in.Expr
}

// letBindingsD mirrors `def letBindingsD(ctx: FunctionContext, info: TypeInfo)(ass: PShortVarDecl)(src: Meta): Vector[(in.LocalVar, in.Expr)]`.
//
// Desugars the assignment of a let expression `let ass in ...` to the pairs of variables and the expressions
// that they are bound to, in the order in which they are introduced by `ass`.
// Besides the case where every variable on the left is bound to the expression at the same position on the
// right, the "comma-ok" form of map lookups is supported: `let v, ok := m[k] in ...` binds `v` to `m[k]` and
// `ok` to `k in m`. The type checker rejects all other assignments of a let expression.
func (d *desugarer) letBindingsD(ctx *functionContext, ti info.TypeInfo, ass *ast.PShortVarDecl, src sourceMeta) []letBinding {
	binder := func(id ast.PUnkLikeId, right in.Expr) *in.LocalVar {
		return in.NewLocalVar(d.nm.variable(id.GetName(), d.loweringScope(ti, id), ti), right.GetTyp().WithAddressability(theory.ExclusiveVariable), src)
	}

	if ass.Left.Len() == ass.Right.Len() {
		out := make([]letBinding, 0, ass.Left.Len())
		for i, id := range ass.Left.Values() {
			right := d.pureExprD(ctx, ti, ass.Right.At(i))
			out = append(out, letBinding{binder(id, right), right})
		}
		return out
	}

	// the type checker guarantees that all remaining cases are of the form `v, ok := m[k]`
	var lookup *in.IndexedExp
	if ass.Right.Len() == 1 {
		if idx, isIdx := ass.Right.At(0).(*ast.PIndexedExp); isIdx {
			w := d.indexedASTExprD(idx, ctx, ti)
			stmts, decls, res := w.Run()
			util.ViolationCondition(len(stmts) == 0 && len(decls) == 0, func() string {
				return "expected pure expression, but got " + idx.String()
			})
			lookup = res
		}
	}
	if lookup == nil {
		util.Violation("expected the comma-ok form of a map lookup, but got " + exprListString(ass.Right.Values()))
	}
	// `ok` holds iff the key is contained in the map. If it is not, then the zero value of the map's value type
	// is bound instead of the value stored in the map.
	var value, contains in.Expr
	switch t := d.underlyingType(lookup.BaseUnderlyingType).(type) {
	case *in.MapT:
		// a lookup in a map already yields the zero value if the key is not contained in the map
		value, contains = lookup, in.NewContains(lookup.Index, lookup.Base, src)
	case *in.MathMapT:
		// in contrast, a lookup in a mathematical map is only well-defined if the key is contained in the map
		contains = in.NewContains(lookup.Index, in.NewMapKeys(lookup.Base, t, src), src)
		dflt := in.NewDfltVal(lookup.GetTyp(), src)
		value = in.NewConditional(contains, lookup, dflt, lookup.GetTyp(), src)
	default:
		util.Violation("expected a map type, but got " + t.String())
	}
	return []letBinding{
		{binder(ass.Left.At(0), value), value},
		{binder(ass.Left.At(1), contains), contains},
	}
}

// exprListString renders a Scala Vector[PExpression] for a violation message.
func exprListString(xs []ast.PExpression) string {
	parts := make([]string, 0, len(xs))
	for _, x := range xs {
		parts = append(parts, x.String())
	}
	return "Vector(" + strings.Join(parts, ", ") + ")"
}

// ghostExprD mirrors `def ghostExprD(ctx: FunctionContext, info: TypeInfo)(expr: PGhostExpression): Writer[in.Expr]`.
func (d *desugarer) ghostExprD(ctx *functionContext, ti info.TypeInfo, expr ast.PGhostExpression) w[in.Expr] {
	goE := func(e ast.PExpression) w[in.Expr] { return d.exprD(ctx, ti, e) }
	src := d.meta(expr, ti)
	typ := d.typeD(d.loweringExprType(ti, expr), d.loweringAddressability(ti, expr), src)

	switch e := expr.(type) {
	case *ast.POld:
		return mapW(goE(e.Operand), func(o in.Expr) in.Expr { return in.NewOld(o, src) })
	case *ast.PLabeledOld:
		return mapW(goE(e.Operand), func(o in.Expr) in.Expr { return in.NewLabeledOld(d.labelProxy(e.Label), o, src) })
	case *ast.PBefore:
		return mapW(goE(e.Operand), func(o in.Expr) in.Expr { return in.NewLabeledOld(in.NewLabelProxy("before", src), o, src) })
	case *ast.PConditional:
		return flatMap(goE(e.Cond), func(wcond in.Expr) w[in.Expr] {
			return flatMap(goE(e.Thn), func(wthn in.Expr) w[in.Expr] {
				return mapW(goE(e.Els), func(wels in.Expr) in.Expr { return in.NewConditional(wcond, wthn, wels, typ, src) })
			})
		})
	case *ast.PLet:
		dOp := d.pureExprD(ctx, ti, e.Exp)
		op := dOp
		for _, b := range backwards(d.letBindingsD(ctx, ti, e.Ass, src)) {
			op = in.NewPureLet(b.left, b.right, op, src)
		}
		return unit[in.Expr](op)
	case *ast.PForall:
		return mapW(quantifierD(d, ctx, ti, e.Vars, e.Triggers, e.Body, exprQuantifierBody(d, ti)), func(q quantifierResult[in.Expr]) in.Expr {
			if q.sourceKnown{return in.NewSourcePureForall(q.source,q.body,src)}
            return in.NewPureForall(q.vars, q.triggers, q.body, src)
		})
	case *ast.PExists:
		return mapW(quantifierD(d, ctx, ti, e.Vars, e.Triggers, e.Body, exprQuantifierBody(d, ti)), func(q quantifierResult[in.Expr]) in.Expr {
			if q.sourceKnown{return in.NewSourceExists(q.source,q.body,src)}
            return in.NewExists(q.vars, q.triggers, q.body, src)
		})
	case *ast.PImplication:
		return flatMap(goE(e.Left), func(wcond in.Expr) w[in.Expr] {
			return mapW(goE(e.Right), func(wthn in.Expr) in.Expr {
				return in.NewConditional(wcond, wthn, in.NewBoolLit(true, src), typ, src)
			})
		})
	case *ast.PTypeOf:
		return mapW(goE(e.Exp), func(wExp in.Expr) in.Expr { return in.NewTypeOf(wExp, src) })
	case *ast.PIsComparable:
		// Scala: `underlyingType(info.typOfExprOrType(exp)) match { case _: Type.InterfaceT => ...; case Type.SortT => ...; case t => violation }`
		switch ut := d.underlyingSourceType(d.loweringExprOrType(ti, e.Exp)).(type) {
		case *st.InterfaceT:
			return mapW(d.exprAndTypeAsExpr(ctx, ti, e.Exp), func(wExp in.Expr) in.Expr { return in.NewIsComparableInterface(wExp, src) })
		default:
			// Type.SortT is a singleton object in Scala; the port exposes it as the st.SortT variable.
			if ut != st.SortT {
				util.Violation("Expected interface or sort type, but got " + ut.String())
			}
			return mapW(d.exprAndTypeAsExpr(ctx, ti, e.Exp), func(wExp in.Expr) in.Expr { return in.NewIsComparableType(wExp, src) })
		}
	case *ast.PLow:
		return mapW(goE(e.Exp), func(wExp in.Expr) in.Expr { return in.NewLow(wExp, src) })
	case *ast.PLowContext:
		return unit[in.Expr](in.NewLowContext(src))
	case *ast.PRel:
		return flatMap(goE(e.Exp), func(dExp in.Expr) w[in.Expr] {
			return mapW(goE(e.Lit), func(dLit in.Expr) in.Expr { return in.NewRel(dExp, dLit.(*in.IntLit), src) })
		})
	case *ast.PElem:
		return flatMap(goE(e.Left), func(dleft in.Expr) w[in.Expr] {
			return mapW(goE(e.Right), func(dright in.Expr) in.Expr {
				// the left-hand side may require an implicit conversion, e.g., when the elements of the collection have
				// an interface type and `left` has a concrete type
				delem := dleft
				if to, ok := d.membershipType(dright.GetTyp()); ok {
					delem = d.implicitConversion(dleft.GetTyp(), to, dleft)
				}
				switch d.underlyingType(dright.GetTyp()).(type) {
				case *in.SequenceT, *in.SetT:
					return in.NewContains(delem, dright, src)
				case *in.MultisetT:
					return in.NewLessCmp(defaultIntLit(0, src), in.NewContains(delem, dright, src), src)
				case *in.MapT:
					return in.NewContains(delem, dright, src)
				default:
					util.Violation("expected a sequence or (multi)set type, but got " + dright.GetTyp().String())
					return nil
				}
			})
		})
	case *ast.PMultiplicity:
		return flatMap(goE(e.Left), func(dleft in.Expr) w[in.Expr] {
			return mapW(goE(e.Right), func(dright in.Expr) in.Expr { return in.NewMultiplicity(dleft, dright, src) })
		})
	case *ast.PRangeSequence:
		return flatMap(goE(e.Low), func(dlow in.Expr) w[in.Expr] {
			return mapW(goE(e.High), func(dhigh in.Expr) in.Expr { return in.NewRangeSequence(dlow, dhigh, src) })
		})
	case *ast.PSequenceAppend:
		return flatMap(goE(e.Left), func(dleft in.Expr) w[in.Expr] {
			return mapW(goE(e.Right), func(dright in.Expr) in.Expr { return in.NewSequenceAppend(dleft, dright, typ, src) })
		})
	case *ast.PGhostCollectionUpdate:
		// `clauses.foldLeft(goE(col)) { case (dcol, clause) => ... }`: the result of the previous clause is the
		// collection of the next one. The yielded node uses `dcol.res` (the *previous* writer's result), not
		// `dcolExp` (its statement-free value); for the first clause both are `goE(col)`'s result.
		acc := goE(e.Col)
		for _, clause := range e.Clauses.Values() {
			previous := acc
			acc = flatMap(acc, func(dcolExp in.Expr) w[in.Expr] {
				baseUnderlyingType := d.underlyingType(dcolExp.GetTyp())
				return flatMap(goE(clause.Left), func(dleft in.Expr) w[in.Expr] {
					return mapW(goE(clause.Right), func(dright in.Expr) in.Expr {
						return in.NewGhostCollectionUpdate(resultOf(previous), dleft, dright, baseUnderlyingType, src)
					})
				})
			})
		}
		return acc
	case *ast.PSequenceConversion:
		return mapW(goE(e.Op), func(dop in.Expr) in.Expr {
			switch dop.GetTyp().(type) {
			case *in.SequenceT:
				return dop
			case *in.ArrayT, *in.SliceT, *in.OptionT:
				return in.NewSequenceConversion(dop, src)
			default:
				util.Violation("expected a sequence, array, slice or option type, but got " + dop.GetTyp().String())
				return nil
			}
		})
	case *ast.PSetConversion:
		return mapW(goE(e.Op), func(dop in.Expr) in.Expr {
			switch dop.GetTyp().(type) {
			case *in.SetT:
				return dop
			case *in.SequenceT:
				return in.NewSetConversion(dop, src)
			case *in.OptionT:
				return in.NewSetConversion(in.NewSequenceConversion(dop, src), src)
			default:
				util.Violation("expected a sequence, set or option type, but found " + dop.GetTyp().String())
				return nil
			}
		})
	case *ast.PUnion:
		return flatMap(goE(e.Left), func(dleft in.Expr) w[in.Expr] {
			return mapW(goE(e.Right), func(dright in.Expr) in.Expr { return in.NewUnion(dleft, dright, typ, src) })
		})
	case *ast.PIntersection:
		return flatMap(goE(e.Left), func(dleft in.Expr) w[in.Expr] {
			return mapW(goE(e.Right), func(dright in.Expr) in.Expr { return in.NewIntersection(dleft, dright, typ, src) })
		})
	case *ast.PSetMinus:
		return flatMap(goE(e.Left), func(dleft in.Expr) w[in.Expr] {
			return mapW(goE(e.Right), func(dright in.Expr) in.Expr { return in.NewSetMinus(dleft, dright, typ, src) })
		})
	case *ast.PSubset:
		return flatMap(goE(e.Left), func(dleft in.Expr) w[in.Expr] {
			return mapW(goE(e.Right), func(dright in.Expr) in.Expr { return in.NewSubset(dleft, dright, src) })
		})
	case *ast.PMultisetConversion:
		return mapW(goE(e.Op), func(dop in.Expr) in.Expr {
			switch dop.GetTyp().(type) {
			case *in.MultisetT:
				return dop
			case *in.SequenceT:
				return in.NewMultisetConversion(dop, src)
			case *in.OptionT:
				return in.NewMultisetConversion(in.NewSequenceConversion(dop, src), src)
			default:
				util.Violation("expected a sequence, multiset or option type, but found " + dop.GetTyp().String())
				return nil
			}
		})
	case *ast.POptionNone:
		dt := d.typeD(d.loweringSymbType(ti, e.Typ), theory.RValue, src)
		return unit[in.Expr](in.NewOptionNone(dt, src))
	case *ast.POptionSome:
		return mapW(goE(e.Op), func(dop in.Expr) in.Expr { return in.NewOptionSome(dop, src) })
	case *ast.POptionGet:
		return mapW(goE(e.Op), func(dop in.Expr) in.Expr { return in.NewOptionGet(dop, src) })
	case *ast.PMatchExp:
		return d.patternMatchExpD(ctx, ti, e, typ, src)
	case *ast.PMapKeys:
		return mapW(goE(e.Exp), func(ev in.Expr) in.Expr { return in.NewMapKeys(ev, d.underlyingType(ev.GetTyp()), src) })
	case *ast.PMapValues:
		return mapW(goE(e.Exp), func(ev in.Expr) in.Expr { return in.NewMapValues(ev, d.underlyingType(ev.GetTyp()), src) })
	case *ast.PMathMapConversion:
		return mapW(goE(e.Op), func(dop in.Expr) in.Expr {
			if _, ok := dop.GetTyp().(*in.MapT); !ok {
				util.Violation("expected a map type but found " + dop.GetTyp().String())
			}
			return in.NewMapConversion(dop, src)
		})
	case *ast.PClosureImplements:
		return mapW(d.exprD(ctx, ti, e.Closure), func(c in.Expr) in.Expr {
			return in.NewClosureImplements(c, d.closureSpecD(ctx, ti, e.Spec), src)
		})
	default:
		util.Violation("cannot desugar expression to an internal expression, " + expr.String())
		return nil
	}
}

// exprQuantifierBody is the `go` argument of quantifierD for expression bodies: `ctx => exprD(ctx, info)`.
func exprQuantifierBody(d *desugarer, ti info.TypeInfo) func(*functionContext, ast.PExpression) w[in.Expr] {
	return func(bodyCtx *functionContext, body ast.PExpression) w[in.Expr] { return d.exprD(bodyCtx, ti, body) }
}

// patternMatchExpD is the `m: PMatchExp` arm of ghostExprD.
func (d *desugarer) patternMatchExpD(ctx *functionContext, ti info.TypeInfo, m *ast.PMatchExp, typ in.Type, src sourceMeta) w[in.Expr] {
	caseD := func(c *ast.PMatchExpCase) w[*in.PatternMatchCaseExp] {
		return flatMap(d.matchPatternD(ctx, ti, c.Pattern), func(p in.MatchPattern) w[*in.PatternMatchCaseExp] {
			return mapW(d.exprD(ctx, ti, c.Exp), func(e in.Expr) *in.PatternMatchCaseExp { return in.NewPatternMatchCaseExp(p, e, src) })
		})
	}
	var defaultD w[in.ExprOpt]
	if m.HasDefault() {
		defaultD = mapW(d.exprD(ctx, ti, m.DefaultClauses().Values()[0].Exp), func(e in.Expr) in.ExprOpt { return in.ExprOpt{Value: e, Defined: true} })
	} else {
		defaultD = unit[in.ExprOpt](in.ExprOpt{})
	}
	return flatMap(d.exprD(ctx, ti, m.Exp), func(e in.Expr) w[in.Expr] {
		return flatMap(sequence(mapSlice(m.CaseClauses().Values(), caseD)), func(cs []*in.PatternMatchCaseExp) w[in.Expr] {
			return mapW(defaultD, func(de in.ExprOpt) in.Expr { return in.NewPatternMatchExp(e, typ, cs, de, src) })
		})
	})
}

// patternMatchAssD is the `m: PMatchExp` arm of assertionD.
func (d *desugarer) patternMatchAssD(ctx *functionContext, ti info.TypeInfo, m *ast.PMatchExp, src sourceMeta) w[in.Assertion] {
	caseD := func(c *ast.PMatchExpCase) w[*in.PatternMatchCaseAss] {
		return flatMap(d.matchPatternD(ctx, ti, c.Pattern), func(p in.MatchPattern) w[*in.PatternMatchCaseAss] {
			return mapW(d.assertionD(ctx, ti, c.Exp), func(e in.Assertion) *in.PatternMatchCaseAss { return in.NewPatternMatchCaseAss(p, e, src) })
		})
	}
	var defaultD w[in.AssertionOpt]
	if m.HasDefault() {
		defaultD = mapW(d.assertionD(ctx, ti, m.DefaultClauses().Values()[0].Exp), func(e in.Assertion) in.AssertionOpt { return in.AssertionOpt{Value: e, Defined: true} })
	} else {
		defaultD = unit[in.AssertionOpt](in.AssertionOpt{})
	}
	return flatMap(d.exprD(ctx, ti, m.Exp), func(e in.Expr) w[in.Assertion] {
		return flatMap(sequence(mapSlice(m.CaseClauses().Values(), caseD)), func(cs []*in.PatternMatchCaseAss) w[in.Assertion] {
			return mapW(defaultD, func(de in.AssertionOpt) in.Assertion { return in.NewPatternMatchAss(e, cs, de, src) })
		})
	})
}

// quantifierResult is Scala's (Vector[in.BoundVar], Vector[in.Trigger], T).
type quantifierResult[T any] struct {
	vars     []*in.BoundVar
	triggers []*in.Trigger
	body     T
    source in.SourceInternalQuantifierFields
    sourceKnown bool
}

// quantifierD mirrors `def quantifierD[T](ctx, info)(vars, triggers, body)(go): Writer[(Vector[in.BoundVar], Vector[in.Trigger], T)]`.
//
// Go has no generic methods, so the Scala method becomes a package-level generic function
// taking the desugarer; the callback is named bodyD because `go` is a Go keyword.
//
// Desugars a quantifier-like structure: a sequence `vars` of variable declarations,
// together with a sequence `triggers` of triggers and a quantifier `body`.
func quantifierD[T any](d *desugarer, ctx *functionContext, ti info.TypeInfo, vars ast.SourceBoundVariablesVector, triggers ast.SourceTriggerListVector, body ast.PExpression, bodyD func(*functionContext, ast.PExpression) w[T]) w[quantifierResult[T]] {
    if d.scopedAttribution!=nil{return sourceQuantifierD(d,ctx,ti,vars,triggers,body,bodyD)}
	values := vars.Values()
	newVars := make([]*in.BoundVar, 0, len(values))
	for _, x := range values {
		newVars = append(newVars, d.boundVariableD(x))
	}

	// substitution has to be added since otherwise all bound variables are translated to addressable variables
	bodyCtx := ctx.copy()
	for i, a := range values {
		d.loweringAddSubst(bodyCtx, a.Id, newVars[i], ti)
	}

	return flatMap(sequence(mapSlice(triggers.Values(), func(t *ast.PTrigger) w[*in.Trigger] { return d.triggerD(bodyCtx, ti, t) })), func(newTriggers []*in.Trigger) w[quantifierResult[T]] {
		return mapW(bodyD(bodyCtx, body), func(newBody T) quantifierResult[T] {
			return quantifierResult[T]{vars: newVars, triggers: newTriggers, body: newBody}
		})
	})
}

func (d *desugarer) boundVariableD(x *ast.PBoundVariable) *in.BoundVar {
	ti := d.info
	return in.NewBoundVar(d.idName(x.Id, ti), d.typeD(d.loweringSymbType(ti, x.Typ), theory.BoundVariable, d.meta(x, ti)), d.meta(x, ti))
}

// pureExprD mirrors `def pureExprD(ctx: FunctionContext, info: TypeInfo)(expr: PExpression): in.Expr`.
func (d *desugarer) pureExprD(ctx *functionContext, ti info.TypeInfo, expr ast.PExpression) in.Expr {
	dExp := d.exprD(ctx, ti, expr)
    if d.scopedAttribution!=nil{
        if empty,known:=dExp.ScopedSourceEffectsEmpty();known{
            util.ViolationCondition(empty,func()string{return "expected pure expression, but got "+expr.String()})
            res,known:=dExp.ScopedSourceResult();if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual pure expression Writer.res"})}
            return res
        }
    }
	stmts, decls, res := dExp.Run()
	util.ViolationCondition(len(stmts) == 0 && len(decls) == 0, func() string { return "expected pure expression, but got " + expr.String() })
	return res
}

// backwards iterates a slice in reverse order, as Scala's foldRight does.
func backwards[T any](xs []T) []T {
	out := make([]T, len(xs))
	for i, x := range xs {
		out[len(xs)-1-i] = x
	}
	return out
}

// ---------------------------------------------------------------------------
// Assertions
// ---------------------------------------------------------------------------

// specificationD mirrors `def specificationD(ctx: FunctionContext, info: TypeInfo)(ass: PExpression): in.Assertion`.
func (d *desugarer) specificationD(ctx *functionContext, ti info.TypeInfo, ass ast.PExpression) in.Assertion {
	condition := d.assertionD(ctx, ti, ass)
    if d.scopedAttribution!=nil{
        if empty,known:=condition.ScopedSourceEffectsEmpty();known{
            util.ViolationCondition(empty,func()string{return ass.String()+" is not an assertion"})
            res,known:=condition.ScopedSourceResult();if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual specification Writer.res"})}
            return res
        }
    }
	stmts, decls, res := condition.Run()
	util.ViolationCondition(len(stmts) == 0 && len(decls) == 0, func() string { return ass.String() + " is not an assertion" })
	return res
}

// terminationMeasureD mirrors `def terminationMeasureD(ctx, info, occursInItfMethodSpec)(measure: PTerminationMeasure): Writer[in.TerminationMeasure]`.
func (d *desugarer) terminationMeasureD(ctx *functionContext, ti info.TypeInfo, occursInItfMethodSpec bool, measure ast.PTerminationMeasure) w[in.TerminationMeasure] {
	src := d.meta(measure, ti)

	// goE mirrors the local def: an invoke resolved as a predicate call is turned into an Access
	// with full permission, to unify this case with desugaring a PAccess.
	goE := func(expr ast.PExpression) w[in.Node] {
		switch p := expr.(type) {
		case *ast.PInvoke:
			resolved, hasPattern := d.resolveLoweringPattern(ti, p)
			if !hasPattern { resolved = nil }
			switch x := resolved.(type) {
			case *ap.PredicateCall:
				return mapW(d.predicateCallAccD(ctx, ti, x, src), func(pa in.PredicateAccess) in.Node {
					return in.NewAccess(in.NewAccessiblePredicate(pa), in.NewFullPerm(pa.GetInfo()), pa.GetInfo())
				})
			case *ap.FunctionCall:
				return mapW(d.exprD(ctx, ti, p), func(e in.Expr) in.Node { return e })
			default:
				util.Violation("Unexpected expression " + expr.String())
				return nil
			}
		case *ast.PAccess:
			return mapW(d.assertionD(ctx, ti, p), func(a in.Assertion) in.Node { return a })
		default:
			return mapW(d.exprD(ctx, ti, expr), func(e in.Expr) in.Node { return e })
		}
	}
    if d.scopedAttribution!=nil{
        // Source extractors capture actual tuple and cond before callbacks.
        condD:=func(cond ast.SourceAstOption[ast.PExpression])w[ast.SourceAstOption[in.Expr]]{
            var mapped ast.SourceAstOption[w[in.Expr]]
            if cond.IsEmpty(){mapped=ast.NewSourceAstNone[w[in.Expr]]()}else{mapped=ast.NewSourceAstSome(d.exprD(ctx,ti,cond.Get()))}
            if mapped.IsEmpty(){return unit(ast.NewSourceAstNone[in.Expr]())}
            return mapW(mapped.Get(),func(e in.Expr)ast.SourceAstOption[in.Expr]{return ast.NewSourceAstSome(e)})
        }
        switch m:=measure.(type){
        case *ast.PWildcardMeasure:
            cond:=m.Cond
            type binding struct{cond ast.SourceAstOption[in.Expr];measure in.TerminationMeasure}
            bound:=mapW(condD(cond),func(c ast.SourceAstOption[in.Expr]) *binding{
                return &binding{c,in.NewSourceTerminationMeasure(occursInItfMethodSpec,false,in.SourceDesugarResultVector[in.Node]{},c,src)}
            })
            return mapW(bound,func(p *binding)in.TerminationMeasure{return p.measure})
        case *ast.PTupleTerminationMeasure:
            tuple,cond:=m.Tuple,m.Cond
            writers:=make([]w[in.Node],tuple.Len())
            for i:=range writers{writers[i]=goE(tuple.At(i))}
            return flatMap(sourceLiteralDSequence(sourceLiteralDVectorFromMap(writers)),func(t sourceLiteralDVector[in.Node])w[in.TerminationMeasure]{
                type binding struct{cond ast.SourceAstOption[in.Expr];measure in.TerminationMeasure}
                bound:=mapW(condD(cond),func(c ast.SourceAstOption[in.Expr])*binding{
                    return &binding{c,in.NewSourceTerminationMeasure(occursInItfMethodSpec,true,t.source,c,src)}
                })
                return mapW(bound,func(p *binding)in.TerminationMeasure{return p.measure})
            })
        default:panic(rt.NewMatchError(measure))
        }
    }
	// condD mirrors `option(cond map exprD(ctx, info))`.
	condD := func(cond ast.SourceAstOption[ast.PExpression]) w[in.ExprOpt] {
		if !cond.IsDefined() {
			return unit[in.ExprOpt](in.ExprOpt{})
		}
		return mapW(d.exprD(ctx, ti, cond.Get()), func(c in.Expr) in.ExprOpt { return in.ExprOpt{Value: c, Defined: true} })
	}

	switch m := measure.(type) {
	case *ast.PWildcardMeasure:
		return mapW(condD(m.Cond), func(c in.ExprOpt) in.TerminationMeasure {
			if occursInItfMethodSpec {
				return in.NewItfMethodWildcardMeasure(c, src)
			}
			return in.NewNonItfMethodWildcardMeasure(c, src)
		})
	case *ast.PTupleTerminationMeasure:
		tupleW := sequence(mapSlice(m.Tuple.Values(), goE))
		// `t <- sequence(tuple map goE); c <- option(cond map exprD(ctx, info))`
		return flatMap(tupleW, func(t []in.Node) w[in.TerminationMeasure] {
			return mapW(condD(m.Cond), func(c in.ExprOpt) in.TerminationMeasure {
				if occursInItfMethodSpec {
					return in.NewItfTupleTerminationMeasure(t, c, src)
				}
				return in.NewNonItfTupleTerminationMeasure(t, c, src)
			})
		})
	default:
		panic("not implemented: terminationMeasureD " + measure.String())
	}
}

// assertionD mirrors `def assertionD(ctx: FunctionContext, info: TypeInfo)(n: PExpression): Writer[in.Assertion]`.
func (d *desugarer) assertionD(ctx *functionContext, ti info.TypeInfo, n ast.PExpression) w[in.Assertion] {
	goE := func(e ast.PExpression) w[in.Expr] { return d.exprD(ctx, ti, e) }
	goA := func(a ast.PExpression) w[in.Assertion] { return d.assertionD(ctx, ti, a) }
	src := d.meta(n, ti)

	switch a := n.(type) {
	case *ast.PImplication:
		return flatMap(goE(a.Left), func(l in.Expr) w[in.Assertion] {
			return mapW(goA(a.Right), func(r in.Assertion) in.Assertion { return in.NewImplication(l, r, src) })
		})
	case *ast.PConditional:
		// TODO: create Conditional Expression in internal ast
		return flatMap(goE(a.Cond), func(cnd in.Expr) w[in.Assertion] {
			return flatMap(goA(a.Thn), func(thn in.Assertion) w[in.Assertion] {
				return mapW(goA(a.Els), func(els in.Assertion) in.Assertion {
					return in.NewSepAnd(in.NewImplication(cnd, thn, src), in.NewImplication(in.NewNegation(cnd, src), els, src), src)
				})
			})
		})
	case *ast.PMagicWand:
		return flatMap(goA(a.Left), func(l in.Assertion) w[in.Assertion] {
			return mapW(goA(a.Right), func(r in.Assertion) in.Assertion { return in.NewMagicWand(l, r, src) })
		})
	case *ast.PAnd:
		return flatMap(goA(a.Left), func(l in.Assertion) w[in.Assertion] {
			return mapW(goA(a.Right), func(r in.Assertion) in.Assertion { return in.NewSepAnd(l, r, src) })
		})
	case *ast.PAccess:
		return flatMap(d.accessibleD(ctx, ti, a.Exp), func(e in.Accessible) w[in.Assertion] {
			return mapW(d.permissionD(ctx, ti, a.Perm), func(p in.Expr) in.Assertion { return in.NewAccess(e, p, src) })
		})
	case *ast.PPredicateAccess:
		return d.predicateCallD(ctx, ti, a.Pred, a.Perm)
	case *ast.PLet:
		return mapW(d.assertionD(ctx, ti, a.Exp), func(dOp in.Assertion) in.Assertion {
			lets := dOp
			for _, b := range backwards(d.letBindingsD(ctx, ti, a.Ass, src)) {
				lets = in.NewLet(b.left, b.right, lets, src)
			}
			return lets
		})
	case *ast.PMatchExp:
		return d.patternMatchAssD(ctx, ti, a, src)
	case *ast.PInvoke:
		// a predicate invocation corresponds to a predicate access with full permissions
		// register the full permission AST node in `info`'s position manager such that its meta information
		// is retrievable in predicateCallD
		perm := ast.Init(&ast.PFullPerm{})
		sourcebase.DupPos(d.loweringTreeRootPackage(ti).Positions.Positions, a, perm)
		return d.predicateCallD(ctx, ti, a, perm)
	case *ast.PForall:
		return mapW(quantifierD(d, ctx, ti, a.Vars, a.Triggers, a.Body, assertionQuantifierBody(d, ti)), func(q quantifierResult[in.Assertion]) in.Assertion {
			if exprBody, ok := q.body.(*in.ExprAssertion); ok {
				if q.sourceKnown{return in.NewExprAssertion(in.NewSourcePureForall(q.source,exprBody.Exp,src),src)}
                return in.NewExprAssertion(in.NewPureForall(q.vars, q.triggers, exprBody.Exp, src), src)
			}
			if q.sourceKnown{return in.NewSourceSepForall(q.source,q.body,src)}
            return in.NewSepForall(q.vars, q.triggers, q.body, src)
		})
	default:
		return mapW(d.exprD(ctx, ti, n), func(e in.Expr) in.Assertion { return in.NewExprAssertion(e, src) }) // a boolean expression
	}
}

// assertionQuantifierBody is the `go` argument of quantifierD for assertion bodies.
func assertionQuantifierBody(d *desugarer, ti info.TypeInfo) func(*functionContext, ast.PExpression) w[in.Assertion] {
	return func(bodyCtx *functionContext, body ast.PExpression) w[in.Assertion] { return d.assertionD(bodyCtx, ti, body) }
}

// predicateCallD mirrors `def predicateCallD(ctx, info)(n: PInvoke, perm: PExpression): Writer[in.Assertion]`.
func (d *desugarer) predicateCallD(ctx *functionContext, ti info.TypeInfo, n *ast.PInvoke, perm ast.PExpression) w[in.Assertion] {
	src := d.meta(n, ti)

	p, resolved := d.resolveLoweringPattern(ti, n)
	if !resolved {
		return mapW(d.exprD(ctx, ti, n), func(e in.Expr) in.Assertion { return in.NewExprAssertion(e, src) }) // a boolean expression
	}
	switch x := p.(type) {
	case *ap.PredicateCall:
		return flatMap(d.predicateCallAccD(ctx, ti, x, src), func(predAcc in.PredicateAccess) w[in.Assertion] {
			return mapW(d.permissionD(ctx, ti, perm), func(permD in.Expr) in.Assertion {
				return in.NewAccess(in.NewAccessiblePredicate(predAcc), permD, src)
			})
		})
	case *ap.PredExprInstance:
		return flatMap(d.exprD(ctx, ti, n.Base.(ast.PExpression)), func(base in.Expr) w[in.Assertion] {
			return flatMap(sequence(mapSlice(n.Args.Values(), func(arg ast.PExpression) w[in.Expr] { return d.exprD(ctx, ti, arg) })), func(args []in.Expr) w[in.Assertion] {
				implicitlyConvertedArgs := d.predicateArguments(x.Typ, args)
				predExprInstance := in.NewPredExprInstance(base, implicitlyConvertedArgs, src)
				return mapW(d.permissionD(ctx, ti, perm), func(permD in.Expr) in.Assertion {
					return in.NewAccess(in.NewAccessiblePredExpr(predExprInstance), permD, src)
				})
			})
		})
	default:
		return mapW(d.exprD(ctx, ti, n), func(e in.Expr) in.Assertion { return in.NewExprAssertion(e, src) }) // a boolean expression
	}
}

// predicateCallAccD mirrors `def predicateCallAccD(ctx, info)(p: ap.PredicateCall)(src: Meta): Writer[in.PredicateAccess]`.
func (d *desugarer) predicateCallAccD(ctx *functionContext, ti info.TypeInfo, p *ap.PredicateCall, src sourceMeta) w[in.PredicateAccess] {
	// getBuiltInPredType mirrors the local def: the FunctionT a built-in predicate symbol is typed with.
	getBuiltInPredType := func(pk ap.BuiltInPredicateKind) *st.FunctionT {
		abstractType := d.loweringBuiltinType(ti, pk.GetSymb().(st.BuiltInEntity).Tag())
        if d.scopedAttribution!=nil {
            var args st.ScopedSourceFrontendTypeVector
            switch base:=pk.(type) {
            case *ap.BuiltInPredicate:
                original,ok:=p.ScopedSourceArgs()
                if !ok{panic(scopedLoweringAttributionUnavailable{stage:"actual builtin PredicateCall argument Vector"})}
                args=st.ScopedSourceMapInvocationTypes(original,d.loweringExprTypeFunction(ti))
            case *ap.BuiltInReceivedPredicate:
                args=st.ScopedSourceTypeVector1(d.loweringExprType(ti,base.Recv))
            case *ap.BuiltInPredicateExpr:
                args=st.ScopedSourceTypeVector1(d.loweringSymbType(ti,base.Typ))
            default:
                panic(scopedLoweringAttributionUnavailable{stage:"actual builtin predicate kind"})
            }
            return d.loweringSourceBuiltinApply(abstractType,args,func()st.BuiltInMemberTag{return pk.GetSymb().(st.BuiltInEntity).Tag()})
        }
		var argsForTyping []st.Type
		switch base := pk.(type) {
		case *ap.BuiltInPredicate:
			argsForTyping = mapSlice(p.Args, d.loweringExprTypeFunction(ti))
		case *ap.BuiltInReceivedPredicate:
			argsForTyping = []st.Type{d.loweringExprType(ti, base.Recv)}
		case *ap.BuiltInPredicateExpr:
			argsForTyping = []st.Type{d.loweringSymbType(ti, base.Typ)}
		}
		util.ViolationCondition(d.loweringBuiltinDefined(abstractType, argsForTyping), func() string {
			return "cannot type built-in member " + builtinTagProductName(pk.GetSymb().(st.BuiltInEntity).Tag()) + " as it is not defined for arguments " + builtinTypeVectorString(argsForTyping)
		})
		return d.loweringBuiltinApply(abstractType, argsForTyping)
	}

    if d.scopedAttribution!=nil{
        return d.sourcePredicateCallAccD(ctx,ti,p,src,getBuiltInPredType)
    }

	// convertArgs mirrors the local def. args must not include the receiver in the case of received
	// predicates in order that the FunctionT corresponding to the given predicate symbol has the same
	// amount of parameters / parameter types
	convertArgs := func(args []in.Expr) []in.Expr {
		switch b := p.Predicate.(type) {
		case ap.BuiltInPredicateKind:
			return d.arguments(args, getBuiltInPredType(b).Args())
		case ap.Symbolic:
			s := b.GetSymb()
			if psym, isPred := s.(st.Predicate); isPred {
				return d.arguments(args, d.paramTypes(psym.Args(), psym.Context()))
			}
			util.Violation("expected a predicate symbol for a predicate call but got " + s.String())
			return nil
		default:
			util.Violation("unexpected predicate kind, got " + p.Predicate.String())
			return nil
		}
	}

	// not-yet implicitly converted args
	dArgs := mapSlice(p.Args, func(a ast.PExpression) in.Expr { return d.pureExprD(ctx, ti, a) })

	switch b := p.Predicate.(type) {
	case *ap.Predicate:
		fproxy := d.fpredicateProxy(b.Id, ti)
		return unit[in.PredicateAccess](in.NewFPredicateAccess(fproxy, convertArgs(dArgs), src))

	case *ap.ReceivedPredicate:
		dRecv := d.pureExprD(ctx, ti, b.Recv)
		dRecvWithPath := d.applyPatternMemberPathD(dRecv,b,b.Path,src)
		proxy := d.mpredicateUseProxyD(b.Id, ti)
		return unit[in.PredicateAccess](in.NewMPredicateAccess(dRecvWithPath, proxy, convertArgs(dArgs), src))

	case *ap.PredicateExpr:
		dRecvWithPath := d.applyPatternMemberPathD(dArgs[0],b,b.Path,src)
		proxy := d.mpredicateUseProxyD(b.Id, ti)
		return unit[in.PredicateAccess](in.NewMPredicateAccess(dRecvWithPath, proxy, convertArgs(dArgs[1:]), src))

	case *ap.PredExprInstance:
		util.Violation("this case should be handled somewhere else")
		return nil

	case *ap.ImplicitlyReceivedInterfacePredicate:
		proxy := d.mpredicateUseProxyD(b.Id, ti)
		recvType := d.typeD(b.Symb.ItfType(), theory.Receiver, src)
		return unit[in.PredicateAccess](in.NewMPredicateAccess(d.implicitThisD(recvType, src), proxy, convertArgs(dArgs), src))

	case *ap.BuiltInPredicate:
		convertedArgs := convertArgs(dArgs)
		fproxy := d.builtInFPredicateProxy(b.Symb.Tag(), exprTypes(convertedArgs), src)
		return unit[in.PredicateAccess](in.NewFPredicateAccess(fproxy, convertedArgs, src))

	case *ap.BuiltInReceivedPredicate:
		dRecv := d.pureExprD(ctx, ti, b.Recv)
		dRecvWithPath := d.applyPatternMemberPathD(dRecv,b,b.Path,src)
		convertedArgs := convertArgs(dArgs)
		proxy := d.builtInMPredicateProxy(b.Symb.Tag(), dRecvWithPath.GetTyp(), exprTypes(convertedArgs), src)
		return unit[in.PredicateAccess](in.NewMPredicateAccess(dRecvWithPath, proxy, convertedArgs, src))

	case *ap.BuiltInPredicateExpr:
		dRecvWithPath := d.applyPatternMemberPathD(dArgs[0],b,b.Path,src)
		convertedArgsWithoutRecv := convertArgs(dArgs[1:])
		// consists of the receiver type and the type of the converted arguments
		argTypes := exprTypes(append([]in.Expr{dArgs[0]}, convertedArgsWithoutRecv...))
		proxy := d.builtInMPredicateProxy(b.Symb.Tag(), dRecvWithPath.GetTyp(), argTypes, src)
		return unit[in.PredicateAccess](in.NewMPredicateAccess(dRecvWithPath, proxy, convertedArgsWithoutRecv, src))
	}
	util.Violation("unexpected predicate kind, got " + p.Predicate.String())
	return nil
}

// paramTypes maps a symbol's parameters to their symbolic types, as Scala's
// `arguments(symb: st.WithArguments, args)` does: `symb.args.map(param => symb.context.symbType(param.typ))`.
func (d *desugarer) paramTypes(params []ast.PParameter, ctx st.ExternalTypeInfo) []st.Type {
	c := contextInfo(ctx)
	out := make([]st.Type, 0, len(params))
	for _, p := range params {
		out = append(out, d.loweringSymbType(c, p.GetType()))
	}
	return out
}

// implicitThisD mirrors `def implicitThisD(p: in.Type)(src: Source.Parser.Info): in.Parameter.In`.
func (d *desugarer) implicitThisD(p in.Type, src sourceMeta) *in.ParameterIn {
	return in.NewParameterIn(d.nm.implicitThis, p.WithAddressability(theory.Receiver), src)
}

// accessibleD mirrors `def accessibleD(ctx, info)(acc: PExpression): Writer[in.Accessible]`.
func (d *desugarer) accessibleD(ctx *functionContext, ti info.TypeInfo, acc ast.PExpression) w[in.Accessible] {
	goE := func(e ast.PExpression) w[in.Expr] { return d.exprD(ctx, ti, e) }
	src := d.meta(acc, ti)

	if p, resolved := d.resolveLoweringPattern(ti, acc); resolved {
		switch x := p.(type) {
		case *ap.PredicateCall:
			return mapW(d.predicateCallAccD(ctx, ti, x, src), func(pa in.PredicateAccess) in.Accessible {
				return in.NewAccessiblePredicate(pa)
			})
		case *ap.PredExprInstance:
			return flatMap(goE(x.Base), func(base in.Expr) w[in.Accessible] {
				return mapW(sequence(mapSlice(x.Args, goE)), func(predInstArgs []in.Expr) in.Accessible {
					implicitlyConvertedArgs := d.predicateArguments(x.Typ, predInstArgs)
					return in.NewAccessiblePredExpr(in.NewPredExprInstance(base, implicitlyConvertedArgs, src))
				})
			})
		}
	}

	// Scala: `underlyingType(info.typ(acc)) match { case Single(ut: Type.PointerT) => ...; case Single(_: Type.SliceT) => ... }`
	argT := d.loweringExprType(ti, acc)
	ut, isSingle := st.Single.Unapply(d.underlyingSourceType(argT))
	switch u := ut.(type) {
	case st.PointerT:
		if !isSingle {
			break
		}
		// [[in.Accessible.Address]] represents '&'.
		// If there is no outermost '&', then adds '&*'.
		if ref, isRef := acc.(*ast.PReference); isRef {
			return mapW(d.addressableD(ctx, ti, ref.Operand), func(x in.Addressable) in.Accessible {
				return in.NewAccessibleAddress(addressableOp(x))
			})
		}
		return mapW(goE(acc), func(x in.Expr) in.Accessible {
			underlyingT := d.typeD(u.Elem(), theory.Reference, src)
			return in.NewAccessibleAddress(in.NewDeref(x, underlyingT, src))
		})
	case *st.SliceT:
		if !isSingle {
			break
		}
		return mapW(goE(acc), func(x in.Expr) in.Accessible { return in.NewAccessibleExprAccess(x) })
	case *st.MapT:
		if !isSingle {
			break
		}
		return mapW(goE(acc), func(x in.Expr) in.Accessible { return in.NewAccessibleExprAccess(x) })
	}
	util.Violation("expected pointer type or a predicate, but got " + argT.String())
	return nil
}

// addressableOp mirrors `def op: Location` of trait Addressable for the deref case used here.
func addressableOp(x in.Addressable) in.Location { return in.AddressableOp(x) }

// permissionD mirrors `def permissionD(ctx, info)(exp: PExpression): Writer[in.Expr]`.
func (d *desugarer) permissionD(ctx *functionContext, ti info.TypeInfo, exp ast.PExpression) w[in.Expr] {
	if res, ok := d.maybePermissionD(ctx, ti, exp); ok {
		return res
	}
	return d.exprD(ctx, ti, exp)
}

// maybePermissionD mirrors `def maybePermissionD(ctx, info)(exp: PExpression): Option[Writer[in.Expr]]`.
func (d *desugarer) maybePermissionD(ctx *functionContext, ti info.TypeInfo, exp ast.PExpression) (w[in.Expr], bool) {
	src := d.meta(exp, ti)
	goE := func(e ast.PExpression) w[in.Expr] { return d.exprD(ctx, ti, e) }

	switch e := exp.(type) {
	case *ast.PInvoke:
		resolved, hasPattern := d.resolveLoweringPattern(ti, e)
		if _, isConv := resolved.(*ap.Conversion); hasPattern && isConv {
			// the well-definedness checker ensures that there is exactly one argument
			return mapW(d.permissionD(ctx, ti, e.Args.Values()[0]), func(arg in.Expr) in.Expr {
				return in.NewConversion(in.NewPermissionT(theory.ConversionResult), arg, src)
			}), true
		}
		return w[in.Expr]{}, false
	case *ast.PFullPerm, *ast.PImplicitFullPerm:
		return unit[in.Expr](in.NewFullPerm(src)), true
	case *ast.PNoPerm:
		return unit[in.Expr](in.NewNoPerm(src)), true
	case *ast.PWildcardPerm:
		return unit[in.Expr](in.NewWildcardPerm(src)), true
	case *ast.PDiv:
		lT, rT := d.loweringExprType(ti, e.Left), d.loweringExprType(ti, e.Right)
		lInt, rInt := intKind(lT), intKind(rT)
		switch {
		case st.IsPermissionT(lT) && rInt != nil:
			return flatMap(d.permissionD(ctx, ti, e.Left), func(vl in.Expr) w[in.Expr] {
				return mapW(goE(e.Right), func(vr in.Expr) in.Expr { return in.NewPermDiv(vl, vr, src) })
			}), true
		case lInt != nil && rInt != nil:
			return flatMap(goE(e.Left), func(vl in.Expr) w[in.Expr] {
				return mapW(goE(e.Right), func(vr in.Expr) in.Expr { return in.NewFractionalPerm(vl, vr, src) })
			}), true
		default:
			util.Violation("This case should be unreachable, but got (" + lT.String() + "," + rT.String() + ")")
			return w[in.Expr]{}, false
		}
	case *ast.PNegation:
		return mapW(d.permissionD(ctx, ti, e.Operand), func(e in.Expr) in.Expr { return in.NewPermMinus(e, src) }), true
	case *ast.PAdd:
		return flatMap(d.permissionD(ctx, ti, e.Left), func(vl in.Expr) w[in.Expr] {
			return mapW(d.permissionD(ctx, ti, e.Right), func(vr in.Expr) in.Expr { return in.NewPermAdd(vl, vr, src) })
		}), true
	case *ast.PSub:
		return flatMap(d.permissionD(ctx, ti, e.Left), func(vl in.Expr) w[in.Expr] {
			return mapW(d.permissionD(ctx, ti, e.Right), func(vr in.Expr) in.Expr { return in.NewPermSub(vl, vr, src) })
		}), true
	case *ast.PMul:
		return flatMap(goE(e.Left), func(vl in.Expr) w[in.Expr] {
			return mapW(d.permissionD(ctx, ti, e.Right), func(vr in.Expr) in.Expr { return in.NewPermMul(vl, vr, src) })
		}), true
	default:
		// `case x if info.typ(x).isInstanceOf[IntT] => ...`: an IntLit-typed permission literal
		// becomes `IntLit(1)/IntLit(1)`-denominated, i.e. FractionalPerm(e, 1).
		if intKind(d.loweringExprType(ti, exp)) != nil {
			return mapW(goE(exp), func(e in.Expr) in.Expr {
				return in.NewFractionalPerm(e, in.NewIntLit(big.NewInt(1), util.UnboundedInteger, util.Decimal, src), src)
			}), true
		}
		return w[in.Expr]{}, false
	}
}

// intKind returns the integer kind of a source type, or nil if it is not an IntT.
func intKind(t st.Type) *util.IntegerKind {
	if it, ok := t.(*st.IntT); ok {
		k := it.Kind()
		return &k
	}
	return nil
}

// triggerD mirrors `def triggerD(ctx, info)(trigger: PTrigger): Writer[in.Trigger]`.
func (d *desugarer) triggerD(ctx *functionContext, ti info.TypeInfo, trigger *ast.PTrigger) w[*in.Trigger] {
	src := d.meta(trigger, ti)
    if d.scopedAttribution!=nil{
        exps:=trigger.Exps
        writers:=make([]w[in.TriggerExpr],exps.Len())
        for i:=range writers{writers[i]=d.triggerExprD(ctx,ti,exps.At(i))}
        exprs:=sourceLiteralDSequence(sourceLiteralDVectorFromMap(writers))
        return mapW(exprs,func(es sourceLiteralDVector[in.TriggerExpr])*in.Trigger{return in.NewSourceTrigger(es.source,src)})
    }
	exprs := sequence(mapSlice(trigger.Exps.Values(), func(e ast.PExpression) w[in.TriggerExpr] { return d.triggerExprD(ctx, ti, e) }))
	return mapW(exprs, func(es []in.TriggerExpr) *in.Trigger { return in.NewTrigger(es, src) })
}

// triggerExprD mirrors `def triggerExprD(ctx, info)(triggerExp: PExpression): Writer[in.TriggerExpr]`.
func (d *desugarer) triggerExprD(ctx *functionContext, ti info.TypeInfo, triggerExp ast.PExpression) w[in.TriggerExpr] {
	resolved, hasPattern := d.resolveLoweringPattern(ti, triggerExp)
	if x, isPredCall := resolved.(*ap.PredicateCall); hasPattern && isPredCall {
		return mapW(d.predicateCallAccD(ctx, ti, x, d.meta(triggerExp, ti)), func(pa in.PredicateAccess) in.TriggerExpr {
			return in.NewAccessiblePredicate(pa)
		})
	}
	return mapW(d.exprD(ctx, ti, triggerExp), func(e in.Expr) in.TriggerExpr { return e.(in.TriggerExpr) })
}
