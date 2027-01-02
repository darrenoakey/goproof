// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Desugar.scala:91-145,449-456,3369-3373,3419,3444,3516,3578,3906-3970.
// Dormant exact local callable/predicate registrations and source Map
// collection phases. The LookupTable constructor, ordinary paths and
// scoped lowering entry remain untouched.
package desugar

import (
	in "gobra-direct/ast/ast_internal"
	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	"gobra-direct/frontend/info"
	"gobra-direct/frontend/info/implementation"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/viper/deps/scalachamp"
	"gobra-direct/util"
)

// The actual local Map values are these concrete case-class references.
// HashMap.updated tests AnyRef.eq on duplicate values; structural case
// equality (or equivalent displayed member names) is not identity.
func scopedLocalMethodMemberAdmitted(v in.MethodMember) bool {
	switch x := v.(type) {
	case *in.Method:
		return x != nil
	case *in.PureMethod:
		return x != nil
	}
	return false
}
func scopedLocalFunctionMemberAdmitted(v in.FunctionMember) bool {
	switch x := v.(type) {
	case *in.Function:
		return x != nil
	case *in.PureFunction:
		return x != nil
	}
	return false
}
// Each Desugarer has its own six var Map.empty values. Scala Map value
// covariance lets the source narrow local Map pass directly to LookupTable
// and later ++ built-ins without rebuilding its representation. Retain
// the corresponding broader value carrier from allocation in Go; only
// the narrow actual source local registration inputs can write it below.
// A new holder
// retains the actual desugarer and request generation/scope; no constructor
// binds it yet. Persistent map values retain their source compact/CHAMP
// factories and representative rules through every update.
type scopedLocalMemberMaps struct {
	desugarer    *desugarer
	attribution  *scopedLoweringAttribution
	owner        *implementation.TypeInfoImpl
	scope        *sourcebase.AttributeScope
	generation   *info.ScopedTypeInfoGenerationID
	methods      scalachamp.Map[*in.MethodProxy, in.MethodLikeMember]
	functions    scalachamp.Map[*in.FunctionProxy, in.FunctionLikeMember]
	mpredicates  scalachamp.Map[*in.MPredicateProxy, in.MPredicateLikeMember]
	fpredicates  scalachamp.Map[*in.FPredicateProxy, in.FPredicateLikeMember]
	funcLiterals scalachamp.Map[*in.FunctionLitProxy, in.FunctionLitLike]
	aliases      scalachamp.Map[*in.ScopedSourceProofAliasKey, *in.FPredicateProxy]
}

func scopedMemberEmpty[K, V any](ops *scalachamp.MapOps[K, V], known bool) scalachamp.Map[K, V] {
	if !known {
		panic(scopedLoweringAttributionUnavailable{stage: "local member Map operations"})
	}
	m, known := scalachamp.EmptyMap(ops, scalachamp.SmallMapFactory)
	if !known {
		panic(scopedLoweringAttributionUnavailable{stage: "local member Map.empty"})
	}
	return m
}
func newScopedLocalMemberMaps(d *desugarer) *scopedLocalMemberMaps {
	if d == nil || d.scopedAttribution == nil {
		panic(scopedLoweringAttributionUnavailable{stage: "local member maps scope"})
	}
	a := d.scopedAttribution
	owner := a.owner(d.info)
	return &scopedLocalMemberMaps{
		desugarer: d, attribution: a, owner: owner, scope: a.scope, generation: a.generation,
		methods:      scopedMemberEmpty(in.SourceMethodMapOps(),true),
		functions:    scopedMemberEmpty(in.SourceFunctionMapOps(),true),
		mpredicates:  scopedMemberEmpty(in.SourceMPredicateMapOps(),true),
		fpredicates:  scopedMemberEmpty(in.SourceFPredicateMapOps(),true),
		funcLiterals: scopedMemberEmpty(in.SourceFunctionLitMapOps(),true),
		aliases:      scopedMemberEmpty(in.SourceProofAliasMapOps(),true),
	}
}
func (m *scopedLocalMemberMaps) matches(d *desugarer) bool {
	if m == nil || d == nil || m.desugarer != d || m.owner == nil || d.scopedAttribution == nil {
		return false
	}
	a := d.scopedAttribution
	return m.attribution == a && m.scope == a.scope && m.generation == a.generation && m.owner == a.owner(d.info)
}
func (m *scopedLocalMemberMaps) require(d *desugarer) {
	if !m.matches(d) {
		panic(scopedLoweringAttributionUnavailable{stage: "local member maps owner"})
	}
}
func scopedMemberPut[K, V any](m *scalachamp.Map[K, V], key K, value V) {
	next, known := m.Updated(key, value)
	if !known {
		panic(scopedLoweringAttributionUnavailable{stage: "local member Map.updated"})
	}
	*m = next
}

// Desugar.scala:3906-3970 actual registration call orders. Method and
// function body first, then their separate actual proxy call. Predicates
// do the proxy call first, then lower the member. Closure specs preserve
// both metadata calls, original pure/impure branch and constructor args.
// No ordinary string-key registration is selected.
func (m *scopedLocalMemberMaps) registerMethod(d *desugarer, decl *ast.PMethodDecl) in.MethodMember {
	m.require(d)
	method := d.methodD(decl)
	proxy := d.methodProxyD(decl, d.info)
	if !scopedLocalMethodMemberAdmitted(method) {
		panic(scopedLoweringAttributionUnavailable{stage: "local method concrete member"})
	}
	scopedMemberPut[*in.MethodProxy, in.MethodLikeMember](&m.methods, proxy, method)
	return method
}
func (m *scopedLocalMemberMaps) registerFunction(d *desugarer, decl *ast.PFunctionDecl) ast.SourceAstOption[in.FunctionMember] {
	m.require(d)
	if decl.Id.Name == util.InitFuncName {
		return ast.NewSourceAstNone[in.FunctionMember]()
	} // original None
	fn := d.functionD(decl)
	proxy := d.functionProxyD(decl, d.info)
	if !scopedLocalFunctionMemberAdmitted(fn) {
		panic(scopedLoweringAttributionUnavailable{stage: "local function concrete member"})
	}
	scopedMemberPut[*in.FunctionProxy, in.FunctionLikeMember](&m.functions, proxy, fn)
	return ast.NewSourceAstSome[in.FunctionMember](fn)
}
func (m *scopedLocalMemberMaps) registerClosureSpec(d *desugarer, decl *ast.PClosureSpecDecl) in.FunctionMember {
	m.require(d)
	proxy := in.NewFunctionProxy(d.idName(decl.Id, d.info), d.meta(decl, d.info))
	fsrc := d.meta(decl, d.info)
	ctx := emptyFunctionContext().copyWith(dummyReturn(fsrc))
	var spec in.FunctionMember
	if decl.Spec.IsPure {
		f := d.pureFunctionMemberOrLitD(decl, fsrc, ctx, d.info)
        if f.source==nil{panic(scopedLoweringAttributionUnavailable{stage:"actual pure closure specification source fields"})}
        fields:=f.source.memberFields()
        // Original closure spec constructor independently uses None
        // and false, not the translated function's body/opaque field.
        fields.Body=ast.NewSourceAstNone[in.Expr]()
        spec=in.NewSourcePureFunction(proxy,fields,false,fsrc)
	} else {
		f := d.functionMemberOrLitD(decl, fsrc, ctx)
		spec = in.NewFunction(proxy, f.args, f.results, f.pres, f.posts, f.terminationMeasures, f.backendAnnotations, nil, fsrc)
	}
	if !scopedLocalFunctionMemberAdmitted(spec) {
		panic(scopedLoweringAttributionUnavailable{stage: "local function concrete member"})
	}
	scopedMemberPut[*in.FunctionProxy, in.FunctionLikeMember](&m.functions, proxy, spec)
	return spec
}
func (m *scopedLocalMemberMaps) registerMPredicate(d *desugarer, decl *ast.PMPredicateDecl) *in.MPredicate {
	m.require(d)
	proxy := d.mpredicateProxyD(decl, d.info)
	member := d.mpredicateD(decl)
	if member == nil {
		panic(scopedLoweringAttributionUnavailable{stage: "local method predicate concrete member"})
	}
	scopedMemberPut[*in.MPredicateProxy, in.MPredicateLikeMember](&m.mpredicates, proxy, member)
	return member
}
func (m *scopedLocalMemberMaps) registerFPredicate(d *desugarer, decl *ast.PFPredicateDecl) *in.FPredicate {
	m.require(d)
	proxy := d.fpredicateProxyD(decl, d.info)
	member := d.fpredicateD(decl)
	if member == nil {
		panic(scopedLoweringAttributionUnavailable{stage: "local function predicate concrete member"})
	}
	scopedMemberPut[*in.FPredicateProxy, in.FPredicateLikeMember](&m.fpredicates, proxy, member)
	return member
}
func (m *scopedLocalMemberMaps) registerFunctionLit(d *desugarer, ctx *functionContext, ti info.TypeInfo, lit *ast.PFunctionLit) w[in.Expr] {
	m.require(d)
	var f in.FunctionLitLike
	if lit.Decl.Spec.IsPure {
		f = d.pureFunctionLitD(ctx, ti, lit)
	} else {
		f = d.functionLitD(ctx, lit)
	}
	// Actual fLit.name reference after construction, not a new proxy.
	if !in.SourceFunctionLitAdmitted(f) {
		panic(scopedLoweringAttributionUnavailable{stage: "local function literal concrete member"})
	}
	scopedMemberPut(&m.funcLiterals, f.GetName(), f)
	return unit[in.Expr](f)
}

// Source registerInterface already constructed the concrete member and its
// proxy. Its registration precedes AdditionalMembers.addMember for each
// occurrence, not one batched map mutation after both source loops.
func (m *scopedLocalMemberMaps) registerInterfacePredicate(d *desugarer, proxy *in.MPredicateProxy, member *in.MPredicate) {
	m.require(d)
	if member == nil {
		panic(scopedLoweringAttributionUnavailable{stage: "local method predicate concrete member"})
	}
	scopedMemberPut[*in.MPredicateProxy, in.MPredicateLikeMember](&m.mpredicates, proxy, member)
	d.addMember(member)
}
func (m *scopedLocalMemberMaps) registerInterfaceMethod(d *desugarer, proxy *in.MethodProxy, member in.MethodMember) {
	m.require(d)
	if !scopedLocalMethodMemberAdmitted(member) {
		panic(scopedLoweringAttributionUnavailable{stage: "local interface method concrete member"})
	}
	scopedMemberPut[*in.MethodProxy, in.MethodLikeMember](&m.methods, proxy, member)
	d.addMember(member)
}

// Actual dSubT and dSuperT have already been computed by the source proof
// caller. Each alias resolves in source order before the predicate proxy
// computation; its exact Tuple3 key carries the two actual internal types.
func (m *scopedLocalMemberMaps) registerImplementationProofAliases(d *desugarer, decl *ast.PImplementationProof, ti info.TypeInfo, sub in.Type, super *in.InterfaceT) {
	m.require(d)
	for _, al := range decl.Alias.Values() {
		pat, _ := d.resolveLoweringPattern(ti, al.Right)
		p, ok := pat.(*ap.Predicate)
		if !ok {
			util.Violation("Right-hand side of an predicate assignment in an implementation proof must be a predicate")
		}
		key := in.NewScopedSourceProofAliasKey(sub, super, al.Left.Name)
		proxy := d.fpredicateProxyD(p.Symb.Decl, contextInfo(p.Symb.Context()).GetTypeInfo())
		scopedMemberPut(&m.aliases, key, proxy)
	}
}

// combineTableField's source desugarers.flatMap(f).toMap. First complete
// source field-map traversal across all desugarers in the caller's actual
// main-then-imported order, then invoke the generic Map builder. A map
// group is not concatenated via Go iteration or source HashMap shortcut.
// The outer constructor's field evaluation sequence is lead-owned.
func scopedCombineLocalMemberField[K, V any](owners []*scopedLocalMemberMaps, a *scopedLoweringAttribution,
	field func(*scopedLocalMemberMaps) scalachamp.Map[K, V], ops *scalachamp.MapOps[K, V]) (scalachamp.Map[K, V], bool) {
	var zero scalachamp.Map[K, V]
	if a == nil || a.scope == nil || a.generation == nil || field == nil || ops == nil {
		return zero, false
	}
	entries := make([]scalachamp.MapEntry[K, V], 0)
	for _, owner := range owners {
		if owner == nil || owner.attribution != a || owner.scope != a.scope || owner.generation != a.generation || !owner.matches(owner.desugarer) {
			return zero, false
		}
		if !field(owner).Each(func(entry scalachamp.MapEntry[K, V]) bool { entries = append(entries, entry); return true }) {
			return zero, false
		}
	}
	builder, known := scalachamp.NewMapBuilder(ops, scalachamp.SmallMapFactory)
	if !known || !builder.AddEntries(entries) {
		return zero, false
	}
	return builder.Result(), true
}

// Original combinedMethods.values ++ combinedMPredicates.values: methods
// before predicates, each in its actual retained source map traversal.
// This occurs before adding any globally deduplicated built-ins to tables.
func scopedLocalMemberProxyDeclarations(methods scalachamp.Map[*in.MethodProxy, in.MethodLikeMember],
	predicates scalachamp.Map[*in.MPredicateProxy, in.MPredicateLikeMember]) ([]in.Member, bool) {
	decls := make([]in.Member, 0, methods.Len()+predicates.Len())
	if !methods.Each(func(e scalachamp.MapEntry[*in.MethodProxy, in.MethodLikeMember]) bool {
		decls = append(decls, e.Value)
		return true
	}) ||
		!predicates.Each(func(e scalachamp.MapEntry[*in.MPredicateProxy, in.MPredicateLikeMember]) bool {
			decls = append(decls, e.Value)
			return true
		}) {
		return nil, false
	}
	return decls, true
}
