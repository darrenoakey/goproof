// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/combinators/TypeEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.
//
// Translation notes (behaviour preserved):
//   - Scala `trait TypeEncoding extends Generator` becomes a Go interface, because the landed
//     consumers use it nominally (translator/context: `typeEncoding combinators.TypeEncoding`,
//     `[]combinators.TypeEncoding{...}`; sibling encodings: `var _ combinators.LeafTypeEncoding = ...`).
//     Every curried Scala method `def x(ctx: Context): X ==> Y` becomes `X(ctx) rt.PF[X, Y]`, except
//     `typ`, which becomes util.PartialFunction so that `typ(ctx).isDefinedAt(t)` never runs its body.
//   - The trait's concrete method bodies live on TypeEncodingImpl, which implements TypeEncoding.
//     An embedding encoding delegates to the Scala super implementation through its embedded
//     TypeEncoding value; Scala `default(super.X(ctx)){case ...}` is encoded with `rt.OrElse(newCases, superHook(ctx))`, keeping new cases first.
//   - Scala super implementations guard on the OVERRIDDEN `typ(ctx).isDefinedAt(t)`. Go embedding
//     does not dispatch virtually, so TypeEncodingImpl.Self holds the outermost encoding; the
//     guards consult Self.Typ(ctx), falling back to the receiver itself when Self is nil.
//     Scala `self` calls inside the trait (e.g. `variable(ctx)(v)`, `addressFootprint(ctx)(...)`)
//     are likewise routed through the receiver (they are virtual in Scala as well).
//   - Scala `type Extension[X] = X => X` becomes `type Extension[X any] = func(X) X`; an
//     `X ==> Extension[Y]` is `rt.PF[X, Extension[Y]]`.
//   - Scala `final def` methods are interface methods whose only implementation is on TypeEncodingImpl.
//   - Scala `protected` members are exported (Go cannot express protected access across packages).
//   - Scala `in.X ==> Y` with a tuple domain takes the tuple types rt.Tuple3[in.Assignee, in.Expr, in.Node], rt.Tuple3[in.Expr, in.Expr, in.Node],
//     rt.Tuple2[in.Expr, in.Node] and rt.Tuple2[in.Location, in.Expr] that the sibling encodings already use.
//   - The Scala `default(dflt)(f)` helper is `rt.OrElse(f, dflt)`; verified across 53 current Go hook sites. `util.Default` has no live Go callers.
//   - The Scala context-scoped patterns `ctx.*` and `ctx.ZeroSize()` are translated here (matchStar,
//     matchZeroSize) over the consumer-side Context interface, exactly as TypePatterns.scala defines
//     them, because this package cannot import translator/context (context imports combinators).
//   - Scala `lhs == rhs` on internal nodes is structural case-class equality, which ignores the
//     second parameter list (the source info); nodesEqual compares constructor arguments likewise.
//   - Shared field access uses the canonical Context.Field component through its narrow interface.
//   - Scala `Source(info)` on a Silver error source is reporting.Source, as in
//     translator/util/viper_writer.go.
//
// Integration dependencies: translator/util must supply the partial-function,
// tuple and Either APIs and share the flat Silver ABI with this package.
// Internal AST metadata must carry Silver Position, Info and ErrorTrafo values.
package combinators

import (
	"math/big"
	"reflect"

	in "gobra-direct/ast/ast_internal"
	itheory "gobra-direct/ast/ast_internal/theory"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/translator/library"
	"gobra-direct/translator/library/fields"
	"gobra-direct/translator/library/fixpoints"
	"gobra-direct/translator/library/unknowns"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// Extension is Scala `type Extension[X] = X => X`: it transforms the result of an encoding.
type Extension[X any] = func(X) X

// FreshNameIterator mirrors Scala trait Context.FreshNameIterator extends Iterator[String]. It is an
// alias of util.FreshNameSource, because Go interface satisfaction needs identical return types:
// this way a Context also satisfies util.CodeContext. translator/context aliases this name in turn.
type FreshNameIterator = util.FreshNameSource

// Context is the consumer-side (narrow subset) view of translator/context.Context used by this
// package. It is declared here (not imported) because translator/context imports this package
// (context -> combinators), so importing it back would create a cycle. Go interface satisfaction is
// structural: *context.ContextImpl satisfies Context once its Variable takes in.BodyVar (in.BodyVar is
// an interface in the landed AST and every caller passes a *in.LocalVar value; a *in.BodyVar parameter
// could not accept any of them) and FreshNames returns the shared combinators.FreshNameIterator type
// (identical return types are required).
type Context interface {
	// components
	Field() fields.Fields
	Fixpoint() fixpoints.Fixpoint
	UnknownValue() unknowns.UnknownValues

	// translator (delegates to the enclosing TypeEncoding)
	Variable(x in.BodyVar) *vpr.LocalVarDecl
	Method(x in.Member) util.MemberWriter[*vpr.Method]
	Function(x in.Member) util.MemberWriter[*vpr.Function]
	Predicate(x in.Member) util.MemberWriter[*vpr.Predicate]
	Assignment(x in.Assignee, rhs in.Expr, src in.Node) util.CodeWriter[vpr.Stmt]
	Equal(lhs, rhs in.Expr, src in.Node) util.CodeWriter[vpr.Exp]
	Expression(x in.Expr) util.CodeWriter[vpr.Exp]
	Reference(x in.Location) util.CodeWriter[vpr.Exp]
	Typ(x in.Type) vpr.Type

	// lookup
	Table() in.LookupTable
	LookupDefinedT(t *in.DefinedT) in.Type

	// fresh variable counter
	FreshNames() FreshNameIterator
}

// TypeEncoding mirrors trait viper.gobra.translator.encodings.combinators.TypeEncoding extends Generator.
// Every method corresponds to a Scala `def x(ctx: Context): X ==> Y`; the returned partial function
// is applied with util.MustApply (total application) or tested directly. Typ, Variable and TriggerExpr return
// util.PartialFunction: guards use IsDefinedAt and total application uses Apply.
type TypeEncoding interface {
	library.Generator

	Typ(ctx Context) util.PartialFunction[in.Type, vpr.Type]
	Variable(ctx Context) util.PartialFunction[in.BodyVar, *vpr.LocalVarDecl]
	Member(ctx Context) rt.PF[in.Member, util.MemberWriter[[]vpr.Member]]
	Method(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Method]]
	Function(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Function]]
	Predicate(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Predicate]]
	GlobalVarDeclaration(ctx Context) rt.PF[in.Member, util.MemberWriter[[]*vpr.Function]]
	VarPrecondition(ctx Context) rt.PF[*in.ParameterIn, util.MemberWriter[vpr.Exp]]
	VarPostcondition(ctx Context) rt.PF[*in.ParameterOut, util.MemberWriter[vpr.Exp]]
	Initialization(ctx Context) rt.PF[in.Location, util.CodeWriter[vpr.Stmt]]
	Allocate(ctx Context) rt.PF[in.Location, util.CodeWriter[vpr.Stmt]]
	Assignment(ctx Context) rt.PF[rt.Tuple3[in.Assignee, in.Expr, in.Node], util.CodeWriter[vpr.Stmt]]
	Equal(ctx Context) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]]
	GoEqual(ctx Context) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]]
	Low(ctx Context) rt.PF[rt.Tuple2[in.Expr, in.Node], util.CodeWriter[vpr.Exp]]
	Expression(ctx Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]]
	TriggerExpr(ctx Context) util.PartialFunction[in.TriggerExpr, util.CodeWriter[vpr.Exp]]
	Assertion(ctx Context) rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]]
	Invariant(ctx Context) rt.PF[in.Assertion, util.Pair[util.CodeWriter[util.Unit], vpr.Exp]]
	Precondition(ctx Context) rt.PF[in.Assertion, util.MemberWriter[vpr.Exp]]
	Postcondition(ctx Context) rt.PF[in.Assertion, util.MemberWriter[vpr.Exp]]
	Reference(ctx Context) rt.PF[in.Location, util.CodeWriter[vpr.Exp]]
	Value(ctx Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]]
	AddressFootprint(ctx Context) rt.PF[rt.Tuple2[in.Location, in.Expr], util.CodeWriter[vpr.Exp]]
	IsComparable(ctx Context) rt.PF[in.Expr, util.Either[bool, util.CodeWriter[vpr.Exp]]]
	Statement(ctx Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]]

	BuiltInMethod(ctx Context) rt.PF[*in.BuiltInMethod, in.MethodMember]
	BuiltInFunction(ctx Context) rt.PF[*in.BuiltInFunction, in.FunctionMember]
	BuiltInFPredicate(ctx Context) rt.PF[*in.BuiltInFPredicate, *in.FPredicate]
	BuiltInMPredicate(ctx Context) rt.PF[*in.BuiltInMPredicate, *in.MPredicate]

	// extensions and final encodings
	ExtendMethod(ctx Context) rt.PF[in.Member, Extension[util.MemberWriter[*vpr.Method]]]
	ExtendFunction(ctx Context) rt.PF[in.Member, Extension[util.MemberWriter[*vpr.Function]]]
	ExtendPredicate(ctx Context) rt.PF[in.Member, Extension[util.MemberWriter[*vpr.Predicate]]]
	ExtendGlobalVarDeclaration(ctx Context) rt.PF[in.Member, Extension[util.MemberWriter[[]*vpr.Function]]]
	ExtendExpression(ctx Context) rt.PF[in.Expr, Extension[util.CodeWriter[vpr.Exp]]]
	ExtendAssertion(ctx Context) rt.PF[in.Assertion, Extension[util.CodeWriter[vpr.Exp]]]
	ExtendStatement(ctx Context) rt.PF[in.Stmt, Extension[util.CodeWriter[vpr.Stmt]]]

	FinalMethod(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Method]]
	FinalFunction(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Function]]
	FinalPredicate(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Predicate]]
	// FinalGlobalVarDeclatarion keeps the Scala spelling (finalGlobalVarDeclatarion).
	FinalGlobalVarDeclatarion(ctx Context) rt.PF[in.Member, util.MemberWriter[[]*vpr.Function]]
	FinalExpression(ctx Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]]
	FinalAssertion(ctx Context) rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]]
	FinalStatement(ctx Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]]
}

// TypeEncodingImpl carries the concrete method bodies of the Scala trait TypeEncoding.
// Self is the outermost encoding whose overridden Typ supplies `typ(ctx).isDefinedAt(_)`;
// when Self is nil the receiver's own Typ is used.
type TypeEncodingImpl struct {
	Self TypeEncoding
    sourceCausedBy bool // selected only by actual source FinalTypeEncoding
}

// self returns the encoding whose virtual methods the trait bodies call.
func (s *TypeEncodingImpl) self() TypeEncoding {
	if s.Self != nil {
		return s.Self
	}
	return s
}

// metaOf unpacks Scala `val (pos, info, errT) = n.vprMeta`.
func metaOf(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	meta := in.Meta(n)
	return meta.Position, meta.Info, meta.ErrorTrafo
}

// underlyingType is Scala TypePatterns.underlyingType(typ)(ctx), @tailrec.
func underlyingType(ctx Context, typ in.Type) in.Type {
	for {
		t, ok := typ.(*in.DefinedT)
		if !ok {
			return typ
		}
		typ = ctx.LookupDefinedT(t)
	}
}

// matchStar is Scala pattern `ctx.*(t)`: T for a (underlying) pointer type *T.
func matchStar(ctx Context, arg in.Type) (in.Type, bool) {
	if t, ok := underlyingType(ctx, arg).(*in.PointerT); ok {
		return t.T, true
	}
	return nil, false
}

// matchZeroSize is Scala pattern `ctx.ZeroSize()`: isZeroSize(underlyingType(arg)(ctx))(ctx.table).
func matchZeroSize(ctx Context, arg in.Type) bool {
    // TypePatterns.ZeroSize evaluates underlyingType(arg)(ctx)
    // before evaluating the following implicit(ctx.table) argument.
    underlying:=underlyingType(ctx,arg)
    table:=ctx.Table()
    return itheory.IsZeroSize(underlying,&table)
}

// nodesEqual is Scala structural case-class `==` on internal nodes (see translation notes).
func nodesEqual(x, y in.Node) bool {
	return structurallyEqual(reflect.ValueOf(x), reflect.ValueOf(y))
}

// structurallyEqual compares two values as Scala compares case-class instances: same class and
// pairwise equal constructor arguments. The source information of a node is in the second
// parameter list, and marker embeddings are not constructor arguments, so both are ignored.
func structurallyEqual(x, y reflect.Value) bool {
	if !x.IsValid() || !y.IsValid() {
		return x.IsValid() == y.IsValid()
	}
	if x.Type() != y.Type() {
		return false
	}
    if x.CanInterface(){
        if fields,ok:=x.Interface().(in.SourceStructFieldsVector);ok{
            same,known:=in.SourceStructFieldsVectorEqual(fields,y.Interface().(in.SourceStructFieldsVector))
            if !known{panic("source StructT.fields Vector equality unavailable")}
            return same
        }
        if m,ok:=x.Interface().(in.SourceIndexedExprMap);ok{
            same,known:=in.ScopedSourceIndexedExprMapEqual(m,y.Interface().(in.SourceIndexedExprMap))
            if !known{panic("source indexed expression Map equality unavailable")}
            return same
        }
        if m,ok:=x.Interface().(in.SourceClosureParamMap);ok{
            same,known:=in.ScopedSourceClosureParamMapEqual(m,y.Interface().(in.SourceClosureParamMap))
            if !known{panic("source ClosureSpec parameter Map equality unavailable")}
            return same
        }
    }
	switch x.Kind() {
	case reflect.Interface:
		return structurallyEqual(x.Elem(), y.Elem())
	case reflect.Pointer:
		if x.Pointer() == y.Pointer() {
			return true
		}
		if x.IsNil() || y.IsNil() {
			return false
		}
		if i, ok := x.Interface().(*big.Int); ok {
			return i.Cmp(y.Interface().(*big.Int)) == 0
		}
		return structurallyEqual(x.Elem(), y.Elem())
	case reflect.Struct:
		for i := 0; i < x.NumField(); i++ {
			f := x.Type().Field(i)
			// KeyOrder records the iteration order of a Scala Map, which Map equality ignores.
			if !f.IsExported() || f.Anonymous || f.Name == "Info" || f.Name == "KeyOrder" {
				continue
			}
			if !structurallyEqual(x.Field(i), y.Field(i)) {
				return false
			}
		}
		return true
	case reflect.Slice, reflect.Array:
		if x.Len() != y.Len() {
			return false
		}
		for i := 0; i < x.Len(); i++ {
			if !structurallyEqual(x.Index(i), y.Index(i)) {
				return false
			}
		}
		return true
	case reflect.Map:
		if x.Len() != y.Len() {
			return false
		}
		// combinators/TypeEncoding.scala `lhs == rhs`: a Scala Map compares its keys by value, whereas
		// the *big.Int keys of the literals are distinct Go pointers.
		for _, k := range x.MapKeys() {
			v := y.MapIndex(k)
			if !v.IsValid() {
				for _, l := range y.MapKeys() {
					if structurallyEqual(k, l) {
						v = y.MapIndex(l)
						break
					}
				}
			}
			if !v.IsValid() || !structurallyEqual(x.MapIndex(k), v) {
				return false
			}
		}
		return true
	default:
		return x.Interface() == y.Interface()
	}
}

// WithSrc adds source information to a node without source information
// (Scala protected def withSrc[T](node: (vpr.Position, vpr.Info, vpr.ErrorTrafo) => T, src: in.Node): T).
// Exported because Scala `protected` members are exported for Go package access.
func WithSrc[T any](node func(vpr.Position, vpr.Info, vpr.ErrorTrafo) T, src in.Node) T {
	pos, info, errT := metaOf(src)
	return node(pos, info, errT)
}

// WithSrcCtx is the second Scala overload
// withSrc[T](node: (vpr.Position, vpr.Info, vpr.ErrorTrafo) => Context => T, src: in.Node, ctx: Context): T.
func WithSrcCtx[T any](node func(vpr.Position, vpr.Info, vpr.ErrorTrafo) func(Context) T, src in.Node, ctx Context) T {
	pos, info, errT := metaOf(src)
	return node(pos, info, errT)(ctx)
}

// Finalize is Generator.finalize: the Scala trait inherits the empty default.
func (*TypeEncodingImpl) Finalize(func(vpr.Member)) {}

// Typ translates a type into a Viper type. Every implementation should encode at least one type or
// be a subclass of Encoding. The Scala trait declares it abstract; an embedding encoding overrides
// it. When Self is set, the outermost encoding's Typ is returned so that super guards see it.
func (s *TypeEncodingImpl) Typ(ctx Context) util.PartialFunction[in.Type, vpr.Type] {
	if s.Self != nil {
		return s.Self.Typ(ctx)
	}
	return util.EmptyPartialFunction[in.Type, vpr.Type]()
}

// Variable translates variables that have the scope of a code body. Returns the encoded Viper
// variables. As the default encoding, returns a local var with the argument name and the
// translated type.
//
// TypeEncoding.scala:40–45. The case literal evaluates the virtual typ
// factory in the guard and again after vprMeta in the successful body.
// Constructing the partial function does not evaluate the factory.
func (s *TypeEncodingImpl) Variable(ctx Context) util.PartialFunction[in.BodyVar, *vpr.LocalVarDecl] {
    return &variablePartialFunction{s:s,ctx:ctx}
}

type variablePartialFunction struct {
    s *TypeEncodingImpl
    ctx Context
}

func (p *variablePartialFunction) IsDefinedAt(v in.BodyVar) bool {
    return p.s.self().Typ(p.ctx).IsDefinedAt(v.GetTyp())
}

func (p *variablePartialFunction) ApplyOrElse(v in.BodyVar, fallback func(in.BodyVar) *vpr.LocalVarDecl) *vpr.LocalVarDecl {
    if !p.IsDefinedAt(v) { return fallback(v) }
    pos,info,errT:=metaOf(v)
    t:=p.s.self().Typ(p.ctx).Apply(v.GetTyp())
    return vpr.NewLocalVarDecl(v.Id_(),t,pos,info,errT)
}

func (p *variablePartialFunction) Apply(v in.BodyVar) *vpr.LocalVarDecl {
    return p.ApplyOrElse(v,func(x in.BodyVar) *vpr.LocalVarDecl { panic(rt.NewMatchError(x)) })
}

func (p *variablePartialFunction) Lift() func(in.BodyVar) (*vpr.LocalVarDecl,bool) {
    return func(v in.BodyVar) (*vpr.LocalVarDecl,bool) {
        defined:=true
        result:=p.ApplyOrElse(v,func(in.BodyVar)*vpr.LocalVarDecl { defined=false;return nil })
        return result,defined
    }
}

// Member encodes members. This function is called once for every member of the input program.
// All results are added to the Viper program. Viper members that are added through Finalize must
// not be contained in the result; Viper members that are the same for different internal members
// have to be handled by Finalize. The default returns the result of Method, Function, Predicate
// and GlobalVarDeclaration.
func (s *TypeEncodingImpl) Member(ctx Context) rt.PF[in.Member, util.MemberWriter[[]vpr.Member]] {
	m := s.FinalMethod(ctx)
	f := s.FinalFunction(ctx)
	p := s.FinalPredicate(ctx)
	g := s.FinalGlobalVarDeclatarion(ctx)
	return func(x in.Member) (util.MemberWriter[[]vpr.Member], bool) {
		if r, ok := m(x); ok {
            if util.ScopedSourceMemberWriterContext(ctx){return util.SourceMemberSingletonWriter(r),true}
			return util.Map(r, methodSingleton), true
		}
		if r, ok := f(x); ok {
            if util.ScopedSourceMemberWriterContext(ctx){return util.SourceMemberSingletonWriter(r),true}
			return util.Map(r, functionSingleton), true
		}
		if r, ok := p(x); ok {
            if util.ScopedSourceMemberWriterContext(ctx){return util.SourceMemberSingletonWriter(r),true}
			return util.Map(r, predicateSingleton), true
		}
		if r, ok := g(x); ok {
            if util.ScopedSourceMemberWriterContext(ctx){return util.SourceWidenGlobalFunctionsWriter(r),true}
			return util.Map(r, func(fs []*vpr.Function) []vpr.Member {
				members := make([]vpr.Member, len(fs))
				for i, f := range fs {
					members[i] = f
				}
				return members
			}), true
		}
		return util.MemberWriter[[]vpr.Member]{}, false
	}
}

func methodSingleton(method *vpr.Method) []vpr.Member       { return []vpr.Member{method} }
func functionSingleton(function *vpr.Function) []vpr.Member { return []vpr.Member{function} }
func predicateSingleton(p *vpr.Predicate) []vpr.Member      { return []vpr.Member{p} }

// Method encodes members that are encoded to a single method. The default delegates built-in
// methods to the context.
func (s *TypeEncodingImpl) Method(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Method]] {
	biM := s.self().BuiltInMethod(ctx)
	return func(x in.Member) (util.MemberWriter[*vpr.Method], bool) {
		// combinators/TypeEncoding.scala: `case biM(r)` on an in.Member first tests for in.BuiltInMethod.
		builtIn, ok := x.(*in.BuiltInMethod)
		if !ok {
			return util.MemberWriter[*vpr.Method]{}, false
		}
		r, ok := biM(builtIn)
		if !ok {
			return util.MemberWriter[*vpr.Method]{}, false
		}
		return ctx.Method(r), true
	}
}

// Function encodes members that are encoded to a single function. The default delegates
// built-in functions to the context.
func (s *TypeEncodingImpl) Function(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Function]] {
	biF := s.self().BuiltInFunction(ctx)
	return func(x in.Member) (util.MemberWriter[*vpr.Function], bool) {
		// combinators/TypeEncoding.scala: `case biF(r)` on an in.Member first tests for in.BuiltInFunction.
		builtIn, ok := x.(*in.BuiltInFunction)
		if !ok {
			return util.MemberWriter[*vpr.Function]{}, false
		}
		r, ok := biF(builtIn)
		if !ok {
			return util.MemberWriter[*vpr.Function]{}, false
		}
		return ctx.Function(r), true
	}
}

// Predicate encodes members that are encoded to a single predicate. The default delegates
// built-in predicates to the context.
func (s *TypeEncodingImpl) Predicate(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Predicate]] {
	biFP := s.self().BuiltInFPredicate(ctx)
	biMP := s.self().BuiltInMPredicate(ctx)
	return func(x in.Member) (util.MemberWriter[*vpr.Predicate], bool) {
		// combinators/TypeEncoding.scala: `case biFP(r)` and `case biMP(r)` on an in.Member first test
		// for in.BuiltInFPredicate and in.BuiltInMPredicate, respectively.
		switch builtIn := x.(type) {
		case *in.BuiltInFPredicate:
			if r, ok := biFP(builtIn); ok {
				return ctx.Predicate(r), true
			}
		case *in.BuiltInMPredicate:
			if r, ok := biMP(builtIn); ok {
				return ctx.Predicate(r), true
			}
		}
		return util.MemberWriter[*vpr.Predicate]{}, false
	}
}

// GlobalVarDeclaration encodes global variable declarations. Default: PartialFunction.empty.
func (*TypeEncodingImpl) GlobalVarDeclaration(Context) rt.PF[in.Member, util.MemberWriter[[]*vpr.Function]] {
	return emptyMemberWriterFuncs()
}

// VarPrecondition returns extensions to the precondition for an in-parameter. Default: empty.
func (*TypeEncodingImpl) VarPrecondition(Context) rt.PF[*in.ParameterIn, util.MemberWriter[vpr.Exp]] {
	return emptyParameterIn()
}

// VarPostcondition returns extensions to the postcondition for an out-parameter. Default: empty.
func (*TypeEncodingImpl) VarPostcondition(Context) rt.PF[*in.ParameterOut, util.MemberWriter[vpr.Exp]] {
	return emptyParameterOut()
}

// Initialization returns initialization code for a declared location with the scope of a body.
// The initialization code has to guarantee that (1) the declared variable has its default value
// afterwards and (2) all permissions for the declared variables are owned afterwards.
//
// Initialize[loc: T°] -> assume [loc == dflt(T)]
// Initialize[loc: T@] -> inhale Footprint[loc]; assume [loc == dflt(T°)] && [&loc != nil(*T)]
func (s *TypeEncodingImpl) Initialization(ctx Context) rt.PF[in.Location, util.CodeWriter[vpr.Stmt]] {
	return func(loc in.Location) (util.CodeWriter[vpr.Stmt], bool) {
        // Source loc :: t / Exclusive|Shared first extracts the
        // addressability. Only an actually matched pattern demands
        // its fresh typ(ctx).isDefinedAt and then body metadata.
        t:=loc.GetTyp()
        switch t.GetAddressability() {
		case theory.Exclusive:
            if !s.self().Typ(ctx).IsDefinedAt(t){return util.CodeWriter[vpr.Stmt]{},false}
            pos,info,errT:=metaOf(loc)
			// for { eq <- ctx.equal(loc, in.DfltVal(t.withAddressability(Exclusive))(loc.info))(loc) } yield vpr.Inhale(eq)
			return util.FlatMap(ctx.Equal(loc, in.NewDfltVal(t.WithAddressability(theory.Exclusive), loc.GetInfo()), loc), func(eq vpr.Exp) util.CodeWriter[vpr.Stmt] {
				return util.UnitWriter[util.CodeKind, vpr.Stmt](vpr.NewInhale(eq, pos, info, errT))
			}), true
		case theory.Shared:
            if !s.self().Typ(ctx).IsDefinedAt(t){return util.CodeWriter[vpr.Stmt]{},false}
            pos,info,errT:=metaOf(loc)
			// for {
			//   footprint <- addressFootprint(ctx)(loc, in.FullPerm(loc.info))
			//   eq1 <- ctx.equal(loc, in.DfltVal(t.withAddressability(Exclusive))(loc.info))(loc)
			//   eq2 <- ctx.equal(in.Ref(loc)(loc.info), in.NilLit(in.PointerT(t, Exclusive))(loc.info))(loc)
			// } yield vpr.Inhale(vpr.And(footprint, vpr.And(eq1, vpr.Not(eq2))))
			footprint := util.MustApply(s.self().AddressFootprint(ctx), rt.Tuple2[in.Location, in.Expr]{F1: loc, F2: in.NewFullPerm(loc.GetInfo())})
			return util.FlatMap(footprint, func(footprint vpr.Exp) util.CodeWriter[vpr.Stmt] {
				eq1 := ctx.Equal(loc, in.NewDfltVal(t.WithAddressability(theory.Exclusive), loc.GetInfo()), loc)
				return util.FlatMap(eq1, func(eq1 vpr.Exp) util.CodeWriter[vpr.Stmt] {
					nilT := in.NewPointerT(t, theory.Exclusive)
					eq2 := ctx.Equal(in.RefOf(loc, loc.GetInfo()), in.NewNilLit(nilT, loc.GetInfo()), loc)
					return util.FlatMap(eq2, func(eq2 vpr.Exp) util.CodeWriter[vpr.Stmt] {
						notEq2 := vpr.NewNot(eq2, pos, info, errT)
						return util.UnitWriter[util.CodeKind, vpr.Stmt](vpr.NewInhale(vpr.NewAnd(footprint, vpr.NewAnd(eq1, notEq2, pos, info, errT), pos, info, errT), pos, info, errT))
					})
				})
			}), true
		}
		return util.CodeWriter[vpr.Stmt]{}, false
	}
}

// Allocate returns the allocation code for a declared location with the scope of a body. The
// allocation code has to guarantee that all permissions for the declared variables are owned
// afterwards.
//
// Allocate[loc: T°] -> EmptyStmt
// Allocate[loc: T@] -> inhale Footprint[loc]; assume [&loc != nil(*T)]
func (s *TypeEncodingImpl) Allocate(ctx Context) rt.PF[in.Location, util.CodeWriter[vpr.Stmt]] {
	return func(loc in.Location) (util.CodeWriter[vpr.Stmt], bool) {
        // Source loc :: t / Exclusive|Shared first extracts the
        // addressability. Only an actually matched pattern demands
        // its fresh typ(ctx).isDefinedAt and then body metadata.
        t:=loc.GetTyp()
        switch t.GetAddressability() {
		case theory.Exclusive:
            if !s.self().Typ(ctx).IsDefinedAt(t){return util.CodeWriter[vpr.Stmt]{},false}
            pos,info,errT:=metaOf(loc)
			return util.UnitWriter[util.CodeKind, vpr.Stmt](vpr.NewSeqn(nil, nil, pos, info, errT)), true
		case theory.Shared:
            if !s.self().Typ(ctx).IsDefinedAt(t){return util.CodeWriter[vpr.Stmt]{},false}
            pos,info,errT:=metaOf(loc)
			// for {
			//   footprint <- addressFootprint(ctx)(loc, in.FullPerm(loc.info))
			//   eq <- ctx.equal(in.Ref(loc)(loc.info), in.NilLit(in.PointerT(t, Exclusive))(loc.info))(loc)
			// } yield vpr.Inhale(vpr.And(footprint, vpr.Not(eq)))
			footprint := util.MustApply(s.self().AddressFootprint(ctx), rt.Tuple2[in.Location, in.Expr]{F1: loc, F2: in.NewFullPerm(loc.GetInfo())})
			return util.FlatMap(footprint, func(footprint vpr.Exp) util.CodeWriter[vpr.Stmt] {
				nilT := in.NewPointerT(t, theory.Exclusive)
				eq := ctx.Equal(in.RefOf(loc, loc.GetInfo()), in.NewNilLit(nilT, loc.GetInfo()), loc)
				return util.FlatMap(eq, func(eq vpr.Exp) util.CodeWriter[vpr.Stmt] {
					return util.UnitWriter[util.CodeKind, vpr.Stmt](vpr.NewInhale(vpr.NewAnd(footprint, vpr.NewNot(eq, pos, info, errT), pos, info, errT), pos, info, errT))
				})
			}), true
		}
		return util.CodeWriter[vpr.Stmt]{}, false
	}
}

// Assignment encodes an assignment. The first and second argument is the left-hand side and
// right-hand side, respectively.
//
// To avoid conflicts with other encodings, an encoding for type T should be defined at the
// following left-hand sides: (1) exclusive variables of type T, (2) exclusive operations on type T
// (e.g. a field access for structs), (3) shared expressions of type T. In particular, being defined
// at shared operations on type T causes conflicts with (3).
//
// [v: T° = rhs] -> VAR[v] = [rhs]
// [loc: T@ = rhs] -> exhale Footprint[loc]; inhale Footprint[loc] && [loc == rhs]
func (s *TypeEncodingImpl) Assignment(ctx Context) rt.PF[rt.Tuple3[in.Assignee, in.Expr, in.Node], util.CodeWriter[vpr.Stmt]] {
	return func(x rt.Tuple3[in.Assignee, in.Expr, in.Node]) (util.CodeWriter[vpr.Stmt], bool) {
		target := in.AssigneeOp(x.F1)
        // Actual Assignee/:: extracted type before nested BodyVar
        // or Location class/addressability matches. No type hook
        // demand until a source case's complete pattern matches.
        t:=target.GetTyp()
		// case (in.Assignee((v: in.BodyVar) :: t / Exclusive), rhs, src) if typ(ctx).isDefinedAt(t)
		if op, isVar := target.(in.BodyVar); isVar && t.GetAddressability() == theory.Exclusive && s.self().Typ(ctx).IsDefinedAt(t) {
			pos, info, errT := metaOf(x.F3)
			// for { vRhs <- ctx.expression(rhs); vLhs = variable(ctx)(v).localVar } yield vpr.LocalVarAssign(vLhs, vRhs)
			return util.FlatMap(ctx.Expression(x.F2), func(vRhs vpr.Exp) util.CodeWriter[vpr.Stmt] {
				vLhs := s.self().Variable(ctx).Apply(op).LocalVar()
				return util.UnitWriter[util.CodeKind, vpr.Stmt](vpr.NewLocalVarAssign(vLhs, vRhs, pos, info, errT))
			}), true
		}
		// case (in.Assignee((loc: in.Location) :: t / Shared), rhs, src) if typ(ctx).isDefinedAt(t)
		// A shared body variable is a location, too, and is therefore handled here.
		if op, isLoc := target.(in.Location); isLoc && t.GetAddressability() == theory.Shared && s.self().Typ(ctx).IsDefinedAt(t) {
			pos, info, errT := metaOf(x.F3)
			// seqn(for {
			//   footprint <- addressFootprint(ctx)(loc, in.FullPerm(loc.info))
			//   eq <- ctx.equal(loc, rhs)(src)
			//   _ <- exhaleWithDefaultReason(footprint, AssignmentError)
			//   inhale = vpr.Inhale(vpr.And(footprint, eq))
			// } yield inhale)
			footprint := util.MustApply(s.self().AddressFootprint(ctx), rt.Tuple2[in.Location, in.Expr]{F1: op, F2: in.NewFullPerm(op.GetInfo())})
			body := util.FlatMap(footprint, func(footprint vpr.Exp) util.CodeWriter[vpr.Stmt] {
				return util.FlatMap(ctx.Equal(op, x.F2, x.F3), func(eq vpr.Exp) util.CodeWriter[vpr.Stmt] {
					exhale := util.CodeExhaleWithDefaultReasonInContext(ctx,footprint, func(info util.VerifierInfo) reporting.VerificationError {
						return reporting.NewAssignmentError(info)
					})
					inhale := util.UnitWriter[util.CodeKind, vpr.Stmt](vpr.NewInhale(vpr.NewAnd(footprint, eq, pos, info, errT), pos, info, errT))
					return util.FlatMap(exhale, func(util.Unit) util.CodeWriter[vpr.Stmt] { return inhale })
				})
			})
			return util.CodeSeqn(body), true
		}
		return util.CodeWriter[vpr.Stmt]{}, false
	}
}

// Equal encodes the comparison of two expressions. The first and second argument is the left-hand
// side and right-hand side, respectively. An encoding for type T should be defined at left-hand
// sides of type T and exclusive *T (except the encoding of pointer types, which is not defined at
// exclusive *T to avoid a conflict). Note that according to the Go spec, pointers to distinct
// zero-sized data may or may not be equal.
//
// [lhs: T == rhs: T] -> [lhs] == [rhs]
// [x: *T° zero-sized == x: *T] -> true
// [lhs: *T° zero-sized == rhs: *T] -> [lhs] == [nil] || [rhs] == [nil] ? [lhs] == [rhs] : unknown()
// [lhs: *T° non-zero-sized == rhs: *T] -> [lhs] == [rhs]
func (s *TypeEncodingImpl) Equal(ctx Context) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	// Scala case (lhs :: t, rhs :: s, src): [lhs] == [rhs] with the source of src.
	eqOf := func(lhs, rhs in.Expr, src in.Node) util.CodeWriter[vpr.Exp] {
		pos, info, errT := metaOf(src)
		return util.FlatMap(ctx.Expression(lhs), func(vLhs vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.FlatMap(ctx.Expression(rhs), func(vRhs vpr.Exp) util.CodeWriter[vpr.Exp] {
				return util.UnitWriter[util.CodeKind, vpr.Exp](vpr.NewEqCmp(vLhs, vRhs, pos, info, errT))
			})
		})
	}
	return func(x rt.Tuple3[in.Expr, in.Expr, in.Node]) (util.CodeWriter[vpr.Exp], bool) {
        // Case 1: lhs :: ctx.*(t@ctx.ZeroSize()) / Exclusive,
        // rhs :: ctx.*(s), then BOTH fresh typ(ctx) guards.
        // / extracts addressability before matching its nested first
        // field, so ZeroSize is demanded before testing Exclusive.
        lhsT:=x.F1.GetTyp()
        lhsAddr:=lhsT.GetAddressability()
        lhsElem,lhsPtr:=matchStar(ctx,lhsT)
        zeroPointerCase:=false
        if lhsPtr&&matchZeroSize(ctx,lhsElem)&&lhsAddr==theory.Exclusive{
            rhsElem,rhsPtr:=matchStar(ctx,x.F2.GetTyp())
            zeroPointerCase=rhsPtr&&s.self().Typ(ctx).IsDefinedAt(lhsElem)&&s.self().Typ(ctx).IsDefinedAt(rhsElem)
        }
        if zeroPointerCase{
			pos, info, errT := metaOf(x.F3)
			if nodesEqual(x.F1, x.F2) {
				return util.UnitWriter[util.CodeKind, vpr.Exp](vpr.NewTrueLit(pos, info, errT)), true
			}
			// for {
			//   vLhs <- ctx.expression(lhs); vRhs <- ctx.expression(rhs)
			//   vlNil <- ctx.expression(in.NilLit(lhs.typ)(src.info)); lhsIsNil = vLhs == vlNil
			//   vrNil <- ctx.expression(in.NilLit(rhs.typ)(src.info)); rhsIsNil = vRhs == vrNil
			//   ptrsEqual = vLhs == vRhs; unknown = ctx.unknownValue.unkownValue(vpr.Bool)
			// } yield vpr.CondExp(vpr.Or(lhsIsNil, rhsIsNil), ptrsEqual, unknown)
			return util.FlatMap(ctx.Expression(x.F1), func(vLhs vpr.Exp) util.CodeWriter[vpr.Exp] {
				return util.FlatMap(ctx.Expression(x.F2), func(vRhs vpr.Exp) util.CodeWriter[vpr.Exp] {
					return util.FlatMap(ctx.Expression(in.NewNilLit(x.F1.GetTyp(), x.F3.GetInfo())), func(vlNil vpr.Exp) util.CodeWriter[vpr.Exp] {
						lhsIsNil := vpr.NewEqCmp(vLhs, vlNil, pos, info, errT)
						return util.FlatMap(ctx.Expression(in.NewNilLit(x.F2.GetTyp(), x.F3.GetInfo())), func(vrNil vpr.Exp) util.CodeWriter[vpr.Exp] {
							rhsIsNil := vpr.NewEqCmp(vRhs, vrNil, pos, info, errT)
							ptrsEqual := vpr.NewEqCmp(vLhs, vRhs, pos, info, errT)
							unknown := ctx.UnknownValue().UnknownValue(vpr.Bool, pos, info, errT)
							return util.UnitWriter[util.CodeKind, vpr.Exp](vpr.NewCondExp(vpr.NewOr(lhsIsNil, rhsIsNil, pos, info, errT), ptrsEqual, unknown, pos, info, errT))
						})
					})
				})
			}), true
		}
        // Case 2: plain lhs :: t, rhs :: s. No reused pointer guard.
        lhsT,rhsT:=x.F1.GetTyp(),x.F2.GetTyp()
        if s.self().Typ(ctx).IsDefinedAt(lhsT)&&s.self().Typ(ctx).IsDefinedAt(rhsT){
            return eqOf(x.F1,x.F2,x.F3),true
        }
        // Case 3: independently match nonzero/unsupported-case pointer
        // pattern only after the ordinary type case guard has failed.
        lhsT=x.F1.GetTyp()
        lhsAddr=lhsT.GetAddressability()
        lhsElem,lhsPtr=matchStar(ctx,lhsT)
        if lhsPtr&&lhsAddr==theory.Exclusive{
            rhsElem,rhsPtr:=matchStar(ctx,x.F2.GetTyp())
            if rhsPtr&&s.self().Typ(ctx).IsDefinedAt(lhsElem)&&s.self().Typ(ctx).IsDefinedAt(rhsElem){
                return eqOf(x.F1,x.F2,x.F3),true
            }
        }
		return util.CodeWriter[vpr.Exp]{}, false
	}
}

// GoEqual encodes equal operation with go semantics. Default: equal(ctx).
func (s *TypeEncodingImpl) GoEqual(ctx Context) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	return s.self().Equal(ctx)
}

// Low encodes `low(e)`: `e` has the same value in all executions, in the sense of ghost equality
// (Equal). Encodings whose ghost equality compares components (structs, arrays) split `low` into
// components, too.
//
// [low(e: T)] -> low([e])
func (s *TypeEncodingImpl) Low(ctx Context) rt.PF[rt.Tuple2[in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	return func(x rt.Tuple2[in.Expr, in.Node]) (util.CodeWriter[vpr.Exp], bool) {
		e, src := x.F1, x.F2
		t := e.GetTyp()
		if !s.self().Typ(ctx).IsDefinedAt(t) {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		// for { v <- ctx.expression(e) } yield withSrc(SIFLowExp(v), src): vpr.Exp
		return util.Map(ctx.Expression(e), func(v vpr.Exp) vpr.Exp {
			return WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
				return vpr.NewSIFLowExp(v, rt.None[string](), rt.EmptyMap[*vpr.TypeVar, vpr.Type](), pos, info, errT)
			}, src)
		}), true
	}
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
// To avoid conflicts with other encodings, an encoding for type T should be defined at:
// (1) exclusive operations on T, which includes literals and default values; (2) shared
// expressions of type T. The default implements exclusive local variables and constants with
// Variable and Fixpoint::get, respectively. Furthermore, the default implements global exclusive
// variables and conversions as [T(e: T)] -> [e].
func (s *TypeEncodingImpl) Expression(ctx Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	return func(v in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		switch n := v.(type) {
		case in.GlobalConst:
			// case v: in.GlobalConst if typ(ctx) isDefinedAt v.typ => unit(ctx.fixpoint.get(v)(ctx))
			if !s.self().Typ(ctx).IsDefinedAt(n.GetTyp()) {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			return util.UnitWriter[util.CodeKind, vpr.Exp](ctx.Fixpoint().Get(n, ctx)), true
		case in.BodyVar:
			// case (v: in.BodyVar) :: t / Exclusive if typ(ctx).isDefinedAt(t) => unit(variable(ctx)(v).localVar)
			t := n.GetTyp()
			if t.GetAddressability() != theory.Exclusive {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			if !s.self().Typ(ctx).IsDefinedAt(t) {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			return util.UnitWriter[util.CodeKind, vpr.Exp](s.self().Variable(ctx).Apply(n).LocalVar()), true
		case *in.GlobalVar:
			// case (v: in.GlobalVar) :: t / Exclusive if typ(ctx).isDefinedAt(t) =>
			//   unit(vpr.FuncApp(funcname = v.name.uniqueName, args = Seq.empty)(v.vprMeta with typ = ctx.typ(v.typ)))
			t := n.GetTyp()
			if t.GetAddressability() != theory.Exclusive {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			if !s.self().Typ(ctx).IsDefinedAt(t) {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			pos, info, errT := metaOf(n)
			vprTyp := ctx.Typ(n.GetTyp())
			return util.UnitWriter[util.CodeKind, vpr.Exp](vpr.NewFuncApp(n.Name.UniqueName, nil, pos, info, vprTyp, errT)), true
		case *in.Conversion:
			// The guards run in source-then-target order and short-circuit like Scala's &&.
			// IsDefinedAt does not run the typ body, so FloatEncoding's floatType32/64
			// usage flags stay untouched by a probe.
			// case in.Conversion(t2, expr :: t) if typ(ctx).isDefinedAt(t) && typ(ctx).isDefinedAt(t2) => ctx.expression(expr)
			expr := n.Expr
			t := expr.GetTyp()
			if !s.self().Typ(ctx).IsDefinedAt(t) {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			if !s.self().Typ(ctx).IsDefinedAt(n.NewType) {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			return ctx.Expression(expr), true
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}
}

// TriggerExpr encodes expressions when they occur as the top-level expression in a trigger. The
// default implements an encoding for predicate instances and defers the encoding of all
// expressions to the expression encoding. Default: PartialFunction.empty.
func (*TypeEncodingImpl) TriggerExpr(Context) util.PartialFunction[in.TriggerExpr, util.CodeWriter[vpr.Exp]] {
	return util.EmptyPartialFunction[in.TriggerExpr, util.CodeWriter[vpr.Exp]]()
}

// Assertion encodes assertions. Constraints: in.Access with in.PredicateAccess has to encode to
// vpr.PredicateAccessPredicate. Default: PartialFunction.empty.
func (*TypeEncodingImpl) Assertion(Context) rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]] {
	return emptyAssertion()
}

// Invariant encodes an assertion as a loop invariant, returning the writer of the side conditions
// and the invariant expression (Scala final def invariant(ctx): in.Assertion ==> (CodeWriter[Unit], vpr.Exp)).
func (s *TypeEncodingImpl) Invariant(ctx Context) rt.PF[in.Assertion, util.Pair[util.CodeWriter[util.Unit], vpr.Exp]] {
	// def invErr(inv: vpr.Exp): ErrorTransformer = {
	//   case e@ vpr.ContractNotWellformed(Source(info), reason, _) if e causedBy inv =>
	//     info.origin match {
	//       case Source.AnnotatedOrigin(_, _: Source.NoPermissionToRangeExpressionAnnotation) =>
	//         NoPermissionToRangeExpressionError(info).dueTo(DefaultErrorBackTranslator.defaultTranslate(reason))
	//       case _ => LoopInvariantNotWellFormedError(info).dueTo(DefaultErrorBackTranslator.defaultTranslate(reason))
	//     }
	// }
	invErr := func(inv vpr.Exp) reporting.ErrorTransformer {
		return func(e vpr.VerificationError) (reporting.VerificationError, bool) {
			cnf, ok := e.(*vpr.ContractNotWellformed)
			if !ok {
				return nil, false
			}
			info, isSource := reporting.Source(cnf.OffendingNode())
			if !isSource {
				return nil, false
			}
			reason := cnf.Reason()
            var caused bool
            if s.sourceCausedBy{caused=reporting.ScopedSourceCausedBy(e,inv)}else{caused=reporting.CausedBy(e,inv)}
			if !caused {
				return nil, false
			}
			if ann, isAnn := info.Origin.(reporting.AnnotatedOrigin); isAnn {
				if _, isRange := ann.Annotation.(reporting.NoPermissionToRangeExpressionAnnotation); isRange {
					return reporting.NewNoPermissionToRangeExpressionError(info).DueTo(reporting.DefaultTranslate(reason)), true
				}
			}
			return reporting.NewLoopInvariantNotWellFormedError(info).DueTo(reporting.DefaultTranslate(reason)), true
		}
	}
	ass := s.FinalAssertion(ctx)
	return func(x in.Assertion) (util.Pair[util.CodeWriter[util.Unit], vpr.Exp], bool) {
		w, ok := ass(x)
		if !ok {
			return util.Pair[util.CodeWriter[util.Unit], vpr.Exp]{}, false
		}
		// val invWithErrorT = for { inv <- x; _ <- errorT(invErr(inv)) } yield inv; invWithErrorT.cut.swap
		invWithErrorT := util.FlatMap(w, func(inv vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.FlatMap(util.CodeErrorT(invErr(inv)), func(util.Unit) util.CodeWriter[vpr.Exp] {
				return util.UnitWriter[util.CodeKind, vpr.Exp](inv)
			})
		})
		res, rest := util.Cut(invWithErrorT)
		return util.Pair[util.CodeWriter[util.Unit], vpr.Exp]{First: rest, Second: res}, true
	}
}

// Precondition encodes an assertion as a method precondition: contract(ctx) andThen ml.pure(_)(ctx).
func (s *TypeEncodingImpl) Precondition(ctx Context) rt.PF[in.Assertion, util.MemberWriter[vpr.Exp]] {
	return s.contract(ctx)
}

// Postcondition encodes an assertion as a method postcondition: contract(ctx) andThen ml.pure(_)(ctx).
func (s *TypeEncodingImpl) Postcondition(ctx Context) rt.PF[in.Assertion, util.MemberWriter[vpr.Exp]] {
	return s.contract(ctx)
}

// contract is the Scala final private def contract(ctx): in.Assertion ==> CodeWriter[vpr.Exp],
// composed with MemberLevel.pure(_)(ctx).
func (s *TypeEncodingImpl) contract(ctx Context) rt.PF[in.Assertion, util.MemberWriter[vpr.Exp]] {
	// def contractErr(inv: vpr.Exp): ErrorTransformer = {
	//   case e@ vpr.ContractNotWellformed(Source(info), reason, _) if e causedBy inv =>
	//     MethodContractNotWellFormedError(info).dueTo(DefaultErrorBackTranslator.defaultTranslate(reason))
	// }
	contractErr := func(inv vpr.Exp) reporting.ErrorTransformer {
		return func(e vpr.VerificationError) (reporting.VerificationError, bool) {
			cnf, ok := e.(*vpr.ContractNotWellformed)
			if !ok {
				return nil, false
			}
			info, isSource := reporting.Source(cnf.OffendingNode())
			if !isSource {
				return nil, false
			}
			reason := cnf.Reason()
            var caused bool
            if s.sourceCausedBy{caused=reporting.ScopedSourceCausedBy(e,inv)}else{caused=reporting.CausedBy(e,inv)}
			if !caused {
				return nil, false
			}
			return reporting.NewMethodContractNotWellFormedError(info).DueTo(reporting.DefaultTranslate(reason)), true
		}
	}
	ass := s.FinalAssertion(ctx)
	return func(x in.Assertion) (util.MemberWriter[vpr.Exp], bool) {
		w, ok := ass(x)
		if !ok {
			return util.MemberWriter[vpr.Exp]{}, false
		}
		// for { contract <- x; _ <- errorT(contractErr(contract)) } yield contract
		withErr := util.FlatMap(w, func(contract vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.FlatMap(util.CodeErrorT(contractErr(contract)), func(util.Unit) util.CodeWriter[vpr.Exp] {
				return util.UnitWriter[util.CodeKind, vpr.Exp](contract)
			})
		})
		return util.MemberPure(withErr), true
	}
}

// Reference encodes the reference of an expression. To avoid conflicts with other encodings, an
// encoding for type T should be defined at shared operations on type T. The default implements
// shared variables with Variable.
func (s *TypeEncodingImpl) Reference(ctx Context) rt.PF[in.Location, util.CodeWriter[vpr.Exp]] {
	return func(v in.Location) (util.CodeWriter[vpr.Exp], bool) {
		switch n := v.(type) {
		case in.BodyVar:
			// case (v: in.BodyVar) :: t / Shared if typ(ctx).isDefinedAt(t) => unit(variable(ctx)(v).localVar: vpr.Exp)
			t := n.GetTyp()
			if t.GetAddressability() != theory.Shared {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			if !s.self().Typ(ctx).IsDefinedAt(t) {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			return util.UnitWriter[util.CodeKind, vpr.Exp](s.self().Variable(ctx).Apply(n).LocalVar()), true
		case *in.GlobalVar:
			// case (v: in.GlobalVar) :: t / Shared if typ(ctx).isDefinedAt(t) =>
			//   unit(vpr.FuncApp(funcname = v.name.uniqueName, args = Seq.empty)(v.vprMeta with typ = ctx.typ(v.typ)))
			t := n.GetTyp()
			if t.GetAddressability() != theory.Shared {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			if !s.self().Typ(ctx).IsDefinedAt(t) {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			pos, info, errT := metaOf(n)
			vprTyp := ctx.Typ(n.GetTyp())
			return util.UnitWriter[util.CodeKind, vpr.Exp](vpr.NewFuncApp(n.Name.UniqueName, nil, pos, info, vprTyp, errT)), true
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}
}

// Value encodes an expression such that substitution is possible. For an expression `e` and a
// context `K`, the encoding of K[e] is semantically equal to K[x] with x := Value[e].
//
// Value[ e: T° ] = [e]
// Value[ loc: T@ ] = R[loc]
func (s *TypeEncodingImpl) Value(ctx Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	// val liftedResult: in.Expr => Option[CodeWriter[vpr.Exp]] = {
	//   case (l: in.Location) :: _ / Shared => reference(ctx).lift(l)
	//   case e => finalExpression(ctx).lift(e)
	// }; liftedResult.unlift
	return func(e in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		if l, ok := e.(in.Location); ok && l.GetTyp().GetAddressability() == theory.Shared {
			return s.self().Reference(ctx)(l)
		}
		return s.FinalExpression(ctx)(e)
	}
}

// AddressFootprint encodes the permissions for all addresses of a shared type, i.e. all
// permissions involved in converting the shared location to an exclusive r-value. An encoding
// for type T should be defined at all shared locations of type T. Default: PartialFunction.empty.
func (*TypeEncodingImpl) AddressFootprint(Context) rt.PF[rt.Tuple2[in.Location, in.Expr], util.CodeWriter[vpr.Exp]] {
	return emptyFootprint()
}

// IsComparable encodes whether a value is comparable or not. If comparability is unambiguously
// determined by the type of the value, then Left is returned.
//
// case exp :: t if typ(ctx).isDefinedAt(t) => Comparability.comparable(t)(ctx.lookup).toLeft(unit(withSrc(vpr.FalseLit(), exp)))
func (s *TypeEncodingImpl) IsComparable(ctx Context) rt.PF[in.Expr, util.Either[bool, util.CodeWriter[vpr.Exp]]] {
	return func(exp in.Expr) (util.Either[bool, util.CodeWriter[vpr.Exp]], bool) {
		t := exp.GetTyp()
		if !s.self().Typ(ctx).IsDefinedAt(t) {
			return util.Either[bool, util.CodeWriter[vpr.Exp]]{}, false
		}
		// Scala Comparability.comparable(t)(ctx.lookup): Option[Boolean]; None when comparability
		// depends on the dynamic value.
		comparable, defined := itheory.ComparableType(t, ctx.LookupDefinedT)
		if defined {
			// Some(x).toLeft == Left(x)
			return util.Left[bool, util.CodeWriter[vpr.Exp]](comparable), true
		}
		// None.toLeft(right) == Right(right)
		return util.Right[bool, util.CodeWriter[vpr.Exp]](util.UnitWriter[util.CodeKind, vpr.Exp](WithSrc(vpr.NewFalseLit, exp))), true
	}
}

// Statement encodes statements. This includes new-statements.
//
// [v: *T = new(lit)] -> var z (*T)°; inhale Footprint[*z] && [*z == lit]; [v = z]
func (s *TypeEncodingImpl) Statement(ctx Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	return func(x in.Stmt) (util.CodeWriter[vpr.Stmt], bool) {
		newStmt, isNew := x.(*in.New)
		if !isNew {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		if !s.self().Typ(ctx).IsDefinedAt(newStmt.Expr.GetTyp()) {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		pos, info, errT := metaOf(newStmt)
		// val z = in.LocalVar(ctx.freshNames.next(), target.typ.withAddressability(Exclusive))(newStmt.info)
		name, ok := ctx.FreshNames().Next()
		if !ok {
			gobrautil.Violation("fresh name iterator exhausted")
		}
		z := in.NewLocalVar(name, newStmt.Target.GetTyp().WithAddressability(theory.Exclusive), newStmt.GetInfo())
		zDeref := in.NewDeref(z, underlyingType(ctx, z.GetTyp()), newStmt.GetInfo())
		// seqn(for {
		//   _ <- local(ctx.variable(z))
		//   footprint <- addressFootprint(ctx)(zDeref, in.FullPerm(zDeref.info))
		//   eq <- ctx.equal(zDeref, expr)(newStmt)
		//   _ <- write(vpr.Inhale(vpr.And(footprint, eq)))
		//   ass <- ctx.assignment(in.Assignee.Var(target), z)(newStmt)
		// } yield ass): CodeWriter[vpr.Stmt]
		body := util.FlatMap(util.CodeLocal(ctx.Variable(z)), func(util.Unit) util.CodeWriter[vpr.Stmt] {
			footprint := util.MustApply(s.self().AddressFootprint(ctx), rt.Tuple2[in.Location, in.Expr]{F1: zDeref, F2: in.NewFullPerm(zDeref.GetInfo())})
			return util.FlatMap(footprint, func(footprint vpr.Exp) util.CodeWriter[vpr.Stmt] {
				return util.FlatMap(ctx.Equal(zDeref, newStmt.Expr, newStmt), func(eq vpr.Exp) util.CodeWriter[vpr.Stmt] {
					inhale := util.CodeWrite(vpr.NewInhale(vpr.NewAnd(footprint, eq, pos, info, errT), pos, info, errT))
					return util.FlatMap(inhale, func(util.Unit) util.CodeWriter[vpr.Stmt] {
						return ctx.Assignment(in.AssigneeOf(newStmt.Target), z, newStmt)
					})
				})
			})
		})
		return util.CodeSeqn(body), true
	}
}

// BuiltInMethod returns declaration of built-in method. Default: PartialFunction.empty.
func (*TypeEncodingImpl) BuiltInMethod(Context) rt.PF[*in.BuiltInMethod, in.MethodMember] {
	return func(*in.BuiltInMethod) (in.MethodMember, bool) { return nil, false }
}

// BuiltInFunction returns declaration of built-in function. Default: PartialFunction.empty.
func (*TypeEncodingImpl) BuiltInFunction(Context) rt.PF[*in.BuiltInFunction, in.FunctionMember] {
	return func(*in.BuiltInFunction) (in.FunctionMember, bool) { return nil, false }
}

// BuiltInFPredicate returns declaration of built-in fpredicate. Default: PartialFunction.empty.
func (*TypeEncodingImpl) BuiltInFPredicate(Context) rt.PF[*in.BuiltInFPredicate, *in.FPredicate] {
	return func(*in.BuiltInFPredicate) (*in.FPredicate, bool) { return nil, false }
}

// BuiltInMPredicate returns declaration of built-in mpredicate. Default: PartialFunction.empty.
func (*TypeEncodingImpl) BuiltInMPredicate(Context) rt.PF[*in.BuiltInMPredicate, *in.MPredicate] {
	return func(*in.BuiltInMPredicate) (*in.MPredicate, bool) { return nil, false }
}

// ---- extensions and final encodings ----------------------------------------------------------------

// ExtendMethod adds to the encoding of Method. The extension is applied to the result of the final
// method encoding. Default: PartialFunction.empty.
func (*TypeEncodingImpl) ExtendMethod(Context) rt.PF[in.Member, Extension[util.MemberWriter[*vpr.Method]]] {
	return func(in.Member) (Extension[util.MemberWriter[*vpr.Method]], bool) { return nil, false }
}

// FinalMethod applies ExtendMethod to the result of Method.
func (s *TypeEncodingImpl) FinalMethod(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Method]] {
	f := s.self().Method(ctx)
	return func(n in.Member) (util.MemberWriter[*vpr.Method], bool) {
		v, ok := f(n)
		if !ok {
			return util.MemberWriter[*vpr.Method]{}, false
		}
        // Source extension getter and lift are demanded only after
        // the successful main extractor.
		if e, has := s.self().ExtendMethod(ctx)(n); has {
			return e(v), true
		}
		return v, true
	}
}

// ExtendFunction adds to the encoding of Function. The extension is applied to the result of the
// final function encoding. Default: PartialFunction.empty.
func (*TypeEncodingImpl) ExtendFunction(Context) rt.PF[in.Member, Extension[util.MemberWriter[*vpr.Function]]] {
	return func(in.Member) (Extension[util.MemberWriter[*vpr.Function]], bool) { return nil, false }
}

// FinalFunction applies ExtendFunction to the result of Function.
func (s *TypeEncodingImpl) FinalFunction(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Function]] {
	f := s.self().Function(ctx)
	return func(n in.Member) (util.MemberWriter[*vpr.Function], bool) {
		v, ok := f(n)
		if !ok {
			return util.MemberWriter[*vpr.Function]{}, false
		}
        // Source extension getter and lift are demanded only after
        // the successful main extractor.
		if e, has := s.self().ExtendFunction(ctx)(n); has {
			return e(v), true
		}
		return v, true
	}
}

// ExtendPredicate adds to the encoding of Predicate. The extension is applied to the result of the
// final predicate encoding. Default: PartialFunction.empty.
func (*TypeEncodingImpl) ExtendPredicate(Context) rt.PF[in.Member, Extension[util.MemberWriter[*vpr.Predicate]]] {
	return func(in.Member) (Extension[util.MemberWriter[*vpr.Predicate]], bool) { return nil, false }
}

// FinalPredicate applies ExtendPredicate to the result of Predicate.
func (s *TypeEncodingImpl) FinalPredicate(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Predicate]] {
	f := s.self().Predicate(ctx)
	return func(n in.Member) (util.MemberWriter[*vpr.Predicate], bool) {
		v, ok := f(n)
		if !ok {
			return util.MemberWriter[*vpr.Predicate]{}, false
		}
        // Source extension getter and lift are demanded only after
        // the successful main extractor.
		if e, has := s.self().ExtendPredicate(ctx)(n); has {
			return e(v), true
		}
		return v, true
	}
}

// ExtendGlobalVarDeclaration adds to the encoding of GlobalVarDeclaration. The extension is applied
// to the result of the global variable declaration encoding. Default: PartialFunction.empty.
func (*TypeEncodingImpl) ExtendGlobalVarDeclaration(Context) rt.PF[in.Member, Extension[util.MemberWriter[[]*vpr.Function]]] {
	return func(in.Member) (Extension[util.MemberWriter[[]*vpr.Function]], bool) { return nil, false }
}

// FinalGlobalVarDeclatarion applies ExtendGlobalVarDeclaration to the result of GlobalVarDeclaration
// (the Scala spelling finalGlobalVarDeclatarion is kept).
func (s *TypeEncodingImpl) FinalGlobalVarDeclatarion(ctx Context) rt.PF[in.Member, util.MemberWriter[[]*vpr.Function]] {
	f := s.self().GlobalVarDeclaration(ctx)
	return func(n in.Member) (util.MemberWriter[[]*vpr.Function], bool) {
		v, ok := f(n)
		if !ok {
			return util.MemberWriter[[]*vpr.Function]{}, false
		}
        // Source extension getter and lift are demanded only after
        // the successful main extractor.
		if e, has := s.self().ExtendGlobalVarDeclaration(ctx)(n); has {
			return e(v), true
		}
		return v, true
	}
}

// ExtendExpression adds to the encoding of Expression. The extension is applied to the result of
// the final expression encoding. Default: PartialFunction.empty.
func (*TypeEncodingImpl) ExtendExpression(Context) rt.PF[in.Expr, Extension[util.CodeWriter[vpr.Exp]]] {
	return func(in.Expr) (Extension[util.CodeWriter[vpr.Exp]], bool) { return nil, false }
}

// FinalExpression applies ExtendExpression to the result of Expression.
func (s *TypeEncodingImpl) FinalExpression(ctx Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	f := s.self().Expression(ctx)
	return func(n in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		v, ok := f(n)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
        // Source extension getter and lift are demanded only after
        // the successful main extractor.
		if e, has := s.self().ExtendExpression(ctx)(n); has {
			return e(v), true
		}
		return v, true
	}
}

// ExtendAssertion adds to the encoding of Assertion. The extension is applied to the result of the
// final assertion encoding. Default: PartialFunction.empty.
func (*TypeEncodingImpl) ExtendAssertion(Context) rt.PF[in.Assertion, Extension[util.CodeWriter[vpr.Exp]]] {
	return func(in.Assertion) (Extension[util.CodeWriter[vpr.Exp]], bool) { return nil, false }
}

// FinalAssertion applies ExtendAssertion to the result of Assertion.
func (s *TypeEncodingImpl) FinalAssertion(ctx Context) rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]] {
	f := s.self().Assertion(ctx)
	return func(n in.Assertion) (util.CodeWriter[vpr.Exp], bool) {
		v, ok := f(n)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
        // Source extension getter and lift are demanded only after
        // the successful main extractor.
		if e, has := s.self().ExtendAssertion(ctx)(n); has {
			return e(v), true
		}
		return v, true
	}
}

// ExtendStatement adds to the encoding of Statement. The extension is applied to the result of the
// final statement encoding. Default: PartialFunction.empty.
func (*TypeEncodingImpl) ExtendStatement(Context) rt.PF[in.Stmt, Extension[util.CodeWriter[vpr.Stmt]]] {
	return func(in.Stmt) (Extension[util.CodeWriter[vpr.Stmt]], bool) { return nil, false }
}

// FinalStatement applies ExtendStatement to the result of Statement. The statements aggregated by
// the writer are closed with seqn first, so that they are emitted at the proper position.
func (s *TypeEncodingImpl) FinalStatement(ctx Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	f := s.self().Statement(ctx)
	return func(n in.Stmt) (util.CodeWriter[vpr.Stmt], bool) {
		v, ok := f(n)
		if !ok {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		// makes sure that the statements aggregated by the writer are emitted at the proper position.
		closedV := util.CodeSeqn(v)
        // Source extension getter and lift are demanded only after
        // the successful main extractor and seqn(v).
		if e, has := s.self().ExtendStatement(ctx)(n); has {
			return e(closedV), true
		}
		return closedV, true
	}
}

// ---- helpers: PartialFunction.empty of the respective types -------------------------------------------

func emptyMemberWriterFuncs() rt.PF[in.Member, util.MemberWriter[[]*vpr.Function]] {
	return func(in.Member) (util.MemberWriter[[]*vpr.Function], bool) {
		return util.MemberWriter[[]*vpr.Function]{}, false
	}
}

func emptyParameterIn() rt.PF[*in.ParameterIn, util.MemberWriter[vpr.Exp]] {
	return func(*in.ParameterIn) (util.MemberWriter[vpr.Exp], bool) { return util.MemberWriter[vpr.Exp]{}, false }
}

func emptyParameterOut() rt.PF[*in.ParameterOut, util.MemberWriter[vpr.Exp]] {
	return func(*in.ParameterOut) (util.MemberWriter[vpr.Exp], bool) { return util.MemberWriter[vpr.Exp]{}, false }
}

func emptyAssertion() rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]] {
	return func(in.Assertion) (util.CodeWriter[vpr.Exp], bool) { return util.CodeWriter[vpr.Exp]{}, false }
}

func emptyFootprint() rt.PF[rt.Tuple2[in.Location, in.Expr], util.CodeWriter[vpr.Exp]] {
	return func(rt.Tuple2[in.Location, in.Expr]) (util.CodeWriter[vpr.Exp], bool) { return util.CodeWriter[vpr.Exp]{}, false }
}
