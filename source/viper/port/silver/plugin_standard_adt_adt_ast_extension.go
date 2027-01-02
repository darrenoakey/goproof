// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/adt/AdtASTExtension.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// Adt is the case class Adt(name: String, constructors: Seq[AdtConstructor], typVars: Seq[TypeVar] = Nil, derivingInfo: Map[String, (Option[Type], Set[String])] = Map.empty) extends ExtensionMember:
// this class represents a user-defined ADT.
//
// name: name of the ADT
// constructors: sequence of corresponding constructors
// typVars: sequence of type variables (generics)
// derivingInfo: a map that maps identifiers of derivable functions to a tuple containing an optional type param and a set of excluded constructor argument identifiers
type Adt struct {
	MemberBase
	name         string
	constructors []*AdtConstructor
	typVars      []*TypeVar
	derivingInfo rt.Map[string, rt.Tuple2[rt.Option[Type], rt.Set[string]]]
	check        rt.Lazy[[]*ConsistencyError]
}

func NewAdt(name string, constructors []*AdtConstructor, typVars []*TypeVar, derivingInfo rt.Map[string, rt.Tuple2[rt.Option[Type], rt.Set[string]]], pos Position, info Info, errT ErrorTrafo) *Adt {
	x := &Adt{name: name, constructors: constructors, typVars: typVars, derivingInfo: derivingInfo}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	return x
}
func (*Adt) Is_ExtensionMember() {}
func (x *Adt) Name() string      { return x.name }
func (x *Adt) Constructors() []*AdtConstructor { return x.constructors }
func (x *Adt) TypVars() []*TypeVar { return x.typVars }
func (x *Adt) DerivingInfo() rt.Map[string, rt.Tuple2[rt.Option[Type], rt.Set[string]]] { return x.derivingInfo }
func (x *Adt) Pos() Position     { return x.pos }
func (x *Adt) Info() Info        { return x.info }
func (x *Adt) ErrT() ErrorTrafo  { return x.errT }

// ScopedDecls is val scopedDecls: Seq[Declaration] = Seq().
func (x *Adt) ScopedDecls() []Declaration { return nil }

// TransitiveScopedDecls is Scope.transitiveScopedDecls.
func (x *Adt) TransitiveScopedDecls() []Declaration {
	return Scope_TransitiveScopedDecls(x, &x.ScopeMixin)
}

// ExtensionSubnodes is override def extensionSubnodes: Seq[Node] = constructors ++ typVars ++ derivingInfo.map(_._2._1).collect { case Some(v) => v }.
func (x *Adt) ExtensionSubnodes() []Node {
	out := rt.Concat(rt.Up[Node](x.constructors), rt.Up[Node](x.typVars))
	for _, v := range x.derivingInfo.Values() {
		if v.F1.IsDefined() {
			out = append(out, v.F1.Get().(Node))
		}
	}
	return out
}

// Check is override lazy val check: Seq[ConsistencyError].
func (x *Adt) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		if len(x.constructors) == 0 {
			return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("ADT %s must have at least one constructor.", x.name), x.pos)}
		}
		return nil
	})
}

// PrettyPrint is override def prettyPrint: PrettyPrintPrimitives#Cont.
func (x *Adt) PrettyPrint() Cont {
	pp := FastPrettyPrinter
	showDerivingInfo := func(di rt.Tuple2[string, rt.Tuple2[rt.Option[Type], rt.Set[string]]]) Cont {
		func_, param, blocklist := di.F1, di.F2.F1, di.F2.F2
		paramDoc := pp.Nil()
		if !param.IsEmpty() {
			paramDoc = ContCat(ContCat(ContCat(pp.Text("["), pp.ShowType(param.Get())), pp.Space()), pp.Text("]"))
		}
		blocklistDoc := pp.Nil()
		if !blocklist.IsEmpty() {
			blocklistDoc = ContCat(ContCat(pp.Text("without"), pp.Space()), pp.Ssep(rt.Map1(blocklist.ToSeq(), pp.Text), ContCat(pp.Char(','), pp.Space())))
		}
		return ContCat(ContCat(ContCat(pp.Text(func_), paramDoc), pp.Space()), blocklistDoc)
	}

	typVarsDoc := pp.Nil()
	if len(x.typVars) != 0 {
		typVarsDoc = ContCat(ContCat(pp.Text("["), pp.Ssep(rt.Map1(x.typVars, func(tv *TypeVar) Cont { return pp.Show(tv) }), ContCat(pp.Char(','), pp.Space()))), pp.Text("]"))
	}
	constructorsDoc := pp.Braces(ContCat(pp.Nest(pp.DefaultIndent(),
		ContCat(pp.Linebreak(), pp.Ssep(rt.Map1(x.constructors, func(c *AdtConstructor) Cont { return pp.Show(c) }), pp.Linebreak()))),
		pp.Linebreak()))
	derivingDoc := pp.Nil()
	if !x.derivingInfo.IsEmpty() {
		derivingDoc = ContPlus(ContCat(pp.Space(), pp.Text("derives")),
			pp.Braces(ContCat(pp.Nest(pp.DefaultIndent(),
				ContCat(pp.Linebreak(), pp.Ssep(rt.Map1(x.derivingInfo.Entries(), showDerivingInfo), pp.Linebreak()))),
				pp.Linebreak())))
	}
	return ContCat(ContPlus(ContCat(ContPlus(pp.Text("adt"), pp.Text(x.name)), typVarsDoc), constructorsDoc), derivingDoc)
}

func (*Adt) ProductPrefix() string { return "Adt" }
func (x *Adt) ProductElements() []any { return []any{x.name, x.constructors, x.typVars, x.derivingInfo} }
func (x *Adt) ConstructFrom(args []any) any {
	return NewAdt(rt.As[string](args[0]), rt.CastSeq[*AdtConstructor](args[1]), rt.CastSeq[*TypeVar](args[2]), rt.As[rt.Map[string, rt.Tuple2[rt.Option[Type], rt.Set[string]]]](args[3]), rt.As[Position](args[4]), rt.As[Info](args[5]), rt.As[ErrorTrafo](args[6]))
}

// AdtConstructor is the case class AdtConstructor(name: String, formalArgs: Seq[LocalVarDecl]) extends ExtensionMember:
// this class represents an ADT constructor.
// See also the companion object below, which allows passing a Adt - this should be used in general for creation (so that typ is guaranteed to
// be set correctly).
//
// name: name of the ADT constructor
// formalArgs: sequence of arguments of the constructor
// typ: the return type of the constructor
// adtName: the name corresponding of the corresponding ADT
type AdtConstructor struct {
	MemberBase
	name       string
	formalArgs []*LocalVarDecl
	typ        *AdtType
	adtName    string
}

func NewAdtConstructor(name string, formalArgs []*LocalVarDecl, pos Position, info Info, typ *AdtType, adtName string, errT ErrorTrafo) *AdtConstructor {
	x := &AdtConstructor{name: name, formalArgs: formalArgs, typ: typ, adtName: adtName}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	return x
}
func (*AdtConstructor) Is_ExtensionMember() {}
func (x *AdtConstructor) Name() string      { return x.name }
func (x *AdtConstructor) FormalArgs() []*LocalVarDecl { return x.formalArgs }
func (x *AdtConstructor) Typ() *AdtType     { return x.typ }
func (x *AdtConstructor) AdtName() string   { return x.adtName }
func (x *AdtConstructor) Pos() Position     { return x.pos }
func (x *AdtConstructor) Info() Info        { return x.info }
func (x *AdtConstructor) ErrT() ErrorTrafo  { return x.errT }

// ScopedDecls is val scopedDecls: Seq[Declaration] = formalArgs.
func (x *AdtConstructor) ScopedDecls() []Declaration { return rt.Up[Declaration](x.formalArgs) }

// TransitiveScopedDecls is Scope.transitiveScopedDecls.
func (x *AdtConstructor) TransitiveScopedDecls() []Declaration {
	return Scope_TransitiveScopedDecls(x, &x.ScopeMixin)
}

// GetMetadata is override def getMetadata: Seq[Any] = Seq(pos, info, errT).
func (x *AdtConstructor) GetMetadata() []any { return []any{x.pos, x.info, x.errT} }

// ExtensionSubnodes is override def extensionSubnodes: Seq[Node] = formalArgs.
func (x *AdtConstructor) ExtensionSubnodes() []Node { return rt.Up[Node](x.formalArgs) }

// PrettyPrint is override def prettyPrint: PrettyPrintPrimitives#Cont = text(name) <> parens(showVars(formalArgs)).
func (x *AdtConstructor) PrettyPrint() Cont {
	return ContCat(FastPrettyPrinter.Text(x.name), FastPrettyPrinter.Parens(FastPrettyPrinter.ShowVars(rt.Up[AnyLocalVarDecl](x.formalArgs))))
}

// WithChildren is override def withChildren(children: Seq[Any], pos: Option[(Position, Position)], forceRewrite: Boolean): this.type.
func (x *AdtConstructor) WithChildren(children []any, pos rt.Option[rt.Tuple2[Position, Position]], forceRewrite bool) Rewritable {
	if !forceRewrite && rt.Equal(x.Children(), children) && pos.IsEmpty() {
		return x
	}
	rt.Assert(len(children) == 2, func() string { return fmt.Sprintf("AdtConstructor : expected length 2 but got %d", len(children)) })
	first := rt.As[string](children[0])
	second := rt.CastSeq[*LocalVarDecl](children[1])
	return NewAdtConstructor(first, second, x.pos, x.info, x.typ, x.adtName, x.errT)
}

func (*AdtConstructor) ProductPrefix() string { return "AdtConstructor" }
func (x *AdtConstructor) ProductElements() []any { return []any{x.name, x.formalArgs} }
func (x *AdtConstructor) ConstructFrom(args []any) any {
	return NewAdtConstructor(rt.As[string](args[0]), rt.CastSeq[*LocalVarDecl](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[*AdtType](args[4]), rt.As[string](args[5]), rt.As[ErrorTrafo](args[6]))
}

// AdtConstructorObjT is the object AdtConstructor.
type AdtConstructorObjT struct{ _ byte }

// AdtConstructorObj is the singleton object AdtConstructor.
var AdtConstructorObj = &AdtConstructorObjT{}

// Apply is def apply(adt: Adt, name: String, formalArgs: Seq[LocalVarDecl])(pos, info, errT): AdtConstructor.
func (*AdtConstructorObjT) Apply(adt *Adt, name string, formalArgs []*LocalVarDecl, pos Position, info Info, errT ErrorTrafo) *AdtConstructor {
	typVarsMap := rt.MapFromSeq(rt.Zip(adt.TypVars(), rt.Map1(adt.TypVars(), func(tv *TypeVar) Type { return tv })))
	return NewAdtConstructor(name, formalArgs, pos, info, AdtTypeObj.Apply(adt, typVarsMap), adt.Name(), errT)
}

// AdtType is the case class AdtType(adtName: String, partialTypVarsMap: Map[TypeVar, Type])(typeParameters: Seq[TypeVar]) extends ExtensionType:
// this class represents a user-defined ADT type.
// See also the companion object below, which allows passing a Adt - this should be used in general for creation (so that typeParameters is
// guaranteed to be set correctly).
//
// adtName: The name of the underlying adt.
// partialTypVarsMap: Maps type parameters to (possibly concrete) types. May not map all type parameters, may even be empty.
// typeParameters: The type variables of the ADT type.
type AdtType struct {
	ExtensionTypeBase
	adtName           string
	partialTypVarsMap rt.Map[*TypeVar, Type]
	typeParameters    []*TypeVar
	typVarsMap        rt.Map[*TypeVar, Type]
	check             rt.Lazy[[]*ConsistencyError]
}

func NewAdtType(adtName string, partialTypVarsMap rt.Map[*TypeVar, Type], typeParameters []*TypeVar) *AdtType {
	x := &AdtType{adtName: adtName, partialTypVarsMap: partialTypVarsMap, typeParameters: typeParameters}
	x.InitSelf(x)
	// Map each type parameter `A` to `partialTypVarsMap(A)`, if defined, otherwise to `A` itself.
	// `typVarsMap` thus contains a mapping for each type parameter.
	x.typVarsMap = rt.MapFromSeq(rt.Map1(typeParameters, func(tp *TypeVar) rt.Tuple2[*TypeVar, Type] {
		if v, ok := partialTypVarsMap.Lookup(tp); ok {
			return rt.T2[*TypeVar, Type](tp, v)
		}
		return rt.T2[*TypeVar, Type](tp, tp)
	}))
	return x
}
func (*AdtType) Is_ExtensionType() {}
func (x *AdtType) AdtName() string { return x.adtName }
func (x *AdtType) PartialTypVarsMap() rt.Map[*TypeVar, Type] { return x.partialTypVarsMap }
func (x *AdtType) TypeParameters() []*TypeVar { return x.typeParameters }
func (x *AdtType) TypVarsMap() rt.Map[*TypeVar, Type] { return x.typVarsMap }

// Check is override lazy val check: Seq[ConsistencyError].
func (x *AdtType) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		if !rt.Equal(rt.SetOf(x.typeParameters...), x.typVarsMap.KeySet()) {
			return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("%s doesn't equal %s", rt.Str(rt.SetOf(x.typeParameters...)), rt.Str(x.typVarsMap.KeySet())), NoPosition)}
		}
		return nil
	})
}

// Substitute is override def substitute(newTypVarsMap: Map[TypeVar, Type]): Type:
// takes a mapping of type variables to types and substitutes all occurrences of those type variables with the corresponding type.
func (x *AdtType) Substitute(newTypVarsMap rt.Map[*TypeVar, Type]) Type {
	rt.Assert(rt.Equal(rt.SetOf(x.typVarsMap.Keys()...), rt.SetOf(x.typeParameters...)), nil)
	newTypeMap := rt.MapFromSeq(rt.Map1(x.typVarsMap.Entries(), func(kv rt.Tuple2[*TypeVar, Type]) rt.Tuple2[*TypeVar, Type] {
		return rt.T2[*TypeVar, Type](kv.F1, kv.F2.Substitute(newTypVarsMap))
	}))
	return NewAdtType(x.adtName, newTypeMap, x.typeParameters)
}

// IsConcrete is override def isConcrete: Boolean = typVarsMap.values.forall(_.isConcrete): is this a concrete type (i.e. no uninstantiated type variables)?
func (x *AdtType) IsConcrete() bool {
	return rt.Forall(x.typVarsMap.Values(), func(t Type) bool { return t.IsConcrete() })
}

// PrettyPrint is override def prettyPrint: PrettyPrintPrimitives#Cont.
func (x *AdtType) PrettyPrint() Cont {
	pp := FastPrettyPrinter
	typArgs := rt.Map1(x.typeParameters, func(t *TypeVar) Cont {
		return pp.Show(x.typVarsMap.GetOrElse(t, func() Type { return t }))
	})
	typArgsDoc := pp.Nil()
	if len(typArgs) != 0 {
		typArgsDoc = pp.Brackets(pp.Ssep(typArgs, ContCat(pp.Char(','), pp.Space())))
	}
	return ContCat(pp.Text(x.adtName), typArgsDoc)
}

// WithChildren is override def withChildren(children: Seq[Any], pos: Option[(Position, Position)], forceRewrite: Boolean): this.type.
func (x *AdtType) WithChildren(children []any, pos rt.Option[rt.Tuple2[Position, Position]], forceRewrite bool) Rewritable {
	if !forceRewrite && rt.Equal(x.Children(), children) && pos.IsEmpty() {
		return x
	}
	rt.Assert(len(children) == 2, func() string { return fmt.Sprintf("AdtType : expected length 2 but got %d", len(children)) })
	first := rt.As[string](children[0])
	second := rt.As[rt.Map[*TypeVar, Type]](children[1])
	return NewAdtType(first, second, x.typeParameters)
}

func (*AdtType) ProductPrefix() string { return "AdtType" }
func (x *AdtType) ProductElements() []any { return []any{x.adtName, x.partialTypVarsMap} }
func (x *AdtType) ConstructFrom(args []any) any {
	return NewAdtType(rt.As[string](args[0]), rt.As[rt.Map[*TypeVar, Type]](args[1]), rt.CastSeq[*TypeVar](args[2]))
}

// AdtTypeObjT is the object AdtType.
type AdtTypeObjT struct{ _ byte }

// AdtTypeObj is the singleton object AdtType.
var AdtTypeObj = &AdtTypeObjT{}

// Apply is def apply(adt: Adt, typVarsMap: Map[TypeVar, Type]): AdtType = AdtType(adt.name, typVarsMap)(adt.typVars).
func (*AdtTypeObjT) Apply(adt *Adt, typVarsMap rt.Map[*TypeVar, Type]) *AdtType {
	return NewAdtType(adt.Name(), typVarsMap, adt.TypVars())
}

// AdtConstructorApp is the case class AdtConstructorApp(name: String, args: Seq[Exp], typVarMap: Map[TypeVar, Type]) extends ExtensionExp:
// this class represents a user-defined adt constructor application.
// See also the companion object below, which allows passing a Adt constructor - this should be used in general for creation (so that typ is
// guaranteed to be set correctly).
//
// name: The name of the ADT constructor
// args: A sequence of expressions passed as arguments to the constructor
// typVarMap: Maps type parameters to (possibly concrete) types. May not map all type parameters, may even be empty.
// typ: The return type of the constructor
// adtName: The corresponding ADT name
type AdtConstructorApp struct {
	expBase
	name      string
	args      []Exp
	typVarMap rt.Map[*TypeVar, Type]
	typ_      Type
	adtName   string
	check     rt.Lazy[[]*ConsistencyError]
}

func NewAdtConstructorApp(name string, args []Exp, typVarMap rt.Map[*TypeVar, Type], pos Position, info Info, typ Type, adtName string, errT ErrorTrafo) *AdtConstructorApp {
	x := &AdtConstructorApp{name: name, args: args, typVarMap: typVarMap, adtName: adtName}
	x.pos, x.info, x.errT = pos, info, errT
	x.typ_ = typ
	x.InitSelf(x)
	return x
}
func (*AdtConstructorApp) Is_ExtensionExp() {}
func (x *AdtConstructorApp) Name() string     { return x.name }
func (x *AdtConstructorApp) Args() []Exp      { return x.args }
func (x *AdtConstructorApp) TypVarMap() rt.Map[*TypeVar, Type] { return x.typVarMap }
func (x *AdtConstructorApp) AdtName() string  { return x.adtName }
func (x *AdtConstructorApp) Pos() Position    { return x.pos }
func (x *AdtConstructorApp) Info() Info       { return x.info }
func (x *AdtConstructorApp) ErrT() ErrorTrafo { return x.errT }
func (x *AdtConstructorApp) Typ() Type        { return x.typ_ }

// Check is override lazy val check: Seq[ConsistencyError] = args.flatMap(Consistency.checkPure).
func (x *AdtConstructorApp) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.FlatMap(x.args, func(e Exp) []*ConsistencyError { return Consistency.CheckPure(e) })
	})
}

// PrettyPrint is override def prettyPrint.
func (x *AdtConstructorApp) PrettyPrint() Cont {
	pp := FastPrettyPrinter
	app := ContCat(pp.Text(x.name), pp.Parens(pp.Ssep(rt.Map1(x.args, func(e Exp) Cont { return pp.Show(e) }), ContCat(pp.Char(','), pp.Space()))))
	if x.typVarMap.NonEmpty() {
		// Type may be under-constrained, so to be safe we explicitly print out the type.
		return pp.Parens(ContPlus(ContCat(app, pp.Char(':')), pp.Show(x.typ_)))
	}
	return app
}

// ExtensionIsPure is override def extensionIsPure: Boolean = true.
func (*AdtConstructorApp) ExtensionIsPure() bool { return true }

// ExtensionSubnodes is override def extensionSubnodes: Seq[Node] = args ++ typVarMap.keys ++ typVarMap.values.
func (x *AdtConstructorApp) ExtensionSubnodes() []Node {
	return rt.Concat(rt.Up[Node](x.args), rt.Up[Node](x.typVarMap.Keys()), rt.Up[Node](x.typVarMap.Values()))
}

// VerifyExtExp is override def verifyExtExp(): VerificationResult.
func (x *AdtConstructorApp) VerifyExtExp() VerificationResult {
	rt.Assert(false, func() string { return "AdtConstructorApp: verifyExtExp has not been implemented." })
	return NewFailure([]AbstractError{NewConsistencyError("AdtConstructorApp: verifyExtExp has not been implemented.", x.pos)})
}

// WithChildren is override def withChildren(children: Seq[Any], pos: Option[(Position, Position)], forceRewrite: Boolean): this.type.
func (x *AdtConstructorApp) WithChildren(children []any, pos rt.Option[rt.Tuple2[Position, Position]], forceRewrite bool) Rewritable {
	if !forceRewrite && rt.Equal(x.Children(), children) && pos.IsEmpty() {
		return x
	}
	rt.Assert(len(children) == 3, func() string { return fmt.Sprintf("AdtConstructorApp : expected length 3 but got %d", len(children)) })
	first := rt.As[string](children[0])
	second := rt.CastSeq[Exp](children[1])
	third := rt.As[rt.Map[*TypeVar, Type]](children[2])
	return NewAdtConstructorApp(first, second, third, x.pos, x.info, x.typ_, x.adtName, x.errT)
}

// ExtensionIsValidTrigger is override def extensionIsValidTrigger(): Boolean = args.forall(a => !a.exists(Expressions.isForbiddenInTrigger)).
func (x *AdtConstructorApp) ExtensionIsValidTrigger() bool {
	return rt.Forall(x.args, func(a Exp) bool {
		return !rt.Exists(a.Iterator(), Expressions.IsForbiddenInTrigger)
	})
}

// ExtensionIsForbiddenInTrigger is override def extensionIsForbiddenInTrigger(): Boolean = false.
func (*AdtConstructorApp) ExtensionIsForbiddenInTrigger() bool { return false }

func (*AdtConstructorApp) ProductPrefix() string { return "AdtConstructorApp" }
func (x *AdtConstructorApp) ProductElements() []any { return []any{x.name, x.args, x.typVarMap} }
func (x *AdtConstructorApp) ConstructFrom(args []any) any {
	return NewAdtConstructorApp(rt.As[string](args[0]), rt.CastSeq[Exp](args[1]), rt.As[rt.Map[*TypeVar, Type]](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[Type](args[5]), rt.As[string](args[6]), rt.As[ErrorTrafo](args[7]))
}

// AdtConstructorAppObjT is the object AdtConstructorApp.
type AdtConstructorAppObjT struct{ _ byte }

// AdtConstructorAppObj is the singleton object AdtConstructorApp.
var AdtConstructorAppObj = &AdtConstructorAppObjT{}

// Apply is def apply(constructor: AdtConstructor, args: Seq[Exp], typVarMap: Map[TypeVar, Type])(pos, info, errT): AdtConstructorApp.
func (*AdtConstructorAppObjT) Apply(constructor *AdtConstructor, args []Exp, typVarMap rt.Map[*TypeVar, Type], pos Position, info Info, errT ErrorTrafo) *AdtConstructorApp {
	return NewAdtConstructorApp(constructor.Name(), args, typVarMap, pos, info, constructor.Typ().Substitute(typVarMap), constructor.AdtName(), errT)
}

// AdtDestructorApp is the case class AdtDestructorApp(name: String, rcv: Exp, typVarMap: Map[TypeVar, Type]) extends ExtensionExp:
// this class represents an adt destructor application.
// See also the companion object below, which allows passing a Adt - this should be used in general for creation (so that typ is guaranteed to
// be set correctly).
//
// name: The name of the argument of an ADT constructor the destructor corresponds to
// rcv: An expression on with the the destructor is applied
// typVarMap: Maps type parameters to (possibly concrete) types. May not map all type parameters, may even be empty.
// typ: The return type of the destructor
// adtName: The corresponding ADT name
type AdtDestructorApp struct {
	expBase
	name      string
	rcv       Exp
	typVarMap rt.Map[*TypeVar, Type]
	typ_      Type
	adtName   string
	check     rt.Lazy[[]*ConsistencyError]
}

func NewAdtDestructorApp(name string, rcv Exp, typVarMap rt.Map[*TypeVar, Type], pos Position, info Info, typ Type, adtName string, errT ErrorTrafo) *AdtDestructorApp {
	x := &AdtDestructorApp{name: name, rcv: rcv, typVarMap: typVarMap, adtName: adtName}
	x.pos, x.info, x.errT = pos, info, errT
	x.typ_ = typ
	x.InitSelf(x)
	return x
}
func (*AdtDestructorApp) Is_ExtensionExp() {}
func (x *AdtDestructorApp) Name() string     { return x.name }
func (x *AdtDestructorApp) Rcv() Exp         { return x.rcv }
func (x *AdtDestructorApp) TypVarMap() rt.Map[*TypeVar, Type] { return x.typVarMap }
func (x *AdtDestructorApp) AdtName() string  { return x.adtName }
func (x *AdtDestructorApp) Pos() Position    { return x.pos }
func (x *AdtDestructorApp) Info() Info       { return x.info }
func (x *AdtDestructorApp) ErrT() ErrorTrafo { return x.errT }
func (x *AdtDestructorApp) Typ() Type        { return x.typ_ }

// Check is override lazy val check: Seq[ConsistencyError] = Consistency.checkPure(rcv).
func (x *AdtDestructorApp) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return Consistency.CheckPure(x.rcv)
	})
}

// PrettyPrint is override def prettyPrint: PrettyPrintPrimitives#Cont = show(rcv) <> "." <> name.
func (x *AdtDestructorApp) PrettyPrint() Cont {
	return ContCat(ContCat(FastPrettyPrinter.Show(x.rcv), FastPrettyPrinter.Text(".")), FastPrettyPrinter.Text(x.name))
}

// ExtensionIsPure is override def extensionIsPure: Boolean = true.
func (*AdtDestructorApp) ExtensionIsPure() bool { return true }

// ExtensionSubnodes is override def extensionSubnodes: Seq[Node] = Seq(rcv) ++ typVarMap.keys ++ typVarMap.values.
func (x *AdtDestructorApp) ExtensionSubnodes() []Node {
	return rt.Concat([]Node{x.rcv}, rt.Up[Node](x.typVarMap.Keys()), rt.Up[Node](x.typVarMap.Values()))
}

// VerifyExtExp is override def verifyExtExp(): VerificationResult.
func (x *AdtDestructorApp) VerifyExtExp() VerificationResult {
	rt.Assert(false, func() string { return "AdtDestructorApp: verifyExtExp has not been implemented." })
	return NewFailure([]AbstractError{NewConsistencyError("AdtDestructorApp: verifyExtExp has not been implemented.", x.pos)})
}

// WithChildren is override def withChildren(children: Seq[Any], pos: Option[(Position, Position)], forceRewrite: Boolean): this.type.
func (x *AdtDestructorApp) WithChildren(children []any, pos rt.Option[rt.Tuple2[Position, Position]], forceRewrite bool) Rewritable {
	if !forceRewrite && rt.Equal(x.Children(), children) && pos.IsEmpty() {
		return x
	}
	rt.Assert(len(children) == 3, func() string { return fmt.Sprintf("AdtDestructorApp : expected length 3 but got %d", len(children)) })
	first := rt.As[string](children[0])
	second := rt.As[Exp](children[1])
	third := rt.As[rt.Map[*TypeVar, Type]](children[2])
	return NewAdtDestructorApp(first, second, third, x.pos, x.info, x.typ_, x.adtName, x.errT)
}

// ExtensionIsValidTrigger is override def extensionIsValidTrigger(): Boolean = !rcv.exists(Expressions.isForbiddenInTrigger).
func (x *AdtDestructorApp) ExtensionIsValidTrigger() bool {
	return !rt.Exists(x.rcv.Iterator(), Expressions.IsForbiddenInTrigger)
}

// ExtensionIsForbiddenInTrigger is override def extensionIsForbiddenInTrigger(): Boolean = false.
func (*AdtDestructorApp) ExtensionIsForbiddenInTrigger() bool { return false }

func (*AdtDestructorApp) ProductPrefix() string { return "AdtDestructorApp" }
func (x *AdtDestructorApp) ProductElements() []any { return []any{x.name, x.rcv, x.typVarMap} }
func (x *AdtDestructorApp) ConstructFrom(args []any) any {
	return NewAdtDestructorApp(rt.As[string](args[0]), rt.As[Exp](args[1]), rt.As[rt.Map[*TypeVar, Type]](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[Type](args[5]), rt.As[string](args[6]), rt.As[ErrorTrafo](args[7]))
}

// AdtDestructorAppObjT is the object AdtDestructorApp.
type AdtDestructorAppObjT struct{ _ byte }

// AdtDestructorAppObj is the singleton object AdtDestructorApp.
var AdtDestructorAppObj = &AdtDestructorAppObjT{}

// Apply is def apply(adt: Adt, name: String, rcv: Exp, typVarMap: Map[TypeVar, Type])(pos, info, errT): AdtDestructorApp.
func (*AdtDestructorAppObjT) Apply(adt *Adt, name string, rcv Exp, typVarMap rt.Map[*TypeVar, Type], pos Position, info Info, errT ErrorTrafo) *AdtDestructorApp {
	var matchingConstructors []*LocalVarDecl
	for _, c := range adt.Constructors() {
		for _, lv := range c.FormalArgs() {
			if lv.Name() == name {
				matchingConstructors = append(matchingConstructors, lv)
			}
		}
	}
	rt.Assert(len(matchingConstructors) == 1, func() string { return fmt.Sprintf("AdtDestructorApp : expected length 1 but got %d", len(matchingConstructors)) })
	typ := matchingConstructors[0].Typ()
	return NewAdtDestructorApp(name, rcv, typVarMap, pos, info, typ.Substitute(typVarMap), adt.Name(), errT)
}

// AdtDiscriminatorApp is the case class AdtDiscriminatorApp(name: String, rcv: Exp, typVarMap: Map[TypeVar, Type]) extends ExtensionExp:
// this class represents an adt discriminator application.
// See also the companion object below, which allows passing a Adt - this should be used in general for creation (so that adtName is
// guaranteed to be set correctly).
//
// name: The name of the argument of an ADT constructor the destructor corresponds to
// rcv: An expression on with the the destructor is applied
// typVarMap: Maps type parameters to (possibly concrete) types. May not map all type parameters, may even be empty.
// adtName: The corresponding ADT name
type AdtDiscriminatorApp struct {
	expBase
	name      string
	rcv       Exp
	typVarMap rt.Map[*TypeVar, Type]
	adtName   string
	check     rt.Lazy[[]*ConsistencyError]
}

func NewAdtDiscriminatorApp(name string, rcv Exp, typVarMap rt.Map[*TypeVar, Type], pos Position, info Info, adtName string, errT ErrorTrafo) *AdtDiscriminatorApp {
	x := &AdtDiscriminatorApp{name: name, rcv: rcv, typVarMap: typVarMap, adtName: adtName}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	return x
}
func (*AdtDiscriminatorApp) Is_ExtensionExp() {}
func (x *AdtDiscriminatorApp) Name() string     { return x.name }
func (x *AdtDiscriminatorApp) Rcv() Exp         { return x.rcv }
func (x *AdtDiscriminatorApp) TypVarMap() rt.Map[*TypeVar, Type] { return x.typVarMap }
func (x *AdtDiscriminatorApp) AdtName() string  { return x.adtName }
func (x *AdtDiscriminatorApp) Pos() Position    { return x.pos }
func (x *AdtDiscriminatorApp) Info() Info       { return x.info }
func (x *AdtDiscriminatorApp) ErrT() ErrorTrafo { return x.errT }

// Check is override lazy val check: Seq[ConsistencyError] = Consistency.checkPure(rcv).
func (x *AdtDiscriminatorApp) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return Consistency.CheckPure(x.rcv)
	})
}

// Typ is override def typ: Type = Bool.
func (*AdtDiscriminatorApp) Typ() Type { return Bool }

// PrettyPrint is override def prettyPrint: PrettyPrintPrimitives#Cont = show(rcv) <> ".is" <> name.
func (x *AdtDiscriminatorApp) PrettyPrint() Cont {
	return ContCat(ContCat(FastPrettyPrinter.Show(x.rcv), FastPrettyPrinter.Text(".is")), FastPrettyPrinter.Text(x.name))
}

// ExtensionIsPure is override def extensionIsPure: Boolean = true.
func (*AdtDiscriminatorApp) ExtensionIsPure() bool { return true }

// ExtensionSubnodes is override def extensionSubnodes: Seq[Node] = Seq(rcv) ++ typVarMap.keys ++ typVarMap.values.
func (x *AdtDiscriminatorApp) ExtensionSubnodes() []Node {
	return rt.Concat([]Node{x.rcv}, rt.Up[Node](x.typVarMap.Keys()), rt.Up[Node](x.typVarMap.Values()))
}

// VerifyExtExp is override def verifyExtExp(): VerificationResult.
func (x *AdtDiscriminatorApp) VerifyExtExp() VerificationResult {
	rt.Assert(false, func() string { return "AdtDiscriminatorApp: verifyExtExp has not been implemented." })
	return NewFailure([]AbstractError{NewConsistencyError("AdtDiscriminatorApp: verifyExtExp has not been implemented.", x.pos)})
}

// WithChildren is override def withChildren(children: Seq[Any], pos: Option[(Position, Position)], forceRewrite: Boolean): this.type.
func (x *AdtDiscriminatorApp) WithChildren(children []any, pos rt.Option[rt.Tuple2[Position, Position]], forceRewrite bool) Rewritable {
	if !forceRewrite && rt.Equal(x.Children(), children) && pos.IsEmpty() {
		return x
	}
	rt.Assert(len(children) == 3, func() string { return fmt.Sprintf("AdtDestructorApp : expected length 3 but got %d", len(children)) })
	first := rt.As[string](children[0])
	second := rt.As[Exp](children[1])
	third := rt.As[rt.Map[*TypeVar, Type]](children[2])
	return NewAdtDiscriminatorApp(first, second, third, x.pos, x.info, x.adtName, x.errT)
}

// ExtensionIsValidTrigger is override def extensionIsValidTrigger(): Boolean = false:
// since a discriminator desugars to ADT_tag(rcv) == name_tag, which contains an equality, it cannot be used anywhere inside a trigger.
func (*AdtDiscriminatorApp) ExtensionIsValidTrigger() bool { return false }

// ExtensionIsForbiddenInTrigger is override def extensionIsForbiddenInTrigger(): Boolean = true.
func (*AdtDiscriminatorApp) ExtensionIsForbiddenInTrigger() bool { return true }

func (*AdtDiscriminatorApp) ProductPrefix() string { return "AdtDiscriminatorApp" }
func (x *AdtDiscriminatorApp) ProductElements() []any { return []any{x.name, x.rcv, x.typVarMap} }
func (x *AdtDiscriminatorApp) ConstructFrom(args []any) any {
	return NewAdtDiscriminatorApp(rt.As[string](args[0]), rt.As[Exp](args[1]), rt.As[rt.Map[*TypeVar, Type]](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[string](args[5]), rt.As[ErrorTrafo](args[6]))
}

// AdtDiscriminatorAppObjT is the object AdtDiscriminatorApp.
type AdtDiscriminatorAppObjT struct{ _ byte }

// AdtDiscriminatorAppObj is the singleton object AdtDiscriminatorApp.
var AdtDiscriminatorAppObj = &AdtDiscriminatorAppObjT{}

// Apply is def apply(adt: Adt, name: String, rcv: Exp, typVarMap: Map[TypeVar, Type])(pos, info, errT): AdtDiscriminatorApp.
func (*AdtDiscriminatorAppObjT) Apply(adt *Adt, name string, rcv Exp, typVarMap rt.Map[*TypeVar, Type], pos Position, info Info, errT ErrorTrafo) *AdtDiscriminatorApp {
	return NewAdtDiscriminatorApp(name, rcv, typVarMap, pos, info, adt.Name(), errT)
}
