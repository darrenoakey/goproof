// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/interfaces/PolymorphValueComponentImpl.scala.
//
// The translator Context and library.Generator must use the same flat Silver types.
//
// Scala default arguments (vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos) are passed explicitly.
// Scala's `lazy val (boxFunc, unboxFunc)` is realised by funcs(), which sets isUsed on first access.
// Scala's `genAxioms ::= axiom` prepends, so genAxioms is kept with the newest axiom first.
package interfaces

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/context"
	"gobra-direct/translator/library"
	"gobra-direct/translator/names"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// PolymorphValueInterfaceHandle is the view of the interface and type components used by the polymorphic value.
type PolymorphValueInterfaceHandle interface {
	// Typ returns type of an interface.
	Typ(polyType vpr.Type, ctx context.Context) vpr.Type

	// Create creates an interface.
	Create(polyVal vpr.Exp, dynType vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp

	// DynTypeOf returns dynamic type of an interface.
	DynTypeOf(itf vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp

	// PolyValOf returns polymorphic value of an interface.
	PolyValOf(itf vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp

	// TypeToExpr translates Gobra types into Viper type expressions.
	TypeToExpr(typ in.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp
}

// componentHandle adapts InterfaceComponent and TypeComponent to PolymorphValueInterfaceHandle;
// it is the Go counterpart of the Scala secondary constructor this(interfaces, types).
type componentHandle struct {
	interfaces InterfaceComponent
	types      TypeComponent
}

func (h componentHandle) Typ(polyType vpr.Type, ctx context.Context) vpr.Type {
	return h.interfaces.Typ(polyType, h.types.Typ(ctx), ctx)
}

func (h componentHandle) Create(polyVal vpr.Exp, dynType vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	return h.interfaces.Create(polyVal, dynType, pos, info, errT, ctx)
}

func (h componentHandle) DynTypeOf(itf vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	return h.interfaces.DynTypeOf(itf, pos, info, errT, ctx)
}

func (h componentHandle) PolyValOf(itf vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	return h.interfaces.PolyValOf(itf, pos, info, errT, ctx)
}

func (h componentHandle) TypeToExpr(typ in.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	return h.types.TypeToExpr(typ, pos, info, errT, ctx)
}

// PolymorphValueComponentImpl is the domain-based implementation of PolymorphValueComponent.
type PolymorphValueComponentImpl struct {
	handle PolymorphValueInterfaceHandle

	imageType       vpr.Type
	domainName      string
	extraDomainName string
	typeVar         *vpr.TypeVar

	funcPair rt.Lazy[rt.Tuple2[*vpr.DomainFunc, *vpr.DomainFunc]]

	genAxiomTypes []in.Type
	genAxioms    []vpr.DomainAxiom

	isUsed bool
}

var _ PolymorphValueComponent = (*PolymorphValueComponentImpl)(nil)

// NewPolymorphValueComponentImpl creates the component over an explicit interface handle.
func NewPolymorphValueComponentImpl(handle PolymorphValueInterfaceHandle) *PolymorphValueComponentImpl {
	domainName := names.PolyValueDomain
	return &PolymorphValueComponentImpl{
		handle:          handle,
		imageType:       vpr.Ref,
		domainName:      domainName,
		extraDomainName: domainName + "AdditionalAxioms",
		typeVar:         vpr.NewTypeVar("T"),
	}
}

// NewPolymorphValueComponentImplFromComponents is the Go counterpart of the Scala secondary constructor
// this(interfaces, types).
func NewPolymorphValueComponentImplFromComponents(interfaces InterfaceComponent, types TypeComponent) *PolymorphValueComponentImpl {
	return NewPolymorphValueComponentImpl(componentHandle{interfaces: interfaces, types: types})
}

// funcs realises the Scala lazy val (boxFunc, unboxFunc); first access marks the component as used.
//
//	function box(x: T): Ref
//	function unbox(y: Ref): T
func (c *PolymorphValueComponentImpl) funcs() (*vpr.DomainFunc, *vpr.DomainFunc) {
	pair := c.funcPair.Get(func() rt.Tuple2[*vpr.DomainFunc, *vpr.DomainFunc] {
		xDecl := vpr.NewLocalVarDecl("x", c.typeVar, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		yDecl := vpr.NewLocalVarDecl("y", c.imageType, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

		boxFunc := vpr.NewDomainFunc(
			names.PolyValueBoxFunc+"_"+c.domainName,
			[]vpr.AnyLocalVarDecl{xDecl},
			c.imageType,
			false, rt.None[string](), vpr.NoPosition, vpr.NoInfo,
			c.domainName, vpr.NoTrafos,
		)
		unboxFunc := vpr.NewDomainFunc(
			names.PolyValueUnboxFunc+"_"+c.domainName,
			[]vpr.AnyLocalVarDecl{yDecl},
			c.typeVar,
			false, rt.None[string](), vpr.NoPosition, vpr.NoInfo,
			c.domainName, vpr.NoTrafos,
		)

		c.isUsed = true
		return rt.T2(boxFunc, unboxFunc)
	})
	return pair.F1, pair.F2
}

// Typ returns the type of the polymorphic value.
func (c *PolymorphValueComponentImpl) Typ(ctx context.Context) vpr.Type {
	return c.imageType
}

// Box puts the expression into a polymorphic value.
func (c *PolymorphValueComponentImpl) Box(arg vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	if rt.Equal(arg.Typ(), c.imageType) {
		return arg
	}
	boxFunc, _ := c.funcs()
	return vpr.DomainFuncAppObj.Apply(boxFunc, []vpr.Exp{arg}, rt.MapOf(rt.T2(c.typeVar, arg.Typ())), pos, info, errT)
}

// Unbox extracts an expression of the given type from the polymorphic value.
func (c *PolymorphValueComponentImpl) Unbox(arg vpr.Exp, typ in.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	vprType := ctx.Typ(typ)
	if rt.Equal(vprType, c.imageType) {
		return arg
	}
	c.genAxiom(typ, ctx)
	_, unboxFunc := c.funcs()
	return vpr.DomainFuncAppObj.Apply(unboxFunc, []vpr.Exp{arg}, rt.MapOf(rt.T2(c.typeVar, vprType)), pos, info, errT)
}

// genAxiom generates the following axiom (once per type t):
//
//	// If T is a finite type:
//	axiom {
//	  forall y: Itf :: {(unbox(polyValOf(y)): [T])} typeOf(y) == [T] ==> box((unbox(polyValOf(y)): [T])) == polyValOf(y)
//	}
//
//	// Otherwise:
//	axiom { forall y: Ref :: {(unbox(y): [T])} box((unbox(y): [T])) == y }
//
// The first axiom is conservative, but also complete. The second axiom is more lightweight.
func (c *PolymorphValueComponentImpl) genAxiom(t in.Type, ctx context.Context) {
	for _, seen := range c.genAxiomTypes {
		if in.EqualTypes(t, seen) {
			return
		}
	}
	c.genAxiomTypes = append(c.genAxiomTypes, t)

	vprT := ctx.Typ(t)
	typeVarMap := rt.MapOf(rt.T2(c.typeVar, vprT))

	boxApp := func(arg vpr.Exp) *vpr.DomainFuncApp {
		boxFunc, _ := c.funcs()
		return vpr.DomainFuncAppObj.Apply(boxFunc, []vpr.Exp{arg}, typeVarMap, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	}
	unboxApp := func(arg vpr.Exp) *vpr.DomainFuncApp {
		_, unboxFunc := c.funcs()
		return vpr.DomainFuncAppObj.Apply(unboxFunc, []vpr.Exp{arg}, typeVarMap, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	}

	var axiom vpr.DomainAxiom
	if finiteCardinality(t, ctx.LookupDefinedT) {
		yDecl := vpr.NewLocalVarDecl("y", c.handle.Typ(c.imageType, ctx), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		y := yDecl.LocalVar()
		z := c.handle.PolyValOf(y, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos, ctx) // polyValOf(y)

		axiom = vpr.NewAnonymousDomainAxiom(
			vpr.NewForall(
				[]*vpr.LocalVarDecl{yDecl},
				[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{unboxApp(z)}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
				vpr.NewImplies(
					// typeOf(y) == [T]
					vpr.NewEqCmp(
						c.handle.DynTypeOf(y, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos, ctx),
						c.handle.TypeToExpr(t, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos, ctx),
						vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
					),
					// box((unbox(polyValOf(y)): [T])) == polyValOf(y)
					vpr.NewEqCmp(boxApp(unboxApp(z)), z, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
					vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
				),
				vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
			),
			vpr.NoPosition, vpr.NoInfo,
			c.extraDomainName, vpr.NoTrafos,
		)
	} else {
		yDecl := vpr.NewLocalVarDecl("y", c.imageType, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		y := yDecl.LocalVar()

		axiom = vpr.NewAnonymousDomainAxiom(
			vpr.NewForall(
				[]*vpr.LocalVarDecl{yDecl},
				[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{unboxApp(y)}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
				// box((unbox(y): [T])) == y
				vpr.NewEqCmp(boxApp(unboxApp(y)), y, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
				vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
			),
			vpr.NoPosition, vpr.NoInfo,
			c.extraDomainName, vpr.NoTrafos,
		)
	}

	c.genAxioms = append([]vpr.DomainAxiom{axiom}, c.genAxioms...)
}

// genDomain generates the following domains:
//
//	domain Poly[T] {
//	  function box(x: T): Ref
//	  function unbox(y: Ref): T
//	  axiom { forall x: T :: {box(x)} (unbox(box(x)): T) == x }
//	}
//
//	domain PolyAdditionalAxioms {
//	  // contains generated axioms [[genAxioms]]
//	}
func (c *PolymorphValueComponentImpl) genDomain() []vpr.Member {
	typeVars := []*vpr.TypeVar{c.typeVar}
	typeVarMap := rt.MapOf(rt.T2(c.typeVar, vpr.Type(c.typeVar)))

	xDecl := vpr.NewLocalVarDecl("x", c.typeVar, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	x := xDecl.LocalVar()

	boxApp := func(arg vpr.Exp) *vpr.DomainFuncApp {
		boxFunc, _ := c.funcs()
		return vpr.DomainFuncAppObj.Apply(boxFunc, []vpr.Exp{arg}, typeVarMap, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	}
	unboxApp := func(arg vpr.Exp) *vpr.DomainFuncApp {
		_, unboxFunc := c.funcs()
		return vpr.DomainFuncAppObj.Apply(unboxFunc, []vpr.Exp{arg}, typeVarMap, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	}

	boxInj := vpr.NewAnonymousDomainAxiom(
		vpr.NewForall(
			[]*vpr.LocalVarDecl{xDecl},
			[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{boxApp(x)}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
			vpr.NewEqCmp(unboxApp(boxApp(x)), x, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		),
		vpr.NoPosition, vpr.NoInfo,
		c.domainName, vpr.NoTrafos,
	)

	boxFunc, unboxFunc := c.funcs()
	mainDomain := vpr.NewDomain(
		c.domainName,
		[]*vpr.DomainFunc{boxFunc, unboxFunc},
		[]vpr.DomainAxiom{boxInj},
		typeVars, rt.None[rt.Map[string, string]](),
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)

	if len(c.genAxioms) == 0 {
		return []vpr.Member{mainDomain}
	}
	extraDomain := vpr.NewDomain(
		c.extraDomainName,
		nil,
		c.genAxioms,
		nil, rt.None[rt.Map[string, string]](),
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)
	return []vpr.Member{mainDomain, extraDomain}
}

// Finalize adds the generated domains if the component was used (Scala override finalize).
func (c *PolymorphValueComponentImpl) Finalize(addMemberFn func(vpr.Member)) {
	if c.isUsed {
		for _, m := range c.genDomain() {
			addMemberFn(m)
		}
	}
}

// finiteCardinality returns whether typ has finite cardinality.
func finiteCardinality(typ in.Type, lookup func(*in.DefinedT) in.Type) bool {
	if context.MatchSh(typ) {
		return false
	}
	switch t := typ.(type) {
	case *in.DefinedT:
		return finiteCardinality(lookup(t), lookup)
	case *in.BoolT, *in.VoidT:
		return true
	case *in.ArrayT:
		return t.Length.Sign() == 0 || finiteCardinality(t.Elems, lookup)
	case *in.StructT:
		for _, f := range t.Fields.Values() {
			if !finiteCardinality(f.Typ, lookup) {
				return false
			}
		}
		return true
	case *in.TupleT:
		for _, e := range t.Ts {
			if !finiteCardinality(e, lookup) {
				return false
			}
		}
		return true
	case *in.OptionT:
		return finiteCardinality(t.T, lookup)
	default:
		return false
	}
}

// Ensure the Generator contract is satisfied by the component.
var _ library.Generator = (*PolymorphValueComponentImpl)(nil)
