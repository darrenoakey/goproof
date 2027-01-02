// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/interfaces/TypeComponentImpl.scala.
//
// The Context, library.Generator and translator/util.BigAnd must use flat Silver types.
//
// Scala default arguments (vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos) are passed explicitly.
// Scala lazy vals (tagFunc, comparableTypeFunc, behavioralSubtypeFunc) are realised by accessor methods
// that prepend to genFuncs on first access, preserving Scala's evaluation order.
// Scala `x ::= e` prepends, `x :::= l` prepends a list, `x ++= l` appends.
package interfaces

import (
	"fmt"
	"strings"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/ast/ast_internal/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	typebounds "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// TypeComponentImpl is the domain-based implementation of TypeComponent.
type TypeComponentImpl struct {
	domainName string
	domainType vpr.Type

	genFuncs  []*vpr.DomainFunc
	genAxioms []vpr.DomainAxiom

	tagFuncV    rt.Lazy[*vpr.DomainFunc]
	comparableV rt.Lazy[*vpr.DomainFunc]
	behavioralV rt.Lazy[*vpr.DomainFunc]

	generatedBehaviouralSubtypeAxioms bool

	// Set of serialized type names of types (which guarantees that type synonyms are serialized to the same value).
	preciseTypes map[string]struct{}

	// Maps serialized type names (which guarantees that type synonyms are serialized to the same value) to DomainFunc.
	genTypesMap map[string]*vpr.DomainFunc
}

var _ TypeComponent = (*TypeComponentImpl)(nil)

// NewTypeComponentImpl creates the type component with an empty generated domain.
func NewTypeComponentImpl() *TypeComponentImpl {
	domainName := names.TypesDomain
	return &TypeComponentImpl{
		domainName:   domainName,
		domainType:   vpr.NewDomainType(domainName, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), nil),
		preciseTypes: map[string]struct{}{},
		genTypesMap:  map[string]*vpr.DomainFunc{},
	}
}

func (c *TypeComponentImpl) functionName(name string) string {
	return name + "_" + c.domainName
}

// serialize returns the serialized name for the type function of a type head.
func (c *TypeComponentImpl) serialize(head theory.TypeHead) string {
	switch h := head.(type) {
	case *theory.BoolHD:
		return "bool"
	case *theory.Float32HD:
		return "float32"
	case *theory.Float64HD:
		return "float64"
	case *theory.StringHD:
		return "string"
	case *theory.PointerHD:
		return "pointer"
	case *theory.ArrayHD:
		return fmt.Sprintf("array%d", h.Size)
	case *theory.SliceHD:
		return "slice"
	case *theory.MapHD:
		return "map"
	case *theory.ChannelHD:
		return "channel"
	case *theory.NilHD:
		return "nil"
	case *theory.UnitHD:
		return "unit"
	case *theory.PermHD:
		return "perm"
	case *theory.SortHD:
		return "sort"
	case *theory.SeqHD:
		return "seq"
	case *theory.SetHD:
		return "set"
	case *theory.MSetHD:
		return "mset"
	case *theory.MathMapHD:
		return "dict"
	case *theory.OptionHD:
		return "option"
	case *theory.FunctionHD:
		return fmt.Sprintf("func%d", h.Arity)
	case *theory.TupleHD:
		return fmt.Sprintf("tuple%d", h.Arity)
	case *theory.PredHD:
		return fmt.Sprintf("pred%d", h.Arity)

	case *theory.DefinedHD:
		return h.Name
	case *theory.InterfaceHD:
		return h.Name
	case *theory.DomainHD:
		return h.Name
	case *theory.AdtHD:
		return h.Name
	case *theory.AdtClauseHD:
		return h.Name

	case *theory.IntHD:
		// For identical types a representative is picked.
		switch h.Kind {
		case typebounds.Rune:
			return typebounds.SignedInteger32.Name()
		case typebounds.UnsignedInteger8:
			return typebounds.Byte.Name()
		default:
			return h.Kind.Name()
		}

	case *theory.StructHD:
		fields := make([]string, 0, len(h.Fields))
		for _, fg := range h.Fields {
			if fg.Ghost {
				fields = append(fields, fg.Name+"G")
			} else {
				fields = append(fields, fg.Name+"A")
			}
		}
		return "struct_" + strings.Join(fields, "_")
	}
	panic(fmt.Sprintf("serialize: unsupported type head %T", head))
}

// prependFuncs performs Scala `genFuncs :::= fs`.
func (c *TypeComponentImpl) prependFuncs(fs ...*vpr.DomainFunc) {
	c.genFuncs = append(append([]*vpr.DomainFunc{}, fs...), c.genFuncs...)
}

// prependAxiom performs Scala `genAxioms ::= ax`.
func (c *TypeComponentImpl) prependAxiom(ax vpr.DomainAxiom) {
	c.genAxioms = append([]vpr.DomainAxiom{ax}, c.genAxioms...)
}

// tagFunc generates:
//
//	Type += {
//	  function tag(Type): Int
//	}
func (c *TypeComponentImpl) tagFunc() *vpr.DomainFunc {
	return c.tagFuncV.Get(func() *vpr.DomainFunc {
		fn := vpr.NewDomainFunc(
			c.functionName("tag"),
			[]vpr.AnyLocalVarDecl{vpr.NewLocalVarDecl("t", c.domainType, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
			vpr.Int,
			false, rt.None[string](), vpr.NoPosition, vpr.NoInfo,
			c.domainName, vpr.NoTrafos,
		)
		c.prependFuncs(fn)
		return fn
	})
}

// comparableTypeFunc generates:
//
//	Type += {
//	  function comparableType(Type): Bool
//	}
func (c *TypeComponentImpl) comparableTypeFunc() *vpr.DomainFunc {
	return c.comparableV.Get(func() *vpr.DomainFunc {
		fn := vpr.NewDomainFunc(
			c.functionName("comparableType"),
			[]vpr.AnyLocalVarDecl{vpr.NewLocalVarDecl("t", c.domainType, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
			vpr.Bool,
			false, rt.None[string](), vpr.NoPosition, vpr.NoInfo,
			c.domainName, vpr.NoTrafos,
		)
		c.prependFuncs(fn)
		return fn
	})
}

// behavioralSubtypeFunc generates:
//
//	Type += {
//	  function behavioral_subtype(Type, Type): Bool
//	  axiom { forall a, b, c :: {behavioral_subtype(a,b), behavioral_subtype(b,c)}
//	    behavioral_subtype(a,b) && behavioral_subtype(b,c) ==> behavioral_subtype(a,c) }
//	  axiom { forall a :: {behavioral_subtype(a,a)} behavioral_subtype(a,a) }
//	  axiom { forall a :: {behavioral_subtype(t, empty)} behavioral_subtype(t, empty) }
//	}
func (c *TypeComponentImpl) behavioralSubtypeFunc() *vpr.DomainFunc {
	return c.behavioralV.Get(func() *vpr.DomainFunc {
		fn := vpr.NewDomainFunc(
			c.functionName("behavioral_subtype"),
			[]vpr.AnyLocalVarDecl{
				vpr.NewLocalVarDecl("l", c.domainType, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
				vpr.NewLocalVarDecl("r", c.domainType, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			},
			vpr.Bool,
			false, rt.None[string](), vpr.NoPosition, vpr.NoInfo,
			c.domainName, vpr.NoTrafos,
		)
		c.prependFuncs(fn)
		return fn
	})
}

func (c *TypeComponentImpl) genBehavioralSubtypeAxioms(ctx context.Context) {
	if c.generatedBehaviouralSubtypeAxioms {
		return
	}
	c.generatedBehaviouralSubtypeAxioms = true

	aDecl := vpr.NewLocalVarDecl("a", c.domainType, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	a := aDecl.LocalVar()
	bDecl := vpr.NewLocalVarDecl("b", c.domainType, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	b := bDecl.LocalVar()
	cDecl := vpr.NewLocalVarDecl("c", c.domainType, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	cv := cDecl.LocalVar()

	subtype := c.behavioralSubtypeFunc()
	appAB := vpr.DomainFuncAppObj.Apply(subtype, []vpr.Exp{a, b}, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	appBC := vpr.DomainFuncAppObj.Apply(subtype, []vpr.Exp{b, cv}, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	appAC := vpr.DomainFuncAppObj.Apply(subtype, []vpr.Exp{a, cv}, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	transitivity := vpr.NewAnonymousDomainAxiom(
		vpr.NewForall(
			[]*vpr.LocalVarDecl{aDecl, bDecl, cDecl},
			[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{appAB, appBC}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
			vpr.NewImplies(
				vpr.NewAnd(appAB, appBC, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
				appAC,
				vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
			),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		),
		vpr.NoPosition, vpr.NoInfo,
		c.domainName, vpr.NoTrafos,
	)

	appAA := vpr.DomainFuncAppObj.Apply(subtype, []vpr.Exp{a, a}, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	reflexivity := vpr.NewAnonymousDomainAxiom(
		vpr.NewForall(
			[]*vpr.LocalVarDecl{aDecl},
			[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{appAA}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
			appAA,
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		),
		vpr.NoPosition, vpr.NoInfo,
		c.domainName, vpr.NoTrafos,
	)

	emptyTyp := c.TypeApp(theory.EmptyInterfaceHD, nil, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos, ctx)
	appAEmpty := vpr.DomainFuncAppObj.Apply(subtype, []vpr.Exp{a, emptyTyp}, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	empty := vpr.NewAnonymousDomainAxiom(
		vpr.NewForall(
			[]*vpr.LocalVarDecl{aDecl},
			[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{appAEmpty}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
			appAEmpty,
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		),
		vpr.NoPosition, vpr.NoInfo,
		c.domainName, vpr.NoTrafos,
	)

	// Scala: genAxioms ::= transitivity; genAxioms ::= reflexivity; genAxioms ::= empty
	c.prependAxiom(transitivity)
	c.prependAxiom(reflexivity)
	c.prependAxiom(empty)
}

// genPreciseEqualityAxiomsHead generates:
//
//	Type += {
//	  function name(args): Type
//	  function nameGet0(Type): 'args[0]'
//	  ...
//	  function nameGetN(Type): 'args[N]'
//	  axiom { forall x0, ..., xN :: {name(x0, ..., xN)}
//	    nameGet0(name(x0, ..., xN)) == x0 && ... && nameGetN(name(x0, ..., xN)) == xN }
//	}
func (c *TypeComponentImpl) genPreciseEqualityAxiomsHead(typeHead theory.TypeHead, args []vpr.Type, ctx context.Context) {
	name := c.serialize(typeHead)

	if len(args) == 0 {
		return
	}
	if _, seen := c.preciseTypes[name]; seen {
		return
	}
	c.preciseTypes[name] = struct{}{}

	funArgDecl := vpr.NewLocalVarDecl("t", c.domainType, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	getterVarDecls := make([]*vpr.LocalVarDecl, len(args))
	for idx, t := range args {
		getterVarDecls[idx] = vpr.NewLocalVarDecl(fmt.Sprintf("x%d", idx), t, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	}

	getters := make([]*vpr.DomainFunc, len(args))
	for idx, t := range args {
		getters[idx] = vpr.NewDomainFunc(
			c.functionName(fmt.Sprintf("get_%d_%s", idx, name)),
			[]vpr.AnyLocalVarDecl{funArgDecl},
			t,
			false, rt.None[string](), vpr.NoPosition, vpr.NoInfo,
			c.domainName, vpr.NoTrafos,
		)
	}

	localVars := make([]vpr.Exp, len(getterVarDecls))
	for i, d := range getterVarDecls {
		localVars[i] = d.LocalVar()
	}
	funcApp := c.TypeApp(typeHead, localVars, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos, ctx)

	getterApps := make([]vpr.Exp, len(getters))
	for i, f := range getters {
		getterApps[i] = vpr.DomainFuncAppObj.Apply(f, []vpr.Exp{funcApp}, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	}
	eqs := make([]vpr.Exp, len(getterApps))
	for i, getterApp := range getterApps {
		eqs[i] = vpr.NewEqCmp(getterApp, getterVarDecls[i].LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	}

	axiom := vpr.NewAnonymousDomainAxiom(
		vpr.NewForall(
			getterVarDecls,
			[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{funcApp}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
			util.BigAnd(eqs, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		),
		vpr.NoPosition, vpr.NoInfo,
		c.domainName, vpr.NoTrafos,
	)

	c.genFuncs = append(c.genFuncs, getters...)
	c.prependAxiom(axiom)
}

// genTypeFunc generates:
//
//	Type += {
//	  function name(args): Type
//	  unique function name_args_tag(): Int
//	  axiom { forall args :: {name(args)} tag(name(args)) == name_args_tag() }
//	  // if comparability is Comparable
//	  axiom { forall args :: {comparable(name(args))} comparable(name(args)) == true }
//	  // if comparability is NonComparable or Dynamic
//	  axiom { forall args :: {comparable(name(args))} comparable(name(args)) == false }
//	  // if comparability is Recursive
//	  axiom { forall args :: {comparable(name(args))}
//	    comparable(name(args)) == comparable(args0) && .. && comparable(argsN) }
//	}
func (c *TypeComponentImpl) genTypeFunc(typeHead theory.TypeHead, args []vpr.Type, ctx context.Context) *vpr.DomainFunc {
	name := c.serialize(typeHead)
	if fn, ok := c.genTypesMap[name]; ok {
		return fn
	}

	varsDecl := make([]*vpr.LocalVarDecl, len(args))
	for i, t := range args {
		varsDecl[i] = vpr.NewLocalVarDecl(fmt.Sprintf("p%d", i), t, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	}
	vars := make([]vpr.Exp, len(varsDecl))
	for i, decl := range varsDecl {
		vars[i] = decl.LocalVar()
	}

	fn := vpr.NewDomainFunc(c.functionName(name), rt.Up[vpr.AnyLocalVarDecl](varsDecl), c.domainType, false, rt.None[string](), vpr.NoPosition, vpr.NoInfo, c.domainName, vpr.NoTrafos)
	funcApp := vpr.DomainFuncAppObj.Apply(fn, vars, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	tagValueFunc := vpr.NewDomainFunc(c.functionName(name)+"_tag", nil, vpr.Int, true, rt.None[string](), vpr.NoPosition, vpr.NoInfo, c.domainName, vpr.NoTrafos)
	tagValueFuncApp := vpr.DomainFuncAppObj.Apply(tagValueFunc, nil, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	// tagAxiom
	var tagAxiom vpr.DomainAxiom
	{
		tag := c.tagFunc()
		tagApp := vpr.DomainFuncAppObj.Apply(tag, []vpr.Exp{funcApp}, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		eq := vpr.NewEqCmp(tagApp, tagValueFuncApp, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		tagAxiom = vpr.NewAnonymousDomainAxiom(
			c.quantifyIfArgs(args, varsDecl, funcApp, eq),
			vpr.NoPosition, vpr.NoInfo,
			c.domainName, vpr.NoTrafos,
		)
	}

	// comparableAxiom
	var comparableAxiom vpr.DomainAxiom
	{
		var rhs vpr.Exp
		switch theory.CompareKind(typeHead, ctx.LookupDefinedT) {
		case theory.KindComparable:
			rhs = vpr.NewTrueLit(vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		case theory.KindNonComparable, theory.KindDynamic:
			rhs = vpr.NewFalseLit(vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		case theory.KindRecursive:
			// only arguments of type 'Type' have to be comparable
			var typVars []vpr.Exp
			for _, v := range vars {
				if rt.Equal(v.Typ(), c.domainType) {
					typVars = append(typVars, v)
				}
			}
			conjuncts := make([]vpr.Exp, len(typVars))
			for i, v := range typVars {
				conjuncts[i] = vpr.DomainFuncAppObj.Apply(c.comparableTypeFunc(), []vpr.Exp{v}, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
			}
			rhs = util.BigAnd(conjuncts, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		}

		comp := c.comparableTypeFunc()
		comparableApp := vpr.DomainFuncAppObj.Apply(comp, []vpr.Exp{funcApp}, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		eq := vpr.NewEqCmp(comparableApp, rhs, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		comparableAxiom = vpr.NewAnonymousDomainAxiom(
			c.quantifyIfArgs(args, varsDecl, comparableApp, eq),
			vpr.NoPosition, vpr.NoInfo,
			c.domainName, vpr.NoTrafos,
		)
	}

	// Scala: genFuncs :::= List(func, tagValueFunc); genAxioms ::= tagAxiom; genAxioms ::= comparableAxiom
	c.prependFuncs(fn, tagValueFunc)
	c.prependAxiom(tagAxiom)
	c.prependAxiom(comparableAxiom)
	c.genBehavioralSubtypeAxioms(ctx)

	c.genTypesMap[name] = fn
	return fn
}

// quantifyIfArgs returns eq directly if there are no arguments, otherwise forall varsDecl with trigger.
func (c *TypeComponentImpl) quantifyIfArgs(args []vpr.Type, varsDecl []*vpr.LocalVarDecl, trigger vpr.Exp, eq vpr.Exp) vpr.Exp {
	if len(args) == 0 {
		return eq
	}
	return vpr.NewForall(varsDecl, []*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{trigger}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)}, eq, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
}

// Typ returns the type of Viper expressions encoding Gobra types.
func (c *TypeComponentImpl) Typ(ctx context.Context) vpr.Type {
	return c.domainType
}

// TypeToExpr translates Gobra types into Viper type expressions.
func (c *TypeComponentImpl) TypeToExpr(typ in.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	// Scala evaluates typeHead(typ), then recursively encodes each direct child
	// from left to right, before constructing this type's application.
	head := theory.TypeHeadOf(typ)
	children := theory.ChildrenOfType(typ)
	args := make([]vpr.Exp, len(children))
	for i, child := range children {
		args[i] = c.TypeToExpr(child, pos, info, errT, ctx)
	}
	return c.TypeApp(head, args, pos, info, errT, ctx)
}

// GenPreciseEqualityAxioms generates precise equality axioms for typ.
func (c *TypeComponentImpl) GenPreciseEqualityAxioms(typ in.Type, ctx context.Context) {
	for _, hd := range theory.TypeTree(typ).ToVector() {
		n := theory.Arity(hd)
		if n == 0 {
			// already precise
			continue
		}
		args := make([]vpr.Type, n)
		for i := range args {
			args[i] = c.domainType
		}
		c.genPreciseEqualityAxiomsHead(hd, args, ctx)
	}
}

// BehavioralSubtype is the behavioral subtype relation.
func (c *TypeComponentImpl) BehavioralSubtype(subType vpr.Exp, superType vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	subtype := c.behavioralSubtypeFunc()
	return vpr.DomainFuncAppObj.Apply(subtype, []vpr.Exp{subType, superType}, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), pos, info, errT)
}

// IsComparableType returns whether a type is comparable.
func (c *TypeComponentImpl) IsComparableType(typ vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	comp := c.comparableTypeFunc()
	return vpr.DomainFuncAppObj.Apply(comp, []vpr.Exp{typ}, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), pos, info, errT)
}

// TypeApp is the constructor for Viper type expressions.
func (c *TypeComponentImpl) TypeApp(typeHead theory.TypeHead, args []vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp {
	argTypes := make([]vpr.Type, len(args))
	for i, a := range args {
		argTypes[i] = a.Typ()
	}
	fn := c.genTypeFunc(typeHead, argTypes, ctx)
	return vpr.DomainFuncAppObj.Apply(fn, args, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), pos, info, errT)
}

// genDomain builds the generated Types domain.
func (c *TypeComponentImpl) genDomain() vpr.Member {
	return vpr.NewDomain(c.domainName, c.genFuncs, c.genAxioms, nil, rt.None[rt.Map[string, string]](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
}

// Finalize adds the generated Types domain (always, as in the Scala override).
func (c *TypeComponentImpl) Finalize(addMemberFn func(vpr.Member)) {
	addMemberFn(c.genDomain())
}
