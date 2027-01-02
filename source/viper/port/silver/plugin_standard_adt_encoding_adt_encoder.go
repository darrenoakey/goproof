// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/adt/encoding/AdtEncoder.scala

package silver

import (
	"fmt"
	"math/big"

	"gobra-direct/viper/rt"
)

// AdtEncoder is the class AdtEncoder(val program: Program) extends AdtNameManager.
// It implements the encoder used to encode ADT AST nodes to ordinary AST nodes.
type AdtEncoder struct {
	AdtNameManagerBase
	program *Program
	// tagMapping is the field holding the mappings of the adt constructors tag identifier.
	tagMapping rt.Map[string, rt.Map[string, int]]
}

func NewAdtEncoder(program *Program) *AdtEncoder {
	x := &AdtEncoder{program: program}
	x.InitAdtNameManager(x)
	x.tagMapping = rt.MapFromSeq(rt.Map1(x.adts(), func(a *Adt) rt.Tuple2[string, rt.Map[string, int]] {
		names := rt.SortedStrings(rt.Map1(a.Constructors(), func(c *AdtConstructor) string { return c.Name() }))
		return rt.T2(a.Name(), rt.MapFromSeq(rt.ZipWithIndex(names)))
	}))
	return x
}

func (x *AdtEncoder) Program() *Program { return x.program }

// adts is `program.extensions collect { case a: Adt => a }`.
func (x *AdtEncoder) adts() []*Adt {
	var out []*Adt
	for _, e := range x.program.Extensions() {
		if a, ok := e.(*Adt); ok {
			out = append(out, a)
		}
	}
	return out
}

// adtEncoderAssert is assert(cond, "AdtEncoder: An error in the ADT encoding occurred.").
func adtEncoderAssert(cond bool) {
	rt.Assert(cond, func() string { return "AdtEncoder: An error in the ADT encoding occurred." })
}

// Encode encodes all ADT related AST nodes to normal AST nodes and returns the encoded program.
func (x *AdtEncoder) Encode(isTerminationPluginActive bool) *Program {
	generateWellFoundedness := func(a *Adt) bool {
		return isTerminationPluginActive &&
			x.program.DomainsByName().Contains(x.GetWellFoundedOrderDeclarationDomainName()) &&
			!x.program.DomainsByName().Contains(x.GetWellFoundedDomainName(a.Name()))
	}

	// In a first step encode all adt top level declarations and constructor calls
	newProgram := StrategyBuilder.Slim[Node](func(n Node) (Node, bool) {
		switch p := n.(type) {
		case *Program:
			var remainingExtensions []ExtensionMember
			var encodedAdtsAsDomains []*Domain
			for _, e := range p.Extensions() {
				if a, ok := e.(*Adt); ok {
					encodedAdtsAsDomains = append(encodedAdtsAsDomains, x.encodeAdtAsDomain(a, generateWellFoundedness(a))...)
				} else {
					remainingExtensions = append(remainingExtensions, e)
				}
			}
			return NewProgram(rt.Concat(p.Domains(), encodedAdtsAsDomains), p.Fields(), p.Functions(), p.Predicates(), p.Methods(), remainingExtensions, p.Pos(), p.Info(), p.ErrT()), true
		case *AdtConstructorApp:
			return x.encodeAdtConstructorApp(p), true
		case *AdtDestructorApp:
			return x.encodeAdtDestructorApp(p), true
		case *AdtDiscriminatorApp:
			return x.encodeAdtDiscriminatorApp(p), true
		}
		return nil, false
	}, Traverse.BottomUp()).Execute(x.program).(*Program)

	// In a second step encode all occurrences of AdtType's as DomainType's
	newProgram = x.encodeAllAdtTypeAsDomainType(newProgram, true)

	// In a third step generate transitivity axioms if contains function is derived for at least one adt
	if x.containsFunctionIsDerived() {
		domains := rt.Append(newProgram.Domains(), x.generateContainsTransitivityDomain(newProgram))
		newProgram = NewProgram(domains, newProgram.Fields(), newProgram.Functions(), newProgram.Predicates(), newProgram.Methods(), newProgram.Extensions(), newProgram.Pos(), newProgram.Info(), newProgram.ErrT())
	}

	return newProgram
}

// getTag returns the tag identifier given a adt constructor name and its correpsonding adt name.
func (x *AdtEncoder) getTag(adtName string, contrName string) int {
	return x.tagMapping.Apply(adtName).Apply(contrName)
}

// encodeAdtAsDomain takes an ADT and encodes it as a Domain. Especially it does
//  1. Maps Adt to Domain
//  2. Maps AdtConstructor -> DomainFunc
//  3. Adds destructor declarations encoded as domain functions
//  4. Adds a tag functions encoded as domain functions
//  5. Generates corresponding axioms for injectivity, exclusivity and the tag function
//  6. Generates axioms for derived functions
func (x *AdtEncoder) encodeAdtAsDomain(adt *Adt, generateWellFoundedness bool) []*Domain {
	constructors, derivingInfo := adt.Constructors(), adt.DerivingInfo()
	noInterpretations := rt.None[rt.Map[string, string]]()
	domain := NewDomain(adt.Name(), nil, nil, adt.TypVars(), noInterpretations, adt.Pos(), adt.Info(), adt.ErrT())
	functions := rt.Concat(
		rt.Map1(constructors, func(ac *AdtConstructor) *DomainFunc { return x.encodeAdtConstructorAsDomainFunc(domain, ac) }),
		rt.FlatMap(constructors, func(ac *AdtConstructor) []*DomainFunc { return x.generateDestructorDeclarations(domain, ac) }),
		[]*DomainFunc{x.generateTagDeclaration(domain)})
	axioms := rt.Concat(
		rt.FlatMap(constructors, func(ac *AdtConstructor) []*AnonymousDomainAxiom { return x.generateInjectivityAxiom(domain, ac) }),
		rt.Map1(constructors, func(ac *AdtConstructor) *AnonymousDomainAxiom { return x.generateTagAxiom(domain, ac) }),
		[]*AnonymousDomainAxiom{x.generateExclusivityAxiom(domain, constructors)})
	var derivingAxioms []*AnonymousDomainAxiom
	if derivingInfo.Contains(x.GetContainsFunctionName()) {
		withArgs := rt.Filter(constructors, func(ac *AdtConstructor) bool { return len(ac.FormalArgs()) > 0 })
		derivingAxioms = rt.Map1(withArgs, func(ac *AdtConstructor) *AnonymousDomainAxiom {
			return x.generateContainsAxiom(domain, derivingInfo.Apply(x.GetContainsFunctionName()).F2, ac)
		})
	}
	newAdtDomain := NewDomain(domain.Name(), functions, rt.Up[DomainAxiom](rt.Concat(axioms, derivingAxioms)), domain.TypVars(), domain.Interpretations(), adt.Pos(), adt.Info(), adt.ErrT())

	if generateWellFoundedness {
		decreasesAxioms := rt.Append(rt.Map1(constructors, func(ac *AdtConstructor) *AnonymousDomainAxiom { return x.generateDecreasesAxiom(domain, ac) }),
			x.generateDecreasesTransitivityAxiom(domain), x.generateBoundedAxiom(domain))
		wellFoundedDomain := NewDomain(x.GetWellFoundedDomainName(domain.Name()), nil, rt.Up[DomainAxiom](decreasesAxioms), domain.TypVars(), noInterpretations, adt.Pos(), adt.Info(), adt.ErrT())
		return []*Domain{newAdtDomain, wellFoundedDomain}
	}
	return []*Domain{newAdtDomain}
}

// localVarTFromType creates a local variable given a type. One can specify the name of the local variable via the optional
// argument 'name'. By default the name is 't'.
func (x *AdtEncoder) localVarTFromType(typ Type, name rt.Option[string]) func(Position, Info, ErrorTrafo) *LocalVar {
	n := name.GetOrElse(func() string { return "t" })
	return func(pos Position, info Info, errT ErrorTrafo) *LocalVar { return NewLocalVar(n, typ, pos, info, errT) }
}

// localVarTDeclFromType creates a local variable declaration given a type. One can specify the name of the local variable
// via the optional argument 'name'. By default the name is 't'.
func (x *AdtEncoder) localVarTDeclFromType(typ Type, name rt.Option[string]) func(Position, Info, ErrorTrafo) *LocalVarDecl {
	n := name.GetOrElse(func() string { return "t" })
	return func(pos Position, info Info, errT ErrorTrafo) *LocalVarDecl { return NewLocalVarDecl(n, typ, pos, info, errT) }
}

// encodeAdtConstructorAsDomainFunc encodes an ADT constructor as a domain function.
func (x *AdtEncoder) encodeAdtConstructorAsDomainFunc(domain *Domain, ac *AdtConstructor) *DomainFunc {
	return NewDomainFunc(ac.Name(), rt.Up[AnyLocalVarDecl](ac.FormalArgs()), x.encodeAdtTypeAsDomainType(ac.Typ()), false, rt.None[string](), ac.Pos(), ac.Info(), domain.Name(), ac.ErrT())
}

// encodeAdtConstructorApp encodes an ADT constructor application as a domain function application.
func (x *AdtEncoder) encodeAdtConstructorApp(aca *AdtConstructorApp) *DomainFuncApp {
	return NewDomainFuncApp(aca.Name(), aca.Args(), aca.TypVarMap(), aca.Pos(), aca.Info(), aca.Typ(), aca.AdtName(), aca.ErrT())
}

// generateDestructorDeclarations generates destructor declarations for a corresponding ADT constructor.
// The result is empty if the constructor has no arguments.
func (x *AdtEncoder) generateDestructorDeclarations(domain *Domain, ac *AdtConstructor) []*DomainFunc {
	adtEncoderAssert(domain.Name() == ac.AdtName())
	return rt.Map1(ac.FormalArgs(), func(lv *LocalVarDecl) *DomainFunc {
		args := []AnyLocalVarDecl{x.localVarTDeclFromType(x.encodeAdtTypeAsDomainType(ac.Typ()), rt.None[string]())(ac.Pos(), ac.Info(), ac.ErrT())}
		ttyp := lv.Typ()
		if a, ok := ttyp.(*AdtType); ok {
			ttyp = x.encodeAdtTypeAsDomainType(a)
		}
		return NewDomainFunc(x.GetDestructorName(ac.AdtName(), lv.Name()), args, ttyp, false, rt.None[string](), ac.Pos(), ac.Info(), ac.AdtName(), ac.ErrT())
	})
}

// encodeAdtDestructorApp encodes an ADT destructor application as a domain function application.
func (x *AdtEncoder) encodeAdtDestructorApp(ada *AdtDestructorApp) *DomainFuncApp {
	return NewDomainFuncApp(x.GetDestructorName(ada.AdtName(), ada.Name()), []Exp{ada.Rcv()}, ada.TypVarMap(), ada.Pos(), ada.Info(), ada.Typ(), ada.AdtName(), ada.ErrT())
}

// encodeAdtDiscriminatorApp encodes an ADT discriminator application as an equality expression.
func (x *AdtEncoder) encodeAdtDiscriminatorApp(ada *AdtDiscriminatorApp) *EqCmp {
	tagApp := NewDomainFuncApp(x.GetTagName(ada.AdtName()), []Exp{ada.Rcv()}, ada.TypVarMap(), ada.Pos(), ada.Info(), Int, ada.AdtName(), ada.ErrT())
	tag := big.NewInt(int64(x.getTag(ada.AdtName(), ada.Name())))
	return NewEqCmp(tagApp, NewIntLit(tag, ada.Pos(), ada.Info(), ada.ErrT()), ada.Pos(), ada.Info(), ada.ErrT())
}

// constructorLocalVars is the block shared by the four axiom generators below:
//
//	ac.formalArgs.map { lv => lv.typ match {
//	  case a: AdtType => localVarTFromType(encodeAdtTypeAsDomainType(a), Some(lv.name))(ac.pos, ac.info, ac.errT)
//	  case d => localVarTFromType(d, Some(lv.name))(ac.pos, ac.info, ac.errT) } }
func (x *AdtEncoder) constructorLocalVars(ac *AdtConstructor) []*LocalVar {
	return rt.Map1(ac.FormalArgs(), func(lv *LocalVarDecl) *LocalVar {
		typ := lv.Typ()
		if a, ok := typ.(*AdtType); ok {
			typ = x.encodeAdtTypeAsDomainType(a)
		}
		return x.localVarTFromType(typ, rt.Some(lv.Name()))(ac.Pos(), ac.Info(), ac.ErrT())
	})
}

// constructorAppOf is the constructor of ac applied to args, with the default type variables of domain.
func (x *AdtEncoder) constructorAppOf(domain *Domain, ac *AdtConstructor, args []Exp) *DomainFuncApp {
	return NewDomainFuncApp(ac.Name(), args, x.defaultTypeVarsFromDomain(domain), ac.Pos(), ac.Info(), x.encodeAdtTypeAsDomainType(ac.Typ()), ac.AdtName(), ac.ErrT())
}

// generateInjectivityAxiom generates the corresponding injectivity axiom for an ADT constructor.
//
//	axiom {
//	    forall p_1: T_1, ..., p_n: T_n :: {C(p_1, ..., p_n)} p_i == D_Ci(C(p_1, ..., p_n))
//	}
//
// where C is the ADT constructor, D_i the destructor for i-th argument of C
func (x *AdtEncoder) generateInjectivityAxiom(domain *Domain, ac *AdtConstructor) []*AnonymousDomainAxiom {
	adtEncoderAssert(domain.Name() == ac.AdtName())
	localVarDecl := ac.FormalArgs()
	localVars := x.constructorLocalVars(ac)
	adtEncoderAssert(len(localVarDecl) == len(localVars))

	constructorApp := x.constructorAppOf(domain, ac, rt.Up[Exp](localVars))
	trigger := NewTrigger([]Exp{constructorApp}, ac.Pos(), ac.Info(), ac.ErrT())

	return rt.Map1(localVars, func(lv *LocalVar) *AnonymousDomainAxiom {
		right := NewDomainFuncApp(x.GetDestructorName(ac.AdtName(), lv.Name()), []Exp{constructorApp}, x.defaultTypeVarsFromDomain(domain), ac.Pos(), ac.Info(), lv.Typ(), ac.AdtName(), ac.ErrT())
		eq := NewEqCmp(lv, right, ac.Pos(), ac.Info(), ac.ErrT())
		forall := NewForall(localVarDecl, []*Trigger{trigger}, eq, ac.Pos(), ac.Info(), ac.ErrT())
		return NewAnonymousDomainAxiom(forall, ac.Pos(), ac.Info(), ac.AdtName(), ac.ErrT())
	})
}

// generateExclusivityAxiom generates the corresponding exclusivity axioms for a sequence of constructors.
//
//	axiom {
//	forall t: AdtType :: {tag(t)}{D_11(t)}...{D_nn(t)}
//	      t == C_1(D_11(t), D_1n(t)) || ... || t == C_n(D_n1(t), D_nn(t))
//	}
//
// where D_ij is the destructor of the j-th argument of constructor C_i
func (x *AdtEncoder) generateExclusivityAxiom(domain *Domain, acs []*AdtConstructor) *AnonymousDomainAxiom {
	adtEncoderAssert(rt.Forall(acs, func(ac *AdtConstructor) bool { return domain.Name() == ac.AdtName() }))

	pos, info, errT := domain.Pos(), domain.Info(), domain.ErrT()
	localVarDecl := x.localVarTDeclFromType(x.domainTypeFromDomain(domain), rt.None[string]())(pos, info, errT)
	localVar := x.localVarTFromType(x.domainTypeFromDomain(domain), rt.None[string]())(pos, info, errT)
	tagApp := NewDomainFuncApp(x.GetTagName(domain.Name()), []Exp{localVar}, x.defaultTypeVarsFromDomain(domain), pos, info, Int, domain.Name(), errT)

	// As upstream, destructorCalls is overwritten for every constructor, so the triggers use the last constructor's calls.
	var destructorCalls []*DomainFuncApp
	rhss := rt.Map1(acs, func(ac *AdtConstructor) *DomainFuncApp {
		destructorCalls = rt.Map1(ac.FormalArgs(), func(lv *LocalVarDecl) *DomainFuncApp {
			return NewDomainFuncApp(x.GetDestructorName(domain.Name(), lv.Name()), []Exp{localVar}, x.defaultTypeVarsFromDomain(domain), pos, info, lv.Typ(), domain.Name(), errT)
		})
		return NewDomainFuncApp(ac.Name(), rt.Up[Exp](destructorCalls), x.defaultTypeVarsFromDomain(domain), pos, info, ac.Typ(), domain.Name(), errT)
	})

	var equalities Exp = NewFalseLit(pos, info, errT)
	for _, rhs := range rhss {
		equalities = NewOr(equalities, NewEqCmp(localVar, rhs, rhs.Pos(), rhs.Info(), rhs.ErrT()), pos, info, errT)
	}

	triggers := rt.Map1(rt.Prepend(tagApp, destructorCalls), func(t *DomainFuncApp) *Trigger { return NewTrigger([]Exp{t}, pos, info, errT) })

	return NewAnonymousDomainAxiom(NewForall([]*LocalVarDecl{localVarDecl}, triggers, equalities, pos, info, errT), pos, info, domain.Name(), errT)
}

// generateTagDeclaration generates the corresponding tag function for an ADT encoded as a domain.
func (x *AdtEncoder) generateTagDeclaration(domain *Domain) *DomainFunc {
	arg := x.localVarTDeclFromType(x.domainTypeFromDomain(domain), rt.None[string]())(domain.Pos(), domain.Info(), domain.ErrT())
	return NewDomainFunc(x.GetTagName(domain.Name()), []AnyLocalVarDecl{arg}, Int, false, rt.None[string](), domain.Pos(), domain.Info(), domain.Name(), domain.ErrT())
}

// generateTagAxiom generates the corresponding tag axiom for a ADT constructor
//
//	axiom {
//	  forall p_1: T1 , p_2: T2 ,..., p_n: Tn :: {C(p_1,..,p_n)} tag(C(p_1,..,p_n)) = i
//	}
//
// where i is specified by the parameter 'tag'.
func (x *AdtEncoder) generateTagAxiom(domain *Domain, ac *AdtConstructor) *AnonymousDomainAxiom {
	adtEncoderAssert(domain.Name() == ac.AdtName())

	localVarDecl := ac.FormalArgs()
	localVars := x.constructorLocalVars(ac)
	adtEncoderAssert(len(localVarDecl) == len(localVars))

	constructorApp := x.constructorAppOf(domain, ac, rt.Up[Exp](localVars))
	trigger := NewTrigger([]Exp{constructorApp}, ac.Pos(), ac.Info(), ac.ErrT())
	tagApp := NewDomainFuncApp(x.GetTagName(ac.AdtName()), []Exp{constructorApp}, x.defaultTypeVarsFromDomain(domain), ac.Pos(), ac.Info(), Int, ac.AdtName(), ac.ErrT())

	right := NewIntLit(big.NewInt(int64(x.getTag(domain.Name(), ac.Name()))), ac.Pos(), ac.Info(), ac.ErrT())
	eq := NewEqCmp(tagApp, right, ac.Pos(), ac.Info(), ac.ErrT())
	forall := NewForall(localVarDecl, []*Trigger{trigger}, eq, ac.Pos(), ac.Info(), ac.ErrT())

	if len(ac.FormalArgs()) > 0 {
		return NewAnonymousDomainAxiom(forall, ac.Pos(), ac.Info(), ac.AdtName(), ac.ErrT())
	}
	return NewAnonymousDomainAxiom(eq, ac.Pos(), ac.Info(), ac.AdtName(), ac.ErrT())
}

// containsFunctionIsDerived returns true if the contains function is derived for at least one adt.
func (x *AdtEncoder) containsFunctionIsDerived() bool {
	return rt.Exists(x.adts(), func(a *Adt) bool { return a.DerivingInfo().Contains(x.GetContainsFunctionName()) })
}

// generateContainsAxiom generates the corresponding contains axiom for a ADT constructor
//
//	axiom {
//	  forall p_1: T1, ..., p_n: Tn :: {C(p_1, ..., p_n)} contains(p_1, C′) && ... && contains(p_n, C′)
//	}
//
// where C′ =  C(p_1, ..., p_n). blockList holds the destructor identifiers that should not be considered for the
// contains relations.
func (x *AdtEncoder) generateContainsAxiom(domain *Domain, blockList rt.Set[string], ac *AdtConstructor) *AnonymousDomainAxiom {
	adtEncoderAssert(domain.Name() == ac.AdtName())
	adtEncoderAssert(len(ac.FormalArgs()) > 0)

	localVarDecl := ac.FormalArgs()
	localVars := x.constructorLocalVars(ac)
	adtEncoderAssert(len(localVarDecl) == len(localVars))

	constructorApp := x.constructorAppOf(domain, ac, rt.Up[Exp](localVars))
	trigger := NewTrigger([]Exp{constructorApp}, ac.Pos(), ac.Info(), ac.ErrT())

	var axiomBody Exp = NewTrueLit(ac.Pos(), ac.Info(), ac.ErrT())
	for _, lv := range localVars {
		if !blockList.Contains(lv.Name()) {
			containsApp := NewDomainFuncApp(x.GetContainsFunctionName(), []Exp{lv, constructorApp},
				rt.MapOf(rt.T2[*TypeVar, Type](NewTypeVar("A"), lv.Typ()), rt.T2[*TypeVar, Type](NewTypeVar("B"), constructorApp.Typ())),
				ac.Pos(), ac.Info(), Bool, x.GetContainsDomainName(), ac.ErrT())
			axiomBody = NewAnd(axiomBody, containsApp, ac.Pos(), ac.Info(), ac.ErrT())
		}
	}
	forall := NewForall(localVarDecl, []*Trigger{trigger}, axiomBody, ac.Pos(), ac.Info(), ac.ErrT())

	return NewAnonymousDomainAxiom(forall, ac.Pos(), ac.Info(), ac.AdtName(), ac.ErrT())
}

// generateDecreasesTransitivityAxiom generates an axiom that expresses transitivity of the decreases relation for the current type ADT:
//
//	forall v1: ADT, v2: ADT, v3: ADT :: { decreases(v1, v2), decreases(v2, v3) }
//	  decreases(v1, v2) && decreases(v2, v3) ==> decreases(v1, v3)
func (x *AdtEncoder) generateDecreasesTransitivityAxiom(domain *Domain) *AnonymousDomainAxiom {
	pos, info, errT := domain.Pos(), domain.Info(), domain.ErrT()
	dt := DomainTypeObj.Apply(domain, x.defaultTypeVarsFromDomain(domain))
	v1 := NewLocalVarDecl("v1", dt, NoPosition, NoInfo, NoTrafos)
	v2 := NewLocalVarDecl("v2", dt, NoPosition, NoInfo, NoTrafos)
	v3 := NewLocalVarDecl("v3", dt, NoPosition, NoInfo, NoTrafos)
	decreases := func(l, r *LocalVarDecl) *DomainFuncApp {
		return NewDomainFuncApp(x.GetDecreasesFunctionName(), []Exp{l.LocalVar(), r.LocalVar()}, rt.MapOf(rt.T2[*TypeVar, Type](NewTypeVar("T"), dt)),
			pos, info, Bool, x.GetWellFoundedOrderDeclarationDomainName(), errT)
	}
	decreases12, decreases23, decreases13 := decreases(v1, v2), decreases(v2, v3), decreases(v1, v3)
	trigger := NewTrigger([]Exp{decreases12, decreases23}, pos, info, errT)
	body := NewImplies(NewAnd(decreases12, decreases23, pos, info, errT), decreases13, pos, info, errT)
	forall := NewForall([]*LocalVarDecl{v1, v2, v3}, []*Trigger{trigger}, body, NoPosition, NoInfo, NoTrafos)
	return NewAnonymousDomainAxiom(forall, pos, info, x.GetWellFoundedDomainName(domain.Name()), errT)
}

// generateBoundedAxiom generates an axiom that expresses that all values of the current ADT are bounded:
//
//	forall x: ADT :: { bounded(x) } bounded(x)
//
// This is justified by the fact that Viper ADTs are recursive types and are always finite.
func (x *AdtEncoder) generateBoundedAxiom(domain *Domain) *AnonymousDomainAxiom {
	pos, info, errT := domain.Pos(), domain.Info(), domain.ErrT()
	domainType := DomainTypeObj.Apply(domain, x.defaultTypeVarsFromDomain(domain))
	param := NewLocalVarDecl("x", domainType, NoPosition, NoInfo, NoTrafos)
	boundedApp := NewDomainFuncApp(x.GetBoundedFunctionName(), []Exp{param.LocalVar()}, rt.MapOf(rt.T2[*TypeVar, Type](NewTypeVar("T"), domainType)),
		pos, info, Bool, x.GetWellFoundedOrderDeclarationDomainName(), errT)
	trigger := NewTrigger([]Exp{boundedApp}, pos, info, errT)
	forall := NewForall([]*LocalVarDecl{param}, []*Trigger{trigger}, boundedApp, pos, info, errT)
	return NewAnonymousDomainAxiom(forall, pos, info, x.GetWellFoundedDomainName(domain.Name()), errT)
}

// generateDecreasesAxiom generates an axiom for the given constructor that expresses that all values of the current ADT contained
// inside an ADT value constructed using said constructor are smaller than the ADT value itself.
// E.g., for List { Nil() Cons(i: Int, l: List) }:
// forall i: Int, l: List :: { Cons(i, l) } decreases(l, Cons(i, l))
// Also takes into account values that may be contained through constructors of other ADT types (in cases of mutually
// recursive ADT definitions).
func (x *AdtEncoder) generateDecreasesAxiom(domain *Domain, ac *AdtConstructor) *AnonymousDomainAxiom {
	adtEncoderAssert(domain.Name() == ac.AdtName())

	localVars := x.constructorLocalVars(ac)

	// decreasesQuants is kept in upstream's list order: the last generated quantifier comes first.
	var decreasesQuants []Exp
	if len(ac.FormalArgs()) > 0 {
		localVarDecl := ac.FormalArgs()
		adtEncoderAssert(len(localVarDecl) == len(localVars))

		type nestedVal = rt.Tuple3[[]*LocalVarDecl, Exp, Exp]
		rename := func(l *LocalVarDecl, depth int) *LocalVarDecl {
			return NewLocalVarDecl(fmt.Sprintf("%s_%d", l.Name(), depth), l.Typ(), l.Pos(), l.Info(), l.ErrT())
		}

		// Given a variable currentVar that represents an argument of the current ADT constructor, if the variable's
		// type is an ADT type, recursively looks for values of the original ADT type, either in the variable itself
		// or in all constructors of its type.
		// E.g., if ac is a constructor for ADT1, then:
		//  - if the type of currentVar is ADT1, then we have already found a value of the original ADT type
		//  - if the type of the variable is ADT2, and ADT2 has a constructor C(T1, ADT1), then we have found a value
		//    of the original type inside this constructor.
		// The method returns a sequence of tuples, where each tuple contains
		// - a list of all variables referred to in the second argument
		// - an expression containing a value of type ADT1 (either just a variable of the type, or an ADT constructor
		//   applied to some arguments, one of which is either itself a variable of type ADT1 or another ADT constructor
		//   that has an argument that is or contains a value of said type).
		// - the variable of type ADT1 contained in the second term.
		// So, in the first scenario above, we return Seq((Seq(currentVar), currentVar, currentVar)).
		// In the second scenario, we return Seq((Seq(t: T, a: ADT1), C(t, a), a))
		var getNestedADTVals func(visitedADTTypes rt.Set[*AdtType], currentVar *LocalVarDecl) []nestedVal
		getNestedADTVals = func(visitedADTTypes rt.Set[*AdtType], currentVar *LocalVarDecl) []nestedVal {
			at, ok := currentVar.Typ().(*AdtType)
			if ok && rt.Equal(at, ac.Typ()) {
				// case 1: The variable directly has the type that we are looking for.
				renamedCurrentVar := rename(currentVar, visitedADTTypes.Len())
				return []nestedVal{rt.T3[[]*LocalVarDecl, Exp, Exp]([]*LocalVarDecl{renamedCurrentVar}, renamedCurrentVar.LocalVar(), renamedCurrentVar.LocalVar())}
			}
			if !ok || visitedADTTypes.Contains(at) {
				// case 3: Different type or an ADT type we already looked at.
				return nil
			}
			// case 2: The variable has a different ADT type, which may have one or more constructors that contain
			// a value of the type we are looking for.
			adt := rt.Find(x.adts(), func(a *Adt) bool { return a.Name() == at.AdtName() }).Get()

			// Look through all constructors
			return rt.FlatMap(adt.Constructors(), func(ac2 *AdtConstructor) []nestedVal {
				argDecls := rt.Map1(ac2.FormalArgs(), func(l *LocalVarDecl) *LocalVarDecl { return rename(l, visitedADTTypes.Len()) })
				argVars := rt.Map1(argDecls, func(l *LocalVarDecl) Exp { return l.LocalVar() })
				ac2Typ := x.encodeAdtTypeAsDomainType(ac2.Typ())

				// Recursively check the type of the constructor's arguments
				argVals := rt.Map1(ac2.FormalArgs(), func(fa2 *LocalVarDecl) []nestedVal {
					return getNestedADTVals(visitedADTTypes.Union(rt.SetOf(at)), fa2)
				})
				return rt.FlatMap(rt.ZipWithIndex(argVals), func(t rt.Tuple2[[]nestedVal, int]) []nestedVal {
					avs, i := t.F1, t.F2
					return rt.Map1(avs, func(av nestedVal) nestedVal {
						// Apply the current constructor to the arguments for every occurrence that was found.
						qvars := rt.Concat(av.F1, rt.Diff(argDecls, []*LocalVarDecl{argDecls[i]}))
						args := rt.Concat(rt.Take(argVars, i), []Exp{av.F2}, rt.Drop(argVars, i+1))
						cApp := NewDomainFuncApp(ac2.Name(), args, ac2Typ.TypVarsMap(), ac.Pos(), ac.Info(), ac2Typ, ac.AdtName(), ac.ErrT())
						return rt.T3[[]*LocalVarDecl, Exp, Exp](qvars, cApp, av.F3)
					})
				})
			})
		}

		nestedADTVals := rt.Map1(localVarDecl, func(lvd *LocalVarDecl) []nestedVal { return getNestedADTVals(rt.SetOf[*AdtType](), lvd) })

		// For each found nested value of our type, generate a quantified expression that states states that the contained
		// value is less than the original value.
		vars := rt.Up[Exp](localVars)
		for i, avs := range nestedADTVals {
			otherVars := rt.Concat(rt.Take(localVarDecl, i), rt.Drop(localVarDecl, i+1))
			for _, av := range avs {
				qvars, value, smallerValue := av.F1, av.F2, av.F3
				allQvars := rt.Concat(qvars, otherVars)
				constructorApp := x.constructorAppOf(domain, ac, rt.Concat(rt.Take(vars, i), []Exp{value}, rt.Drop(vars, i+1)))
				trigger := NewTrigger([]Exp{constructorApp}, ac.Pos(), ac.Info(), ac.ErrT())
				decreasesApp := NewDomainFuncApp(x.GetDecreasesFunctionName(), []Exp{smallerValue, constructorApp}, rt.MapOf(rt.T2[*TypeVar, Type](NewTypeVar("T"), constructorApp.Typ())),
					ac.Pos(), ac.Info(), Bool, x.GetWellFoundedOrderDeclarationDomainName(), ac.ErrT())
				forall := NewForall(allQvars, []*Trigger{trigger}, decreasesApp, ac.Pos(), ac.Info(), ac.ErrT())
				decreasesQuants = rt.Concat([]Exp{forall}, decreasesQuants)
			}
		}
	}

	var body Exp = NewTrueLit(NoPosition, NoInfo, NoTrafos)
	for _, d := range decreasesQuants {
		body = NewAnd(body, d, NoPosition, NoInfo, NoTrafos)
	}
	return NewAnonymousDomainAxiom(body, ac.Pos(), ac.Info(), x.GetWellFoundedDomainName(domain.Name()), ac.ErrT())
}

// generateContainsTransitivityDomain encodes the transitivity of the contains function. Namely it collects arguments types of
// all contains applications as tuples, computes its transitive closure and finally the corresponding axioms.
//
// This ensures that we generate one axiom which encodes the transitivity of contains for each possible
// triple of concrete types, which are used in calls to contains.
func (x *AdtEncoder) generateContainsTransitivityDomain(program *Program) *Domain {
	type pair = rt.Tuple2[Type, Type]

	addTransitive := func(s rt.Set[pair]) rt.Set[pair] {
		var added []pair
		for _, p1 := range s.ToSeq() {
			for _, p2 := range s.ToSeq() {
				if rt.Equal(p1.F2, p2.F1) {
					added = append(added, rt.T2(p1.F1, p2.F2))
				}
			}
		}
		return s.PlusAll(added)
	}

	transitiveClosure := func(s rt.Set[pair]) rt.Set[pair] {
		for {
			t := addTransitive(s)
			if t.Len() == s.Len() {
				return s
			}
			s = t
		}
	}

	genAxiom := func(a, b, c Type) *AnonymousDomainAxiom {
		aVar := NewLocalVarDecl("a", a, NoPosition, NoInfo, NoTrafos)
		bVar := NewLocalVarDecl("b", b, NoPosition, NoInfo, NoTrafos)
		cVar := NewLocalVarDecl("c", c, NoPosition, NoInfo, NoTrafos)

		containsApp := func(l, r Exp) *DomainFuncApp {
			return NewDomainFuncApp(x.GetContainsFunctionName(), []Exp{l, r},
				rt.MapOf(rt.T2[*TypeVar, Type](NewTypeVar("A"), l.Typ()), rt.T2[*TypeVar, Type](NewTypeVar("B"), r.Typ())),
				NoPosition, NoInfo, Bool, x.GetContainsDomainName(), NoTrafos)
		}

		trigger := NewTrigger([]Exp{containsApp(aVar.LocalVar(), bVar.LocalVar()), containsApp(bVar.LocalVar(), cVar.LocalVar())}, NoPosition, NoInfo, NoTrafos)
		body := NewImplies(
			NewAnd(containsApp(aVar.LocalVar(), bVar.LocalVar()), containsApp(bVar.LocalVar(), cVar.LocalVar()), NoPosition, NoInfo, NoTrafos),
			containsApp(aVar.LocalVar(), cVar.LocalVar()), NoPosition, NoInfo, NoTrafos)
		forall := NewForall([]*LocalVarDecl{aVar, bVar, cVar}, []*Trigger{trigger}, body, NoPosition, NoInfo, NoTrafos)
		return NewAnonymousDomainAxiom(forall, NoPosition, NoInfo, x.GetContainsTransitivityDomain(), NoTrafos)
	}

	tuples := rt.SetOf[pair]()
	Node_Visit(program, func(n Node) (struct{}, bool) {
		dfa, ok := n.(*DomainFuncApp)
		if !ok || dfa.Funcname() != x.GetContainsFunctionName() || dfa.DomainName() != x.GetContainsDomainName() {
			return struct{}{}, false
		}
		args := dfa.Args()
		adtEncoderAssert(len(args) == 2)
		if args[0].Typ().IsConcrete() && args[1].Typ().IsConcrete() {
			tuples = tuples.Union(rt.SetOf(rt.T2(args[0].Typ(), args[1].Typ())))
		}
		return struct{}{}, true
	})

	var found []rt.Tuple3[Type, Type, Type]
	closure := transitiveClosure(tuples).ToSeq()
	for _, ab := range closure {
		for _, cd := range closure {
			if rt.Equal(ab.F2, cd.F1) {
				found = append(found, rt.T3(ab.F1, ab.F2, cd.F2))
			}
		}
	}
	triples := rt.SetFromSeq(found)
	axioms := rt.Map1(triples.ToSeq(), func(a rt.Tuple3[Type, Type, Type]) DomainAxiom { return genAxiom(a.F1, a.F2, a.F3) })

	return NewDomain(x.GetContainsTransitivityDomain(), nil, axioms, nil, rt.None[rt.Map[string, string]](), NoPosition, NoInfo, NoTrafos)
}

// encodeAllAdtTypeAsDomainType traverses the entire AST and encodes any occurrences of an AdtType as a DomainType. Additionaly
// it handles DomainFuncApp and FuncApp specially since the argument 'typ' could also be an AdtType.
func (x *AdtEncoder) encodeAllAdtTypeAsDomainType[A Node](program A, shouldForceCopy bool) A {
	res := StrategyBuilder.Slim[Node](func(n Node) (Node, bool) {
		switch t := n.(type) {
		case *AdtType:
			return x.encodeAdtTypeAsDomainType(t), true
		case *DomainFuncApp:
			return NewDomainFuncApp(t.Funcname(), t.Args(), t.TypVarMap(), t.Pos(), t.Info(), x.encodeAllAdtTypeAsDomainType(t.Typ(), false), t.DomainName(), t.ErrT()), true
		case *FuncApp:
			return NewFuncApp(t.Funcname(), t.Args(), t.Pos(), t.Info(), x.encodeAllAdtTypeAsDomainType(t.Typ(), false), t.ErrT()), true
		}
		return nil, false
	}, Traverse.BottomUp()).ForceCopy(shouldForceCopy).Execute(program)
	return any(res).(A)
}

// Several helper methods

func (x *AdtEncoder) encodeAdtTypeAsDomainType(adtType *AdtType) *DomainType {
	return NewDomainType(adtType.AdtName(), adtType.PartialTypVarsMap(), adtType.TypeParameters())
}

func (x *AdtEncoder) domainTypeFromDomain(domain *Domain) *DomainType {
	return DomainTypeObj.Apply(domain, x.defaultTypeVarsFromDomain(domain))
}

func (x *AdtEncoder) defaultTypeVarsFromDomain(domain *Domain) rt.Map[*TypeVar, Type] {
	return rt.MapFromSeq(rt.Map1(domain.TypVars(), func(tv *TypeVar) rt.Tuple2[*TypeVar, Type] { return rt.T2[*TypeVar, Type](tv, tv) }))
}
