// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/multiplicity/SeqMultiplicityImpl.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Scala default arguments (vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos) are passed explicitly.
package multiplicity

import (
    "gobra-direct/viper/deps/sourcewriterlist"
	"math/big"
	"strings"

	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// SeqMultiplicityImpl mirrors class SeqMultiplicityImpl extends SeqMultiplicity.
type SeqMultiplicityImpl struct {
    sourceDomain bool
	domainName     string
	domainFuncName string
	typeVar        *vpr.TypeVar

	// generateDomain determines whether the "SeqMultiplicity" domain
	// should be generated upon finalisation.
	generateDomain bool

	domainFunc rt.Lazy[*vpr.DomainFunc]
	domain     rt.Lazy[*vpr.Domain]
	axiomBoundsValue rt.Lazy[vpr.DomainAxiom]
	axiomSingletonValue rt.Lazy[vpr.DomainAxiom]
	axiomAppValue rt.Lazy[vpr.DomainAxiom]
	axiomInValue rt.Lazy[vpr.DomainAxiom]
}

// NewSeqMultiplicityImpl creates the component.
func NewSeqMultiplicityImpl() *SeqMultiplicityImpl {
	const domainName = "SeqMultiplicity"
	return &SeqMultiplicityImpl{
		domainName:     domainName,
		domainFuncName: strings.ToLower(domainName),
		typeVar:        vpr.NewTypeVar("T"),
	}
}

// getDomainFunc is the definition of the "seqmultiplicity" domain function:
//
//	function seqmultiplicity(x : T, xs : Seq[T]) : Int
func (s *SeqMultiplicityImpl) getDomainFunc() *vpr.DomainFunc {
	return s.domainFunc.Get(func() *vpr.DomainFunc {
        if s.sourceDomain{
            result,known:=vpr.NewScopedSourceDomainFuncList(s.domainFuncName,sourcewriterlist.Literal(vpr.NewLocalVarDecl("x",s.typeVar,vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos),vpr.NewLocalVarDecl("xs",vpr.NewSeqType(s.typeVar),vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)),vpr.Int,false,vpr.NoPosition,vpr.NoInfo,s.domainName,vpr.NoTrafos)
            if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source library DomainFunc"})};return result
        }
		return vpr.NewDomainFunc(
			s.domainFuncName,
			[]vpr.AnyLocalVarDecl{
				vpr.NewLocalVarDecl("x", s.typeVar, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
				vpr.NewLocalVarDecl("xs", vpr.NewSeqType(s.typeVar), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			},
			vpr.Int,
			false,
			rt.None[string](),
			vpr.NoPosition, vpr.NoInfo, s.domainName, vpr.NoTrafos,
		)
	})
}

// domainFuncApp is the definition of a (domain) function application
// "seqmultiplicity(`left`, `right`)".
func (s *SeqMultiplicityImpl) domainFuncApp(left, right vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	domainFunc := s.getDomainFunc()
	typVarMap := rt.MapOf(rt.T2(s.typeVar, left.Typ()))
	return vpr.DomainFuncAppObj.Apply(domainFunc, []vpr.Exp{left, right}, typVarMap, pos, info, errT)
}

// axiomBounds is the definition of the "seqmultiplicity_bounds" domain axiom:
//
//	axiom seqmultiplicity_bounds {
//	  forall x : T, xs : Seq[T] :: { seqmultiplicity(x, xs) }
//	    0 <= seqmultiplicity(x, xs) && seqmultiplicity(x, xs) <= |xs|
//	}
func (s *SeqMultiplicityImpl) axiomBounds() vpr.DomainAxiom {
	return s.axiomBoundsValue.Get(func() vpr.DomainAxiom {
		xDecl := vpr.NewLocalVarDecl("x", s.typeVar, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		xsDecl := vpr.NewLocalVarDecl("xs", vpr.NewSeqType(s.typeVar), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		funcApp := s.domainFuncApp(xDecl.LocalVar(), xsDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

		return vpr.NewNamedDomainAxiom(
			s.domainFuncName+"_bounds",
			vpr.NewForall(
				[]*vpr.LocalVarDecl{xDecl, xsDecl},
				[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{funcApp}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
				vpr.NewAnd(
					vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), funcApp, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
					vpr.NewLeCmp(funcApp, vpr.NewSeqLength(xsDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
					vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
				),
				vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
			),
			vpr.NoPosition, vpr.NoInfo, s.domainName, vpr.NoTrafos,
		)
	})
}

// axiomSingleton is the definition of the "seqmultiplicity_singleton" domain axiom:
//
//	axiom seqmultiplicity_singleton {
//	  forall x : T, y : T :: { seqmultiplicity(x, Seq(y)) }
//	    seqmultiplicity(x, Seq(y)) == (x == y ? 1 : 0)
//	}
func (s *SeqMultiplicityImpl) axiomSingleton() vpr.DomainAxiom {
	return s.axiomSingletonValue.Get(func() vpr.DomainAxiom {
		xDecl := vpr.NewLocalVarDecl("x", s.typeVar, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		yDecl := vpr.NewLocalVarDecl("y", s.typeVar, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		funcApp := s.domainFuncApp(
			xDecl.LocalVar(),
			vpr.NewExplicitSeq([]vpr.Exp{yDecl.LocalVar()}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)
		right := vpr.NewCondExp(
			vpr.NewEqCmp(xDecl.LocalVar(), yDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NewIntLit(big.NewInt(1), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)

		return vpr.NewNamedDomainAxiom(
			s.domainFuncName+"_singleton",
			vpr.NewForall(
				[]*vpr.LocalVarDecl{xDecl, yDecl},
				[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{funcApp}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
				vpr.NewEqCmp(funcApp, right, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
				vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
			),
			vpr.NoPosition, vpr.NoInfo, s.domainName, vpr.NoTrafos,
		)
	})
}

// axiomApp is the definition of the "seqmultiplicity_app" domain axiom:
//
//	axiom seqmultiplicity_app {
//	  forall x : T, xs : Seq[T], ys : Seq[T] :: { seqmultiplicity(x, xs ++ ys) }
//	    seqmultiplicity(x, xs ++ ys) ==
//	      seqmultiplicity(x, xs) + seqmultiplicity(x, ys)
//	}
func (s *SeqMultiplicityImpl) axiomApp() vpr.DomainAxiom {
	return s.axiomAppValue.Get(func() vpr.DomainAxiom {
		xDecl := vpr.NewLocalVarDecl("x", s.typeVar, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		xsDecl := vpr.NewLocalVarDecl("xs", vpr.NewSeqType(s.typeVar), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		ysDecl := vpr.NewLocalVarDecl("ys", vpr.NewSeqType(s.typeVar), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		left := s.domainFuncApp(
			xDecl.LocalVar(),
			vpr.NewSeqAppend(xsDecl.LocalVar(), ysDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)
		right := vpr.NewAdd(
			s.domainFuncApp(xDecl.LocalVar(), xsDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			s.domainFuncApp(xDecl.LocalVar(), ysDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)

		return vpr.NewNamedDomainAxiom(
			s.domainFuncName+"_app",
			vpr.NewForall(
				[]*vpr.LocalVarDecl{xDecl, xsDecl, ysDecl},
				[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{left}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
				vpr.NewEqCmp(left, right, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
				vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
			),
			vpr.NoPosition, vpr.NoInfo, s.domainName, vpr.NoTrafos,
		)
	})
}

// axiomIn is the definition of the "seqmultiplicity_in" domain axiom:
//
//	axiom seqmultiplicity_in {
//	  forall x : T, xs : Seq[T] :: { x in xs } x in xs == 0 < seqmult(x, xs)
//	}
func (s *SeqMultiplicityImpl) axiomIn() vpr.DomainAxiom {
	return s.axiomInValue.Get(func() vpr.DomainAxiom {
		xDecl := vpr.NewLocalVarDecl("x", s.typeVar, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		xsDecl := vpr.NewLocalVarDecl("xs", vpr.NewSeqType(s.typeVar), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		left := vpr.NewSeqContains(xDecl.LocalVar(), xsDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		right := vpr.NewLtCmp(
			vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			s.domainFuncApp(xDecl.LocalVar(), xsDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)

		// Is there no logical equivalence operator in Silver's AST?
		// Instead I, for now, translate the quantifier body to a `vpr.EqCmp`.

		return vpr.NewNamedDomainAxiom(
			s.domainFuncName+"_in",
			vpr.NewForall(
				[]*vpr.LocalVarDecl{xDecl, xsDecl},
				[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{left}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
				vpr.NewEqCmp(left, right, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
				vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
			),
			vpr.NoPosition, vpr.NoInfo, s.domainName, vpr.NoTrafos,
		)
	})
}

// getDomain is the "SeqMultiplicity" Viper domain:
//
//	domain SeqMultiplicity[T] {
//	  function seqmultiplicity(x : T, xs : Seq[T]) : Int
//
//	  axiom seqmultiplicity_bounds {
//	    forall x : T, xs : Seq[T] :: { seqmultiplicity(x, xs) }
//	      0 <= seqmultiplicity(x, xs) && seqmultiplicity(x, xs) <= |xs|
//	  }
//
//	  axiom seqmultiplicity_singleton {
//	    forall x : T, y : T :: { seqmultiplicity(x, Seq(y)) }
//	      seqmultiplicity(x, Seq(y)) == (x == y ? 1 : 0)
//	  }
//
//	  axiom seqmultiplicity_app {
//	    forall x : T, xs : Seq[T], ys : Seq[T] :: { seqmultiplicity(x, xs ++ ys) }
//	      seqmultiplicity(x, xs ++ ys) ==
//	        seqmultiplicity(x, xs) + seqmultiplicity(x, ys)
//	  }
//
//	  axiom seqmultiplicity_in {
//	    forall x : T, xs : Seq[T] :: { x in xs } x in xs == 0 < seqmult(x, xs)
//	  }
//	}
func (s *SeqMultiplicityImpl) getDomain() *vpr.Domain {
	return s.domain.Get(func() *vpr.Domain {
        if s.sourceDomain{
            fs:=sourcewriterlist.Literal[*vpr.DomainFunc](s.getDomainFunc())
            axs:=sourcewriterlist.Literal[vpr.DomainAxiom](s.axiomBounds(),s.axiomSingleton(),s.axiomApp(),s.axiomIn())
            tv:=sourcewriterlist.Literal[*vpr.TypeVar](s.typeVar)
            d,known:=vpr.NewScopedSourceListDomain(s.domainName,vpr.ScopedSourceDomainListFields{Functions:fs,Axioms:axs,TypVars:tv},vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)
            if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source SeqMultiplicityImpl Domain"})}
            return d
        }
		return vpr.NewDomain(
			s.domainName,
			[]*vpr.DomainFunc{s.getDomainFunc()},
			[]vpr.DomainAxiom{s.axiomBounds(), s.axiomSingleton(), s.axiomApp(), s.axiomIn()},
			[]*vpr.TypeVar{s.typeVar},
			rt.None[rt.Map[string, string]](),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)
	})
}

// Finalize finalizes translation. `addMemberFn` is called with any member that is part of the encoding.
func (s *SeqMultiplicityImpl) Finalize(addMemberFn func(vpr.Member)) {
	if s.generateDomain {
		addMemberFn(s.getDomain())
	}
}

// Create creates the Viper (domain) function application for the
// sequence multiplicity operation "`left` # `right`".
// Here `right` is expected to be of a sequence type.
func (s *SeqMultiplicityImpl) Create(left, right vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	s.generateDomain = true
	return s.domainFuncApp(left, right, pos, info, errT)
}

func NewScopedSourceSeqMultiplicityImpl()*SeqMultiplicityImpl{
    p:=NewSeqMultiplicityImpl();p.sourceDomain=true;return p
}
