// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/tos/SeqToMultiset.scala and
// src/main/scala/viper/gobra/translator/library/tos/SeqToMultisetImpl.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Scala default arguments (vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos) are passed explicitly.
package tos

import (
    "gobra-direct/viper/deps/sourcewriterlist"
	"strings"

	"gobra-direct/translator/library"
	"gobra-direct/translator/library/multiplicity"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// SeqToMultiset mirrors trait SeqToMultiset extends Generator.
type SeqToMultiset interface {
	library.Generator

	Create(exp vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp
}

// SeqToMultisetImpl mirrors class SeqToMultisetImpl extends SeqToMultiset.
type SeqToMultisetImpl struct {
    sourceDomain bool
	seqMultiplicity multiplicity.SeqMultiplicity
	domainName      string
	domainFuncName  string
	typeVar         *vpr.TypeVar

	// generateDomain determines whether the "Seq2Multiset" domain should be generated upon finalisation.
	generateDomain bool

	domainFunc rt.Lazy[*vpr.DomainFunc]
	domain     rt.Lazy[*vpr.Domain]
	axiomInValue rt.Lazy[vpr.DomainAxiom]
	axiomAppValue rt.Lazy[vpr.DomainAxiom]
	axiomSizeValue rt.Lazy[vpr.DomainAxiom]
}

// NewSeqToMultisetImpl creates the component on top of the given sequence multiplicity component.
func NewSeqToMultisetImpl(seqMultiplicity multiplicity.SeqMultiplicity) *SeqToMultisetImpl {
	const domainName = "Seq2Multiset"
	return &SeqToMultisetImpl{
		seqMultiplicity: seqMultiplicity,
		domainName:      domainName,
		domainFuncName:  strings.ToLower(domainName),
		typeVar:         vpr.NewTypeVar("T"),
	}
}

// SeqMultiplicity is the public constructor val seqMultiplicity.
func (s *SeqToMultisetImpl) SeqMultiplicity() multiplicity.SeqMultiplicity { return s.seqMultiplicity }

// getDomainFunc is the definition of the "seq2multiset" domain function:
//
//	function seq2multiset(xs : Seq[T]) : Multiset[T]
func (s *SeqToMultisetImpl) getDomainFunc() *vpr.DomainFunc {
	return s.domainFunc.Get(func() *vpr.DomainFunc {
        if s.sourceDomain{
            result,known:=vpr.NewScopedSourceDomainFuncList(s.domainFuncName,sourcewriterlist.Literal(vpr.NewLocalVarDecl("xs",vpr.NewSeqType(s.typeVar),vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)),vpr.NewMultisetType(s.typeVar),false,vpr.NoPosition,vpr.NoInfo,s.domainName,vpr.NoTrafos)
            if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source library DomainFunc"})};return result
        }
		return vpr.NewDomainFunc(
			s.domainFuncName,
			[]vpr.AnyLocalVarDecl{vpr.NewLocalVarDecl("xs", vpr.NewSeqType(s.typeVar), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
			vpr.NewMultisetType(s.typeVar),
			false,
			rt.None[string](),
			vpr.NoPosition, vpr.NoInfo, s.domainName, vpr.NoTrafos,
		)
	})
}

// domainFuncApp is the definition of a (domain) function application "seq2multiset(`exp`)".
func (s *SeqToMultisetImpl) domainFuncApp(exp vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	switch t := exp.Typ().(type) {
	case *vpr.SeqType:
		domainFunc := s.getDomainFunc()
		typVarMap := rt.MapOf(rt.T2(s.typeVar, t.ElementType()))
		return vpr.DomainFuncAppObj.Apply(domainFunc, []vpr.Exp{exp}, typVarMap, pos, info, errT)
	default:
		util.Violation("expected a sequence type, but got " + rt.Str(t))
		panic("unreachable")
	}
}

// axiomIn is the definition of the "seq2multiset_in" domain axiom:
//
//	axiom seq2multiset_in {
//	  forall x : T, xs : Seq[T] :: { x in seq2multiset(xs) }
//	    x in seq2multiset(xs) == seqmultiplicity(x, xs)
//	}
func (s *SeqToMultisetImpl) axiomIn() vpr.DomainAxiom {
	return s.axiomInValue.Get(func() vpr.DomainAxiom {
		xDecl := vpr.NewLocalVarDecl("x", s.typeVar, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		xsDecl := vpr.NewLocalVarDecl("xs", vpr.NewSeqType(s.typeVar), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		left := vpr.NewAnySetContains(
			xDecl.LocalVar(),
			s.domainFuncApp(xsDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)
		right := s.seqMultiplicity.Create(xDecl.LocalVar(), xsDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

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

// axiomApp is the definition of the "seq2multiset_app" domain axiom:
//
//	axiom seq2multiset_app {
//	  forall xs : Seq[T], ys : Seq[T] :: { seq2multiset(xs ++ ys) }
//	    seq2multiset(xs ++ ys) == seq2multiset(xs) union seq2multiset(ys)
//	}
func (s *SeqToMultisetImpl) axiomApp() vpr.DomainAxiom {
	return s.axiomAppValue.Get(func() vpr.DomainAxiom {
		xsDecl := vpr.NewLocalVarDecl("xs", vpr.NewSeqType(s.typeVar), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		ysDecl := vpr.NewLocalVarDecl("ys", vpr.NewSeqType(s.typeVar), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		left := s.domainFuncApp(
			vpr.NewSeqAppend(xsDecl.LocalVar(), ysDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)
		right := vpr.NewAnySetUnion(
			s.domainFuncApp(xsDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			s.domainFuncApp(ysDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)

		return vpr.NewNamedDomainAxiom(
			s.domainFuncName+"_app",
			vpr.NewForall(
				[]*vpr.LocalVarDecl{xsDecl, ysDecl},
				[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{left}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
				vpr.NewEqCmp(left, right, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
				vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
			),
			vpr.NoPosition, vpr.NoInfo, s.domainName, vpr.NoTrafos,
		)
	})
}

// axiomSize is the definition of the "seq2multiset_size" domain axiom:
//
//	axiom seq2multiset_size {
//	  forall xs : Seq[T] :: { |seq2multiset(xs)| } |seq2multiset(xs)| == |xs|
//	}
func (s *SeqToMultisetImpl) axiomSize() vpr.DomainAxiom {
	return s.axiomSizeValue.Get(func() vpr.DomainAxiom {
		xsDecl := vpr.NewLocalVarDecl("xs", vpr.NewSeqType(s.typeVar), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		left := vpr.NewAnySetCardinality(s.domainFuncApp(xsDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		right := vpr.NewSeqLength(xsDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

		return vpr.NewNamedDomainAxiom(
			s.domainFuncName+"_size",
			vpr.NewForall(
				[]*vpr.LocalVarDecl{xsDecl},
				[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{left}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
				vpr.NewEqCmp(left, right, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
				vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
			),
			vpr.NoPosition, vpr.NoInfo, s.domainName, vpr.NoTrafos,
		)
	})
}

// getDomain is the "Seq2Multiset" Viper domain:
//
//	domain SeqToMultiset[T] {
//	  function seq2multiset(xs : Seq[T]) : Multiset[T]
//
//	  axiom seq2multiset_in {
//	    forall x : T, xs : Seq[T] :: { x in seq2multiset(xs) }
//	      x in seq2multiset(xs) == seqmultiplicity(x, xs)
//	  }
//
//	  axiom seq2multiset_app {
//	    forall xs : Seq[T], ys : Seq[T] :: { seq2multiset(xs ++ ys) }
//	      seq2multiset(xs ++ ys) == seq2multiset(xs) union seq2multiset(ys)
//	  }
//
//	  axiom seq2multiset_size {
//	    forall xs : Seq[T] :: { |seq2multiset(xs)| } |seq2multiset(xs)| == |xs|
//	  }
//	}
func (s *SeqToMultisetImpl) getDomain() *vpr.Domain {
	return s.domain.Get(func() *vpr.Domain {
        if s.sourceDomain{
            fs:=sourcewriterlist.Literal[*vpr.DomainFunc](s.getDomainFunc())
            axs:=sourcewriterlist.Literal[vpr.DomainAxiom](s.axiomIn(),s.axiomApp(),s.axiomSize())
            tv:=sourcewriterlist.Literal[*vpr.TypeVar](s.typeVar)
            d,known:=vpr.NewScopedSourceListDomain(s.domainName,vpr.ScopedSourceDomainListFields{Functions:fs,Axioms:axs,TypVars:tv},vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)
            if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source SeqToMultisetImpl Domain"})}
            return d
        }
		return vpr.NewDomain(
			s.domainName,
			[]*vpr.DomainFunc{s.getDomainFunc()},
			[]vpr.DomainAxiom{s.axiomIn(), s.axiomApp(), s.axiomSize()},
			[]*vpr.TypeVar{s.typeVar},
			rt.None[rt.Map[string, string]](),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)
	})
}

// Finalize finalizes translation. `addMemberFn` is called with any member that is part of the encoding.
func (s *SeqToMultisetImpl) Finalize(addMemberFn func(vpr.Member)) {
	if s.generateDomain {
		addMemberFn(s.getDomain())
	}
}

// Create creates the Viper (domain) function application that converts `exp` to a set.
func (s *SeqToMultisetImpl) Create(exp vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	s.generateDomain = true
	return s.domainFuncApp(exp, pos, info, errT)
}

func NewScopedSourceSeqToMultisetImpl(seqMultiplicity multiplicity.SeqMultiplicity)*SeqToMultisetImpl{
    p:=NewSeqToMultisetImpl(seqMultiplicity);p.sourceDomain=true;return p
}
