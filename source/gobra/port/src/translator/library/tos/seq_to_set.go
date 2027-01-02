// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/tos/SeqToSet.scala and
// src/main/scala/viper/gobra/translator/library/tos/SeqToSetImpl.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Scala default arguments (vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos) are passed explicitly.
package tos

import (
    "gobra-direct/viper/deps/sourcewriterlist"
	"strings"

	"gobra-direct/translator/library"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// SeqToSet mirrors trait SeqToSet extends Generator.
type SeqToSet interface {
	library.Generator

	Create(exp vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp
}

// SeqToSetImpl mirrors class SeqToSetImpl extends SeqToSet.
type SeqToSetImpl struct {
    sourceDomain bool
	domainName     string
	domainFuncName string
	typeVar        *vpr.TypeVar

	// generateDomain determines whether the "Seq2Set" domain should be generated upon finalisation.
	generateDomain bool

	domainFunc rt.Lazy[*vpr.DomainFunc]
	domain     rt.Lazy[*vpr.Domain]
	axiomInValue rt.Lazy[vpr.DomainAxiom]
	axiomAppValue rt.Lazy[vpr.DomainAxiom]
	axiomLenValue rt.Lazy[vpr.DomainAxiom]
}

// NewSeqToSetImpl creates the component.
func NewSeqToSetImpl() *SeqToSetImpl {
	const domainName = "Seq2Set"
	return &SeqToSetImpl{
		domainName:     domainName,
		domainFuncName: strings.ToLower(domainName),
		typeVar:        vpr.NewTypeVar("T"),
	}
}

// getDomainFunc is the definition of the "seq2set" domain function:
//
//	function seq2set(xs : Seq[T]) : Set[T]
func (s *SeqToSetImpl) getDomainFunc() *vpr.DomainFunc {
	return s.domainFunc.Get(func() *vpr.DomainFunc {
        if s.sourceDomain{
            result,known:=vpr.NewScopedSourceDomainFuncList(s.domainFuncName,sourcewriterlist.Literal(vpr.NewLocalVarDecl("xs",vpr.NewSeqType(s.typeVar),vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)),vpr.NewSetType(s.typeVar),false,vpr.NoPosition,vpr.NoInfo,s.domainName,vpr.NoTrafos)
            if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source library DomainFunc"})};return result
        }
		return vpr.NewDomainFunc(
			s.domainFuncName,
			[]vpr.AnyLocalVarDecl{vpr.NewLocalVarDecl("xs", vpr.NewSeqType(s.typeVar), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
			vpr.NewSetType(s.typeVar),
			false,
			rt.None[string](),
			vpr.NoPosition, vpr.NoInfo, s.domainName, vpr.NoTrafos,
		)
	})
}

// domainFuncApp is the definition of a (domain) function application "seq2set(`exp`)".
func (s *SeqToSetImpl) domainFuncApp(exp vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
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

// axiomIn is the definition of the "seq2set_in" domain axiom:
//
//	axiom seq2set_in {
//	  forall xs : Seq[T], e : T :: { e in seq2set(xs) }
//	    e in xs <==> e in seq2set(xs)
//	}
func (s *SeqToSetImpl) axiomIn() vpr.DomainAxiom {
	return s.axiomInValue.Get(func() vpr.DomainAxiom {
		xsDecl := vpr.NewLocalVarDecl("xs", vpr.NewSeqType(s.typeVar), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		eDecl := vpr.NewLocalVarDecl("e", s.typeVar, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		left := vpr.NewSeqContains(eDecl.LocalVar(), xsDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		right := vpr.NewAnySetContains(
			eDecl.LocalVar(),
			s.domainFuncApp(xsDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)

		// NOTE: there doesn't seem to be an AST node for logical equivalence
		// in Silver, so I translate to an equality comparison instead.

		return vpr.NewNamedDomainAxiom(
			s.domainFuncName+"_in",
			vpr.NewForall(
				[]*vpr.LocalVarDecl{xsDecl, eDecl},
				[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{right}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
				vpr.NewEqCmp(left, right, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
				vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
			),
			vpr.NoPosition, vpr.NoInfo, s.domainName, vpr.NoTrafos,
		)
	})
}

// axiomApp is the definition of the "seq2set_app" domain axiom:
//
//	axiom seq2set_app {
//	  forall xs : Seq[T], ys : Seq[T] ::
//	    { seq2set(xs ++ ys) } { seq2set(xs) union seq2set(ys) }
//	      seq2set(xs ++ ys) == seq2set(xs) union seq2set(ys)
//	}
//
// As in the Scala source, only the first of the two documented triggers is generated.
func (s *SeqToSetImpl) axiomApp() vpr.DomainAxiom {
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

// axiomLen is the definition of the "seq2set_len" domain axiom:
//
//	axiom seq2set_len {
//	  forall xs : Seq[T] :: { |seq2set(xs)| } |seq2set(xs)| <= |xs|
//	}
func (s *SeqToSetImpl) axiomLen() vpr.DomainAxiom {
	return s.axiomLenValue.Get(func() vpr.DomainAxiom {
		xsDecl := vpr.NewLocalVarDecl("xs", vpr.NewSeqType(s.typeVar), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		left := vpr.NewAnySetCardinality(s.domainFuncApp(xsDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		right := vpr.NewSeqLength(xsDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

		return vpr.NewNamedDomainAxiom(
			s.domainFuncName+"_len",
			vpr.NewForall(
				[]*vpr.LocalVarDecl{xsDecl},
				[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{left}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
				vpr.NewLeCmp(left, right, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
				vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
			),
			vpr.NoPosition, vpr.NoInfo, s.domainName, vpr.NoTrafos,
		)
	})
}

// getDomain is the "Seq2Set" Viper domain:
//
//	domain SeqToSet[T] {
//	  function seq2set(xs : Seq[T]) : Set[T]
//
//	  axiom seq2set_in {
//	    forall xs : Seq[T], e : T :: { e in seq2set(xs) }
//	      e in xs <==> e in seq2set(xs)
//	  }
//
//	  axiom seq2set_app {
//	    forall xs : Seq[T], ys : Seq[T] ::
//	      { seq2set(xs ++ ys) } { seq2set(xs) union seq2set(ys) }
//	        seq2set(xs ++ ys) == seq2set(xs) union seq2set(ys)
//	  }
//
//	  axiom seq2set_len {
//	    forall xs : Seq[T] :: { |seq2set(xs)| } |seq2set(xs)| <= |xs|
//	  }
//	}
func (s *SeqToSetImpl) getDomain() *vpr.Domain {
	return s.domain.Get(func() *vpr.Domain {
        if s.sourceDomain{
            fs:=sourcewriterlist.Literal[*vpr.DomainFunc](s.getDomainFunc())
            axs:=sourcewriterlist.Literal[vpr.DomainAxiom](s.axiomIn(),s.axiomApp(),s.axiomLen())
            tv:=sourcewriterlist.Literal[*vpr.TypeVar](s.typeVar)
            d,known:=vpr.NewScopedSourceListDomain(s.domainName,vpr.ScopedSourceDomainListFields{Functions:fs,Axioms:axs,TypVars:tv},vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)
            if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source SeqToSetImpl Domain"})}
            return d
        }
		return vpr.NewDomain(
			s.domainName,
			[]*vpr.DomainFunc{s.getDomainFunc()},
			[]vpr.DomainAxiom{s.axiomIn(), s.axiomApp(), s.axiomLen()},
			[]*vpr.TypeVar{s.typeVar},
			rt.None[rt.Map[string, string]](),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)
	})
}

// Finalize finalizes translation. `addMemberFn` is called with any member that is part of the encoding.
func (s *SeqToSetImpl) Finalize(addMemberFn func(vpr.Member)) {
	if s.generateDomain {
		addMemberFn(s.getDomain())
	}
}

// Create creates the Viper (domain) function application
// that converts "seq2set(`exp`)" to a set.
func (s *SeqToSetImpl) Create(exp vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	s.generateDomain = true
	return s.domainFuncApp(exp, pos, info, errT)
}

func NewScopedSourceSeqToSetImpl()*SeqToSetImpl{
    p:=NewSeqToSetImpl();p.sourceDomain=true;return p
}
