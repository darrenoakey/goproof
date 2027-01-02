// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/tos/OptionToSeqImpl.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Scala default arguments (vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos) are passed explicitly.
//
// The Options component must use the same flat Silver types (Typ returning *vpr.DomainType, and IsNone and Get
// returning *vpr.DomainFuncApp).
package tos

import (
    "gobra-direct/viper/deps/sourcewriterlist"
	"gobra-direct/translator/library/options"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// OptionToSeqImpl mirrors class OptionToSeqImpl extends OptionToSeq.
type OptionToSeqImpl struct {
    sourceDomain bool
	options        options.Options
	domainName     string
	domainFuncName string
	typeVar        *vpr.TypeVar

	// generateDomain determines whether the Viper domain should be generated upon finalisation.
	generateDomain bool

	// The domain function and the domain are Scala lazy vals: building them marks the option domain as used.
	domainFunc rt.Lazy[*vpr.DomainFunc]
	domain     rt.Lazy[*vpr.Domain]
	opt2seqAxiomValue rt.Lazy[vpr.DomainAxiom]
}

// NewOptionToSeqImpl creates the component on top of the given option component.
func NewOptionToSeqImpl(options options.Options) *OptionToSeqImpl {
	return &OptionToSeqImpl{
		options:        options,
		domainName:     "OptToSeq",
		domainFuncName: "opt2seq",
		typeVar:        vpr.NewTypeVar("T"),
	}
}

// getDomainFunc is the domain function
//
//	function opt2seq(o : Option[T]) : Seq[T]
func (s *OptionToSeqImpl) getDomainFunc() *vpr.DomainFunc {
	return s.domainFunc.Get(func() *vpr.DomainFunc {
        if s.sourceDomain{
            result,known:=vpr.NewScopedSourceDomainFuncList(s.domainFuncName,sourcewriterlist.Literal(vpr.NewLocalVarDecl("o",s.options.Typ(s.typeVar),vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)),vpr.NewSeqType(s.typeVar),false,vpr.NoPosition,vpr.NoInfo,s.domainName,vpr.NoTrafos)
            if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source library DomainFunc"})};return result
        }
		return vpr.NewDomainFunc(
			s.domainFuncName,
			[]vpr.AnyLocalVarDecl{vpr.NewLocalVarDecl("o", s.options.Typ(s.typeVar), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
			vpr.NewSeqType(s.typeVar),
			false,
			rt.None[string](),
			vpr.NoPosition, vpr.NoInfo, s.domainName, vpr.NoTrafos,
		)
	})
}

// opt2seqAxiom is
//
//	axiom {
//	  forall o : Option[T] :: { opt2seq(o) }
//	    opt2seq(o) == (optIsNone(o) ? Seq() : Seq(optGet(o)))
//	}
func (s *OptionToSeqImpl) opt2seqAxiom() vpr.DomainAxiom {
	return s.opt2seqAxiomValue.Get(func() vpr.DomainAxiom {
		oDecl := vpr.NewLocalVarDecl("o", s.options.Typ(s.typeVar), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		expr := s.Create(oDecl.LocalVar(), s.typeVar, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

		return vpr.NewAnonymousDomainAxiom(
			vpr.NewForall(
				[]*vpr.LocalVarDecl{oDecl},
				[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{expr}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
				vpr.NewEqCmp(
					expr,
					vpr.NewCondExp(
						s.options.IsNone(oDecl.LocalVar(), s.typeVar, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
						vpr.NewEmptySeq(s.typeVar, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
						vpr.NewExplicitSeq(
							[]vpr.Exp{s.options.Get(oDecl.LocalVar(), s.typeVar, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
							vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
						),
						vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
					),
					vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
				),
				vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
			),
			vpr.NoPosition, vpr.NoInfo, s.domainName, vpr.NoTrafos,
		)
	})
}

// getDomain is
//
//	domain OptToSeq[T] {
//	  function opt2seq(o : Option[T]) : Seq[T]
//	}
//
// together with the axiom above.
func (s *OptionToSeqImpl) getDomain() *vpr.Domain {
	return s.domain.Get(func() *vpr.Domain {
        if s.sourceDomain{
            fs:=sourcewriterlist.Literal[*vpr.DomainFunc](s.getDomainFunc())
            axs:=sourcewriterlist.Literal[vpr.DomainAxiom](s.opt2seqAxiom())
            tv:=sourcewriterlist.Literal[*vpr.TypeVar](s.typeVar)
            d,known:=vpr.NewScopedSourceListDomain(s.domainName,vpr.ScopedSourceDomainListFields{Functions:fs,Axioms:axs,TypVars:tv},vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)
            if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source OptionToSeqImpl Domain"})}
            return d
        }
		return vpr.NewDomain(
			s.domainName,
			[]*vpr.DomainFunc{s.getDomainFunc()},
			[]vpr.DomainAxiom{s.opt2seqAxiom()},
			[]*vpr.TypeVar{s.typeVar},
			rt.None[rt.Map[string, string]](),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)
	})
}

func (s *OptionToSeqImpl) Create(exp vpr.Exp, typ vpr.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	s.generateDomain = true
	domainFunc := s.getDomainFunc()
	typVarMap := rt.MapOf(rt.T2(s.typeVar, typ))
	return vpr.DomainFuncAppObj.Apply(domainFunc, []vpr.Exp{exp}, typVarMap, pos, info, errT)
}

func (s *OptionToSeqImpl) Finalize(addMemberFn func(vpr.Member)) {
	if s.generateDomain {
		addMemberFn(s.getDomain())
	}
}

func NewScopedSourceOptionToSeqImpl(options options.Options)*OptionToSeqImpl{
    p:=NewOptionToSeqImpl(options);p.sourceDomain=true;return p
}
