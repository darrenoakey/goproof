// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/slices/SlicesImpl.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.
//
// Every Viper name is bound to the flat gobra-direct/viper/silver package; concrete nodes are pointers.
//
// Semantics notes:
//   - Scala lazy vals are reproduced with lazyVal (an rt.Lazy per value), so each value is built on first use,
//     as in Scala. This matters because building sarray/smake/axioms calls the arrays generator, which may set
//     its own generateDomain flag.
//   - The axioms call Array, Offset, Len, Cap and Make, as in Scala (SlicesImpl.scala:91, 111, 131-132, 153-155,
//     195-205 and 258-267), so building an axiom also sets generateDomain (SlicesImpl.scala:363-420).
//
// Provisional dependencies, all in other Gobra files that have to use the flat silver types:
//   - translator/library/arrays Arrays: Typ, Len, Loc. The dynamic type of Typ(t) has to be *silver.DomainType,
//     since Make reads the type arguments of the array, as in Scala.
//   - translator/library Generator: Finalize(func(silver.Member)).
//   - translator/util Synthesized: func(silver.Position, silver.Info, silver.ErrorTrafo) T.
package slices

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourceoption"
	"math/big"

	"gobra-direct/translator/library/arrays"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// domainName is the Viper domain of slices.
const domainName = "Slice"

// Scala default arguments (NoPosition, NoInfo, NoTrafos).
var (
	np = vpr.NoPosition
	ni = vpr.NoInfo
	nt = vpr.NoTrafos
)

// lazyVal reproduces a Scala lazy val: the initialiser runs once, on first access.
type lazyVal[T any] struct {
	val  rt.Lazy[T]
	init func() T
}

func newLazy[T any](init func() T) *lazyVal[T] {
	return &lazyVal[T]{init: init}
}

func (l *lazyVal[T]) get() T {
	return l.val.Get(l.init)
}

// SlicesImpl mirrors class SlicesImpl(val arrays: Arrays) extends Slices.
type SlicesImpl struct {
    sourceDomain bool
	arrs arrays.Arrays

	typeVar    *vpr.TypeVar
	domainType *vpr.DomainType

	// generateDomain decides whether finalize emits the domain.
	generateDomain bool

	sarrayFunc  *lazyVal[*vpr.DomainFunc]
	soffsetFunc *lazyVal[*vpr.DomainFunc]
	slenFunc    *lazyVal[*vpr.DomainFunc]
	scapFunc    *lazyVal[*vpr.DomainFunc]
	smakeFunc   *lazyVal[*vpr.DomainFunc]
	saddFunc    *lazyVal[*vpr.Function]

	sliceOffsetNonnegAxiom     *lazyVal[vpr.DomainAxiom]
	sliceLenNonnegAxiom        *lazyVal[vpr.DomainAxiom]
	sliceLenLeqCapAxiom        *lazyVal[vpr.DomainAxiom]
	sliceCapLeqAlenAxiom       *lazyVal[vpr.DomainAxiom]
	sliceConstructorOverDecons *lazyVal[vpr.DomainAxiom]
	deconstructorsOverConstr   *lazyVal[sourceSliceDeconstructors]

	domain *lazyVal[*vpr.Domain]
}

// NewSlicesImpl constructs a SlicesImpl over the given arrays encoding.
func NewScopedSourceSlicesImpl(a arrays.Arrays)*SlicesImpl{return newSlicesImpl(a,true)}
func NewSlicesImpl(a arrays.Arrays)*SlicesImpl{return newSlicesImpl(a,false)}
func newSlicesImpl(a arrays.Arrays,sourceMode bool)*SlicesImpl{
	typeVar:=vpr.NewTypeVar("T")
    var domainType *vpr.DomainType
    if sourceMode{
        var known bool
        domainType,known=vpr.NewScopedSourceSingletonDomainType(domainName,typeVar,typeVar)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Slice eager DomainType"})}
    }else{
        domainType=vpr.NewDomainType(domainName,rt.MapOf(rt.T2[*vpr.TypeVar,vpr.Type](typeVar,typeVar)),[]*vpr.TypeVar{typeVar})
    }
    s:=&SlicesImpl{arrs:a,typeVar:typeVar,domainType:domainType,sourceDomain:sourceMode}

	// function sarray(s : Slice[T]) : ShArray[T]
	s.sarrayFunc = newLazy(func() *vpr.DomainFunc {
		if s.sourceDomain{
            args:=sourcewriterlist.Literal(s.localVarDecl("s",s.domainType))
            return sourceSliceDomainFunc("sarray",args,s.arrs.Typ(s.typeVar))
        }
        return vpr.NewDomainFunc("sarray", []vpr.AnyLocalVarDecl{s.localVarDecl("s", s.domainType)}, s.arrs.Typ(s.typeVar), false, rt.None[string](), np, ni, domainName, nt)
	})
	// function soffset(s : Slice[T]) : Int
	s.soffsetFunc = newLazy(func() *vpr.DomainFunc {
		if s.sourceDomain{
            args:=sourcewriterlist.Literal(s.localVarDecl("s",s.domainType))
            return sourceSliceDomainFunc("soffset",args,vpr.Int)
        }
        return vpr.NewDomainFunc("soffset", []vpr.AnyLocalVarDecl{s.localVarDecl("s", s.domainType)}, vpr.Int, false, rt.None[string](), np, ni, domainName, nt)
	})
	// function slen(s : Slice[T]) : Int
	s.slenFunc = newLazy(func() *vpr.DomainFunc {
		if s.sourceDomain{
            args:=sourcewriterlist.Literal(s.localVarDecl("s",s.domainType))
            return sourceSliceDomainFunc("slen",args,vpr.Int)
        }
        return vpr.NewDomainFunc("slen", []vpr.AnyLocalVarDecl{s.localVarDecl("s", s.domainType)}, vpr.Int, false, rt.None[string](), np, ni, domainName, nt)
	})
	// function scap(s : Slice[T]) : Int
	s.scapFunc = newLazy(func() *vpr.DomainFunc {
		if s.sourceDomain{
            args:=sourcewriterlist.Literal(s.localVarDecl("s",s.domainType))
            return sourceSliceDomainFunc("scap",args,vpr.Int)
        }
        return vpr.NewDomainFunc("scap", []vpr.AnyLocalVarDecl{s.localVarDecl("s", s.domainType)}, vpr.Int, false, rt.None[string](), np, ni, domainName, nt)
	})
	// function smake(arr: Array[T], offset: Int, len: Int, cap: Int): Slice[T]
	s.smakeFunc = newLazy(func() *vpr.DomainFunc {
        if s.sourceDomain{
            args:=sourcewriterlist.Literal(s.localVarDecl("a",s.arrs.Typ(s.typeVar)),s.localVarDecl("o",vpr.Int),s.localVarDecl("l",vpr.Int),s.localVarDecl("c",vpr.Int))
            return sourceSliceDomainFunc("smake",args,s.domainType)
        }
		return vpr.NewDomainFunc("smake", []vpr.AnyLocalVarDecl{
			s.localVarDecl("a", s.arrs.Typ(s.typeVar)),
			s.localVarDecl("o", vpr.Int),
			s.localVarDecl("l", vpr.Int),
			s.localVarDecl("c", vpr.Int),
		}, s.domainType, false, rt.None[string](), np, ni, domainName, nt)
	})

	s.sliceOffsetNonnegAxiom = newLazy(s.buildSliceOffsetNonneg)
	s.sliceLenNonnegAxiom = newLazy(s.buildSliceLenNonneg)
	s.sliceLenLeqCapAxiom = newLazy(s.buildSliceLenLeqCap)
	s.sliceCapLeqAlenAxiom = newLazy(s.buildSliceCapLeqAlen)
	s.sliceConstructorOverDecons = newLazy(s.buildSliceConstructorOverDeconstructor)
	s.deconstructorsOverConstr = newLazy(s.buildDeconstructorsOverConstructor)

	// function sadd(left: Int, right: Int): Int, ensures result == left + right, decreases, { left + right }
	s.saddFunc = newLazy(s.buildSadd)

	// SlicesImpl.scala:347-354: the arguments are evaluated left to right, so the functions are forced before the axioms.
	s.domain = newLazy(func() *vpr.Domain {
        if s.sourceDomain{return s.sourceSliceDomain()}
		functions := []*vpr.DomainFunc{s.sarrayFunc.get(), s.soffsetFunc.get(), s.slenFunc.get(), s.scapFunc.get(), s.smakeFunc.get()}
		axioms := []vpr.DomainAxiom{
			s.sliceOffsetNonnegAxiom.get(),
			s.sliceLenNonnegAxiom.get(),
			s.sliceLenLeqCapAxiom.get(),
			s.sliceCapLeqAlenAxiom.get(),
			s.sliceConstructorOverDecons.get(),
		}
		axioms = append(axioms, s.deconstructorsOverConstr.get().native...)
		return vpr.NewDomain(
			domainName,
			functions,
			axioms,
			[]*vpr.TypeVar{typeVar},
			rt.None[rt.Map[string, string]](), // interpretations = None
			np, ni, nt,
		)
	})
	return s
}

// Arrays gives the arrays encoding this encoding builds on (Scala `val arrays`).
func (s *SlicesImpl) Arrays() arrays.Arrays { return s.arrs }

// Finalize emits the domain and sadd when any slice operation was used.
func (s *SlicesImpl) Finalize(addMemberFn func(vpr.Member)) {
	if s.generateDomain {
		addMemberFn(s.domain.get())
		addMemberFn(s.saddFunc.get())
	}
}

// Array is a function application of "sarray".
func (s *SlicesImpl) Array(exp vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	s.generateDomain = true
    if s.sourceDomain{
        fn:=s.sarrayFunc.get()
        args:=in.NewSourceDesugarResultVectorFromMappedResult([]vpr.Exp{exp})
        map1,known:=vpr.ScopedSourceDomainTypeFullMap(rt.As[*vpr.DomainType](exp.Typ()))
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Slice application map"})}
        result,known:=vpr.ScopedSourceDomainAppVec1Apply(fn,args.SourceEffects(),map1,pos,info,errT)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Slice DomainFuncApp"})};return result
    }
	return vpr.DomainFuncAppObj.Apply(s.sarrayFunc.get(), []vpr.Exp{exp}, rt.As[*vpr.DomainType](exp.Typ()).TypVarsMap(), pos, info, errT)
}

// Cap is a function application of "scap".
func (s *SlicesImpl) Cap(exp vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
	s.generateDomain = true
    if s.sourceDomain{
        fn:=s.scapFunc.get()
        args:=in.NewSourceDesugarResultVectorFromMappedResult([]vpr.Exp{exp})
        map1,known:=vpr.ScopedSourceDomainTypeFullMap(rt.As[*vpr.DomainType](exp.Typ()))
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Slice application map"})}
        result,known:=vpr.ScopedSourceDomainAppVec1Apply(fn,args.SourceEffects(),map1,pos,info,errT)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Slice DomainFuncApp"})};return result
    }
	return vpr.DomainFuncAppObj.Apply(s.scapFunc.get(), []vpr.Exp{exp}, rt.As[*vpr.DomainType](exp.Typ()).TypVarsMap(), pos, info, errT)
}

// Len is a function application of "slen".
func (s *SlicesImpl) Len(exp vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	s.generateDomain = true
    if s.sourceDomain{
        fn:=s.slenFunc.get()
        args:=in.NewSourceDesugarResultVectorFromMappedResult([]vpr.Exp{exp})
        map1,known:=vpr.ScopedSourceDomainTypeFullMap(rt.As[*vpr.DomainType](exp.Typ()))
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Slice application map"})}
        result,known:=vpr.ScopedSourceDomainAppVec1Apply(fn,args.SourceEffects(),map1,pos,info,errT)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Slice DomainFuncApp"})};return result
    }
	return vpr.DomainFuncAppObj.Apply(s.slenFunc.get(), []vpr.Exp{exp}, rt.As[*vpr.DomainType](exp.Typ()).TypVarsMap(), pos, info, errT)
}

// Offset is a function application of "soffset".
func (s *SlicesImpl) Offset(exp vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	s.generateDomain = true
    if s.sourceDomain{
        fn:=s.soffsetFunc.get()
        args:=in.NewSourceDesugarResultVectorFromMappedResult([]vpr.Exp{exp})
        map1,known:=vpr.ScopedSourceDomainTypeFullMap(rt.As[*vpr.DomainType](exp.Typ()))
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Slice application map"})}
        result,known:=vpr.ScopedSourceDomainAppVec1Apply(fn,args.SourceEffects(),map1,pos,info,errT)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Slice DomainFuncApp"})};return result
    }
	return vpr.DomainFuncAppObj.Apply(s.soffsetFunc.get(), []vpr.Exp{exp}, rt.As[*vpr.DomainType](exp.Typ()).TypVarsMap(), pos, info, errT)
}

// Loc is the location of the cell `index` of slice `base`: arrays.loc(sarray(base), soffset(base) + index).
func (s *SlicesImpl) Loc(base vpr.Exp, index vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
	return s.arrs.Loc(
		s.Array(base, pos, info, errT),
		s.add(s.Offset(base, pos, info, errT), index, pos, info, errT),
		pos, info, errT,
	)
}

// Make is a function application of "smake".
func (s *SlicesImpl) Make(arr, off, length, capacity vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	s.generateDomain = true
    if s.sourceDomain{
        fn:=s.smakeFunc.get()
        args:=in.NewSourceDesugarResultVectorFromMappedResult([]vpr.Exp{arr, off, length, capacity})
        map1,known:=vpr.ScopedSourceDomainTypeFullMap(rt.As[*vpr.DomainType](arr.Typ()))
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Slice application map"})}
        result,known:=vpr.ScopedSourceDomainAppVec1Apply(fn,args.SourceEffects(),map1,pos,info,errT)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Slice DomainFuncApp"})};return result
    }
	return vpr.DomainFuncAppObj.Apply(s.smakeFunc.get(), []vpr.Exp{arr, off, length, capacity}, rt.As[*vpr.DomainType](arr.Typ()).TypVarsMap(), pos, info, errT)
}

// Typ gives the Viper domain type of slices.
func (s *SlicesImpl) Typ(t vpr.Type) *vpr.DomainType {
	s.generateDomain = true
    if s.sourceDomain{
        domain:=s.domain.get()
        result,known:=vpr.NewScopedSourceSingletonDomainTypeOf(domain,s.typeVar,t)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Slice DomainType apply"})};return result
    }
	return vpr.DomainTypeObj.Apply(s.domain.get(), rt.MapOf(rt.T2(s.typeVar, t)))
}

// add is a function application of "sadd".
func (s *SlicesImpl) add(left, right vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.FuncApp {
	s.generateDomain = true
    if s.sourceDomain{
        name:=s.saddFunc.get().Name()
        args:=sourcewriterlist.Literal(left,right)
        result,known:=vpr.ScopedSourceNewFuncAppList(name,args,pos,info,vpr.Int,errT)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source sadd FuncApp"})};return result
    }
	return vpr.NewFuncApp(s.saddFunc.get().Name(), []vpr.Exp{left, right}, pos, info, vpr.Int, errT)
}

// axiom slice_offset_nonneg { forall s : Slice[T] :: { soffset(s) } 0 <= soffset(s) }
func (s *SlicesImpl) buildSliceOffsetNonneg() vpr.DomainAxiom {
	sDecl := s.localVarDecl("s", s.domainType)
	exp := s.Offset(sDecl.LocalVar(), np, ni, nt)
    if s.sourceDomain{
	return vpr.NewAnonymousDomainAxiom(
		sourceSliceForall(sourcewriterlist.Literal(sDecl), sourcewriterlist.Literal(sourceSliceTrigger(sourcewriterlist.Literal[vpr.Exp](exp))),
			vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), np, ni, nt), exp, np, ni, nt), np, ni, nt),
		np, ni, domainName, nt,
	)
    }
	return vpr.NewAnonymousDomainAxiom(
		vpr.NewForall([]*vpr.LocalVarDecl{sDecl}, []*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{exp}, np, ni, nt)},
			vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), np, ni, nt), exp, np, ni, nt), np, ni, nt),
		np, ni, domainName, nt,
	)
}

// axiom slice_len_nonneg { forall s : Slice[T] :: { slen(s) } 0 <= slen(s) }
func (s *SlicesImpl) buildSliceLenNonneg() vpr.DomainAxiom {
	sDecl := s.localVarDecl("s", s.domainType)
	exp := s.Len(sDecl.LocalVar(), np, ni, nt)
    if s.sourceDomain{
	return vpr.NewAnonymousDomainAxiom(
		sourceSliceForall(sourcewriterlist.Literal(sDecl), sourcewriterlist.Literal(sourceSliceTrigger(sourcewriterlist.Literal[vpr.Exp](exp))),
			vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), np, ni, nt), exp, np, ni, nt), np, ni, nt),
		np, ni, domainName, nt,
	)
    }
	return vpr.NewAnonymousDomainAxiom(
		vpr.NewForall([]*vpr.LocalVarDecl{sDecl}, []*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{exp}, np, ni, nt)},
			vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), np, ni, nt), exp, np, ni, nt), np, ni, nt),
		np, ni, domainName, nt,
	)
}

// axiom slice_len_leq_cap { forall s : Slice[T] :: { slen(s) } { scap(s) } slen(s) <= scap(s) }
func (s *SlicesImpl) buildSliceLenLeqCap() vpr.DomainAxiom {
	sDecl := s.localVarDecl("s", s.domainType)
	left := s.Len(sDecl.LocalVar(), np, ni, nt)
	right := s.Cap(sDecl.LocalVar(), np, ni, nt)
    if s.sourceDomain{
	return vpr.NewAnonymousDomainAxiom(
		sourceSliceForall(sourcewriterlist.Literal(sDecl),
			sourcewriterlist.Literal(sourceSliceTrigger(sourcewriterlist.Literal[vpr.Exp](left)), sourceSliceTrigger(sourcewriterlist.Literal[vpr.Exp](right))),
			vpr.NewLeCmp(left, right, np, ni, nt), np, ni, nt),
		np, ni, domainName, nt,
	)
    }
	return vpr.NewAnonymousDomainAxiom(
		vpr.NewForall([]*vpr.LocalVarDecl{sDecl},
			[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{left}, np, ni, nt), vpr.NewTrigger([]vpr.Exp{right}, np, ni, nt)},
			vpr.NewLeCmp(left, right, np, ni, nt), np, ni, nt),
		np, ni, domainName, nt,
	)
}

// axiom slice_cap_leq_alen { forall s : Slice[T] :: { soffset(s), scap(s) } { alen(sarray(s)) }
//
//	soffset(s) + scap(s) <= alen(sarray(s)) }
func (s *SlicesImpl) buildSliceCapLeqAlen() vpr.DomainAxiom {
	sDecl := s.localVarDecl("s", s.domainType)
	soffset := s.Offset(sDecl.LocalVar(), np, ni, nt)
	scap := s.Cap(sDecl.LocalVar(), np, ni, nt)
	alen := s.arrs.Len(s.Array(sDecl.LocalVar(), np, ni, nt), np, ni, nt)
    if s.sourceDomain{
	return vpr.NewAnonymousDomainAxiom(
		sourceSliceForall(sourcewriterlist.Literal(sDecl),
			sourcewriterlist.Literal(sourceSliceTrigger(sourcewriterlist.Literal[vpr.Exp](soffset, scap)), sourceSliceTrigger(sourcewriterlist.Literal[vpr.Exp](alen))),
			vpr.NewLeCmp(vpr.NewAdd(soffset, scap, np, ni, nt), alen, np, ni, nt), np, ni, nt),
		np, ni, domainName, nt,
	)
    }
	return vpr.NewAnonymousDomainAxiom(
		vpr.NewForall([]*vpr.LocalVarDecl{sDecl},
			[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{soffset, scap}, np, ni, nt), vpr.NewTrigger([]vpr.Exp{alen}, np, ni, nt)},
			vpr.NewLeCmp(vpr.NewAdd(soffset, scap, np, ni, nt), alen, np, ni, nt), np, ni, nt),
		np, ni, domainName, nt,
	)
}

// axiom slice_constructor_over_deconstructor { forall s :: { sarray(s) }{ soffset(s) }{ slen(s) }{ scap(s) }
//
//	s == smake(sarray(s), soffset(s), slen(s), scap(s)) }
func (s *SlicesImpl) buildSliceConstructorOverDeconstructor() vpr.DomainAxiom {
	sDecl := s.localVarDecl("s", s.domainType)
	sv := sDecl.LocalVar()
	sarray := s.Array(sv, np, ni, nt)
	soff := s.Offset(sv, np, ni, nt)
	slen := s.Len(sv, np, ni, nt)
	scap := s.Cap(sv, np, ni, nt)
    if s.sourceDomain{
	return vpr.NewAnonymousDomainAxiom(
		sourceSliceForall(sourcewriterlist.Literal(sDecl),
			sourcewriterlist.Literal(
				sourceSliceTrigger(sourcewriterlist.Literal[vpr.Exp](sarray)),
				sourceSliceTrigger(sourcewriterlist.Literal[vpr.Exp](soff)),
				sourceSliceTrigger(sourcewriterlist.Literal[vpr.Exp](slen)),
				sourceSliceTrigger(sourcewriterlist.Literal[vpr.Exp](scap)),
			),
			vpr.NewEqCmp(sv, s.Make(sarray, soff, slen, scap, np, ni, nt), np, ni, nt), np, ni, nt),
		np, ni, domainName, nt,
	)
    }
	return vpr.NewAnonymousDomainAxiom(
		vpr.NewForall([]*vpr.LocalVarDecl{sDecl},
			[]*vpr.Trigger{
				vpr.NewTrigger([]vpr.Exp{sarray}, np, ni, nt),
				vpr.NewTrigger([]vpr.Exp{soff}, np, ni, nt),
				vpr.NewTrigger([]vpr.Exp{slen}, np, ni, nt),
				vpr.NewTrigger([]vpr.Exp{scap}, np, ni, nt),
			},
			vpr.NewEqCmp(sv, s.Make(sarray, soff, slen, scap, np, ni, nt), np, ni, nt), np, ni, nt),
		np, ni, domainName, nt,
	)
}

// axioms slice_deconstructor_over_constructor_{array,offset,len,cap}: under the constructor's preconditions
// 0 <= off && 0 <= len && len <= cap && off + cap <= alen(arr), each deconstructor returns the constructor argument.
type sourceSliceDeconstructors struct{native []vpr.DomainAxiom;source in.SourceDesugarResultVector[vpr.DomainAxiom]}
func (s *SlicesImpl) buildDeconstructorsOverConstructor() sourceSliceDeconstructors {
	arrDecl := s.localVarDecl("a", s.arrs.Typ(s.typeVar))
	arr := arrDecl.LocalVar()
	offDecl := s.localVarDecl("o", vpr.Int)
	off := offDecl.LocalVar()
	lehDecl := s.localVarDecl("l", vpr.Int)
	leh := lehDecl.LocalVar()
	cayDecl := s.localVarDecl("c", vpr.Int)
	cay := cayDecl.LocalVar()

	smake := s.Make(arr, off, leh, cay, np, ni, nt)
	lhs := vpr.NewAnd(
		vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), np, ni, nt), off, np, ni, nt),
		vpr.NewAnd(
			vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), np, ni, nt), leh, np, ni, nt),
			vpr.NewAnd(
				vpr.NewLeCmp(leh, cay, np, ni, nt),
				vpr.NewLeCmp(vpr.NewAdd(off, cay, np, ni, nt), s.arrs.Len(arr, np, ni, nt), np, ni, nt),
				np, ni, nt),
			np, ni, nt),
		np, ni, nt)

	funcAppArray := s.Array(smake, np, ni, nt)
	funcAppOffset := s.Offset(smake, np, ni, nt)
	funcAppLen := s.Len(smake, np, ni, nt)
	funcAppCap := s.Cap(smake, np, ni, nt)

	rhsArray := vpr.NewEqCmp(funcAppArray, arr, np, ni, nt)
	rhsOffset := vpr.NewEqCmp(funcAppOffset, off, np, ni, nt)
	rhsLen := vpr.NewEqCmp(funcAppLen, leh, np, ni, nt)
	rhsCap := vpr.NewEqCmp(funcAppCap, cay, np, ni, nt)

    var axiomArray vpr.DomainAxiom
    if s.sourceDomain{
	axiomArray = vpr.NewNamedDomainAxiom("deconstructor_over_constructor_array",
		sourceSliceForall(sourcewriterlist.Literal(arrDecl,offDecl,lehDecl,cayDecl),
			sourcewriterlist.Literal(sourceSliceTrigger(sourcewriterlist.Literal[vpr.Exp](funcAppArray))),
			vpr.NewImplies(lhs, rhsArray, np, ni, nt), np, ni, nt),
		np, ni, domainName, nt)
    }else{
	axiomArray = vpr.NewNamedDomainAxiom("deconstructor_over_constructor_array",
		vpr.NewForall([]*vpr.LocalVarDecl{arrDecl, offDecl, lehDecl, cayDecl},
			[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{funcAppArray}, np, ni, nt)},
			vpr.NewImplies(lhs, rhsArray, np, ni, nt), np, ni, nt),
		np, ni, domainName, nt)
    }
    var axiomOffset vpr.DomainAxiom
    if s.sourceDomain{
	axiomOffset = vpr.NewNamedDomainAxiom("deconstructor_over_constructor_offset",
		sourceSliceForall(sourcewriterlist.Literal(arrDecl,offDecl,lehDecl,cayDecl),
			sourcewriterlist.Literal(sourceSliceTrigger(sourcewriterlist.Literal[vpr.Exp](funcAppOffset))),
			vpr.NewImplies(lhs, rhsOffset, np, ni, nt), np, ni, nt),
		np, ni, domainName, nt)
    }else{
	axiomOffset = vpr.NewNamedDomainAxiom("deconstructor_over_constructor_offset",
		vpr.NewForall([]*vpr.LocalVarDecl{arrDecl, offDecl, lehDecl, cayDecl},
			[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{funcAppOffset}, np, ni, nt)},
			vpr.NewImplies(lhs, rhsOffset, np, ni, nt), np, ni, nt),
		np, ni, domainName, nt)
    }
    var axiomLen vpr.DomainAxiom
    if s.sourceDomain{
	axiomLen = vpr.NewNamedDomainAxiom("deconstructor_over_constructor_len",
		sourceSliceForall(sourcewriterlist.Literal(arrDecl,offDecl,lehDecl,cayDecl),
			sourcewriterlist.Literal(sourceSliceTrigger(sourcewriterlist.Literal[vpr.Exp](funcAppLen))),
			vpr.NewImplies(lhs, rhsLen, np, ni, nt), np, ni, nt),
		np, ni, domainName, nt)
    }else{
	axiomLen = vpr.NewNamedDomainAxiom("deconstructor_over_constructor_len",
		vpr.NewForall([]*vpr.LocalVarDecl{arrDecl, offDecl, lehDecl, cayDecl},
			[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{funcAppLen}, np, ni, nt)},
			vpr.NewImplies(lhs, rhsLen, np, ni, nt), np, ni, nt),
		np, ni, domainName, nt)
    }
    var axiomCap vpr.DomainAxiom
    if s.sourceDomain{
	axiomCap = vpr.NewNamedDomainAxiom("deconstructor_over_constructor_cap",
		sourceSliceForall(sourcewriterlist.Literal(arrDecl,offDecl,lehDecl,cayDecl),
			sourcewriterlist.Literal(sourceSliceTrigger(sourcewriterlist.Literal[vpr.Exp](funcAppCap))),
			vpr.NewImplies(lhs, rhsCap, np, ni, nt), np, ni, nt),
		np, ni, domainName, nt)

    }else{
	axiomCap = vpr.NewNamedDomainAxiom("deconstructor_over_constructor_cap",
		vpr.NewForall([]*vpr.LocalVarDecl{arrDecl, offDecl, lehDecl, cayDecl},
			[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{funcAppCap}, np, ni, nt)},
			vpr.NewImplies(lhs, rhsCap, np, ni, nt), np, ni, nt),
		np, ni, domainName, nt)

    }
	if s.sourceDomain{
        // Actual original fixed Vector literal after four axiom vals.
        source:=in.NewSourceDesugarResultVectorFromMappedResult([]vpr.DomainAxiom{axiomArray,axiomOffset,axiomLen,axiomCap})
        return sourceSliceDeconstructors{native:source.Values(),source:source}
    }
    return sourceSliceDeconstructors{native:[]vpr.DomainAxiom{axiomArray,axiomOffset,axiomLen,axiomCap}}
}

// function sadd(left: Int, right: Int): Int
//
//	ensures result == left + right
//	decreases
//	{ left + right }
func (s *SlicesImpl) buildSadd() *vpr.Function {
	lDecl := s.localVarDecl("left", vpr.Int)
	rDecl := s.localVarDecl("right", vpr.Int)
	body := vpr.NewAdd(lDecl.LocalVar(), rDecl.LocalVar(), np, ni, nt)
	post := vpr.NewEqCmp(vpr.NewResult(vpr.Int, np, ni, nt), body, np, ni, nt)
	pre := util.Synthesized(func(p vpr.Position, i vpr.Info, e vpr.ErrorTrafo) vpr.Exp {
        if s.sourceDomain{return vpr.NewScopedSourceEmptyDecreasesTuple(p,i,e)}
		return vpr.NewDecreasesTuple(nil, rt.None[vpr.Exp](), p, i, e)
	}, "Termination measure")
    if s.sourceDomain{
        name:="sadd"
        args:=sourcewriterlist.Literal(lDecl,rDecl)
        typ:=vpr.Int
        pres:=sourcewriterlist.Literal(pre)
        posts:=sourcewriterlist.Literal[vpr.Exp](post)
        result,known:=vpr.NewScopedSourceLibraryFunction(name,typ,vpr.ScopedSourceLibraryFunctionFields{Args:args,Pres:pres,Posts:posts,Body:sourceoption.Some[vpr.Exp](body)},np,ni,nt)
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source sadd Function"})};return result
    }
	return vpr.NewFunction("sadd", []*vpr.LocalVarDecl{lDecl, rDecl}, vpr.Int,
		[]vpr.Exp{pre}, []vpr.Exp{post}, rt.Some[vpr.Exp](body), np, ni, nt)
}

// localVarDecl is the Scala `LocalVarDecl(name, typ)()` with default meta.
func (s *SlicesImpl) localVarDecl(name string, t vpr.Type) *vpr.LocalVarDecl {
	return vpr.NewLocalVarDecl(name, t, np, ni, nt)
}

func sourceSliceTrigger(terms sourcewriterlist.List[vpr.Exp])*vpr.Trigger{
    result,known:=vpr.ScopedSourceNewLibraryTrigger(terms,np,ni,nt)
    if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Slice Trigger"})};return result
}
func sourceSliceForall(vars sourcewriterlist.List[*vpr.LocalVarDecl],triggers sourcewriterlist.List[*vpr.Trigger],body vpr.Exp,pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.Forall{
    result,known:=vpr.ScopedSourceNewLibraryForall(vars,triggers,body,pos,info,errT)
    if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Slice Forall"})};return result
}
