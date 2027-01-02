// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/defaults/DefaultGlobalVarEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.

package defaults

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// DefaultGlobalVarEncoding mirrors class DefaultGlobalVarEncoding extends Encoding.
type DefaultGlobalVarEncoding struct {
	combinators.Encoding
}

var _ combinators.Encoding = (*DefaultGlobalVarEncoding)(nil)

func NewDefaultGlobalVarEncoding() *DefaultGlobalVarEncoding {
	e := &DefaultGlobalVarEncoding{}
	e.Encoding = newEncodingBase(e)
	return e
}

func (e *DefaultGlobalVarEncoding) GlobalVarDeclaration(ctx combinators.Context) rt.PF[in.Member, util.MemberWriter[[]*vpr.Function]] {
	return func(m in.Member) (util.MemberWriter[[]*vpr.Function], bool) {
		if decl, ok := m.(*in.GlobalVarDecl); ok {
			return e.GlobalVarDeclarationDefault(decl, ctx), true
		}
		return util.MemberWriter[[]*vpr.Function]{}, false
	}
}

// GlobalVarDeclarationDefault encodes global variable declarations as pure functions that return a
// pointer to the variable.
//
//	[ var x T = exp ] ->
//	  function x(): [ T ]
func (*DefaultGlobalVarEncoding) GlobalVarDeclarationDefault(decl *in.GlobalVarDecl, ctx combinators.Context) util.MemberWriter[[]*vpr.Function] {
    sourceMode:=util.ScopedSourceMemberWriterContext(ctx)
	termMeasure := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
        if sourceMode{return vpr.NewScopedSourceGlobalWildcard(pos,info,errT)}
		return vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), pos, info, errT)
	}, "This function is assumed to terminate")
    makeFunction:=func(l *in.GlobalVar)*vpr.Function{
        pos,info,errT:=metaOf(l)
        typ:=ctx.Typ(l.Typ)
        if sourceMode{
            measure,ok:=termMeasure.(*vpr.DecreasesWildcard);if !ok{panic(in.ScopedLookupTableUnavailable{Stage:"actual global termination wildcard"})}
            f,known:=vpr.NewScopedSourceGlobalFunction(l.Name.UniqueName,typ,measure,pos,info,errT)
            if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual global Function source fields"})}
            return f
        }
        return vpr.NewFunction(l.Name.UniqueName,nil,typ,[]vpr.Exp{termMeasure},nil,rt.None[vpr.Exp](),pos,info,errT)
    }
    if sourceMode{
        f,known:=decl.ScopedSourceGlobalVarFields()
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual global declaration source vars"})}
        values:=make([]*vpr.Function,f.Left.Len())
        for i:=range values{values[i]=makeFunction(f.Left.At(i))}
        return util.SourceGlobalFunctionsUnit(in.NewSourceDesugarResultVectorFromMappedResult(values))
    }
    return util.UnitWriter[util.MemberKind](mapSlice(decl.Left,makeFunction))
}
