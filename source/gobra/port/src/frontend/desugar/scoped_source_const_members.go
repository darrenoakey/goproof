// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Desugar.scala552–583 actual constant declaration Vector.flatMap,
// independent singleton/empty per source identifier occurrence.
package desugar
import(
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/theory"
    "gobra-direct/util"
    "gobra-direct/viper/rt"
)
func(d *desugarer)sourceConstDeclD(block *ast.PConstDecl)in.SourceDesugarResultVector[*in.GlobalConstDecl]{
    specs:=block.Specs
    var out []*in.GlobalConstDecl
    for i:=0;i<specs.Len();i++{
        values:=d.sourceConstSpecD(specs.At(i))
        for j:=0;j<values.Len();j++{out=append(out,values.At(j))}
    }
    return in.NewSourceDesugarResultVectorFromMappedResult(out)
}
func(d *desugarer)sourceConstSpecD(decl *ast.PConstSpec)in.SourceDesugarResultVector[*in.GlobalConstDecl]{
    left:=decl.Left
    var out []*in.GlobalConstDecl
    for i:=0;i<left.Len();i++{
        group:=d.sourceConstMemberD(left.At(i))
        for j:=0;j<group.Len();j++{out=append(out,group.At(j))}
    }
    return in.NewSourceDesugarResultVectorFromMappedResult(out)
}
func(d *desugarer)sourceConstMemberD(l ast.PDefLikeId)in.SourceDesugarResultVector[*in.GlobalConstDecl]{
    switch sc:=d.loweringRegular(d.info,l).(type){
    case *st.SingleConstant:
        src:=d.meta(sc.IdDef,d.info)
        gVar:=d.globalConstD(sc,src)
        x:=d.underlyingType(gVar.GetTyp())
        b,isBool:=x.(*in.BoolT)
        str,isString:=x.(*in.StringT)
        p,isPerm:=x.(*in.PermissionT)
        isExclusiveInt:=func()bool{_,isInt:=d.underlyingType(x).(*in.IntT);return isInt&&x.GetAddressability()==theory.Exclusive}
        var lit in.Lit
        a:=d.scopedAttribution
        switch{
        case isBool&&b.GetAddressability()==theory.Exclusive:
            constValue:=a.owner(contextInfo(sc.Context())).ScopedBoolConstantGetIn(a.scope,sc.Exp)
            lit=in.NewBoolLit(constValue,src)
        case isString&&str.GetAddressability()==theory.Exclusive:
            constValue:=a.owner(contextInfo(sc.Context())).ScopedStringConstantGetIn(a.scope,sc.Exp)
            lit=in.NewStringLit(constValue,src)
        case isExclusiveInt():
            constValue:=a.owner(contextInfo(sc.Context())).ScopedIntConstantGetIn(a.scope,sc.Exp)
            lit=in.NewIntLit(constValue,util.UnboundedInteger,util.Decimal,src)
        case isPerm&&p.GetAddressability()==theory.Exclusive:
            numerator,denominator:=a.owner(contextInfo(sc.Context())).ScopedPermConstantPairGetIn(a.scope,sc.Exp)
            lit=in.NewPermLit(numerator,denominator,src)
        default:panic(rt.NewNotImplementedError("an implementation is missing"))
        }
        return in.NewSourceDesugarResultVectorFromMappedResult([]*in.GlobalConstDecl{in.NewGlobalConstDecl(gVar,lit,src)})
    case *st.Wildcard:
        return in.NewSourceDesugarResultVectorFromMappedResult[*in.GlobalConstDecl](nil)
    default:panic(rt.NewNotImplementedError("an implementation is missing"))
    }
}
