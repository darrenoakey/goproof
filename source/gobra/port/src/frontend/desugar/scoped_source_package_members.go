// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Desugar.scala418–441 selected package declaration collect, member flatMap,
// and independent following type-definition foreach. Program assembly remains
// the existing native projection boundary until its additional/List and Map laws.
package desugar
import(
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/util"
)
func(d *desugarer)sourcePackageMembers(p *ast.PPackage,shouldDesugar func(ast.PMember)bool)in.SourceDesugarResultVector[in.Member]{
    declarations:=p.Declarations()
    var accepted []ast.PMember
    for i:=0;i<declarations.Len();i++{
        m:=declarations.At(i)
        if x,ok:=noGhost(m).(ast.PMember);ok&&shouldDesugar(x){accepted=append(accepted,m)}
    }
    considered:=in.NewSourceDesugarResultVectorFromMappedResult(accepted)
    var members []in.Member
    for i:=0;i<considered.Len();i++{
        group:=d.sourcePackageMember(considered.At(i))
        for j:=0;j<group.Len();j++{members=append(members,group.At(j))}
    }
    result:=in.NewSourceDesugarResultVectorFromMappedResult(members)
    for i:=0;i<considered.Len();i++{
        if x,ok:=noGhost(considered.At(i)).(*ast.PTypeDef);ok{d.desugarAllTypeDefVariants(x)}
    }
    return result
}
func(d *desugarer)sourcePackageMember(m ast.PMember)in.SourceDesugarResultVector[in.Member]{
    empty:=func()in.SourceDesugarResultVector[in.Member]{return in.NewSourceDesugarResultVectorFromMappedResult[in.Member](nil)}
    singleton:=func(x in.Member)in.SourceDesugarResultVector[in.Member]{return in.NewSourceDesugarResultVectorFromMappedResult([]in.Member{x})}
    switch x:=noGhost(m).(type){
    case *ast.PVarDecl:return empty()
    case *ast.PConstDecl:
        constants:=d.sourceConstDeclD(x)
        widened,known:=util.SourceWriterVectorCovariantView[*in.GlobalConstDecl,in.Member](constants.SourceEffects())
        if !known{panic(scopedLoweringAttributionUnavailable{stage:"package constant Member covariance"})}
        return in.NewSourceDesugarResultVectorFromEffects(widened)
    case *ast.PMethodDecl:return singleton(d.registerMethod(x))
    case *ast.PFunctionDecl:
        option:=d.scopedMembers.registerFunction(d,x)
        // Actual Option.toVector None canonical empty or fresh singleton of
        // the retained Some payload, then covariant Vector[Member].
        if option.IsEmpty(){return empty()}
        fn:=in.NewSourceDesugarResultVectorFromMappedResult([]in.FunctionMember{option.Get()})
        widened,known:=util.SourceWriterVectorCovariantView[in.FunctionMember,in.Member](fn.SourceEffects())
        if !known{panic(scopedLoweringAttributionUnavailable{stage:"package function Member covariance"})}
        return in.NewSourceDesugarResultVectorFromEffects(widened)
    }
    switch x:=m.(type){
    case *ast.PClosureSpecDecl:return singleton(d.registerClosureSpec(x))
    case *ast.PMPredicateDecl:return singleton(d.registerMPredicate(x))
    case *ast.PFPredicateDecl:return singleton(d.registerFPredicate(x))
    case *ast.PImplementationProof:d.registerImplementationProof(x);return empty()
    default:return empty()
    }
}
