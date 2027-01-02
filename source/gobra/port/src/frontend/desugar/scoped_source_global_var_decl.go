// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Desugar.scala462–515 global declaration retained two maps,
// RHS writer map, default and single assignment selected branches.
// Actual Tuple multi-assignment producer remains a separate source gate.
package desugar
import(
    "fmt"
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/theory"
    "gobra-direct/util"
)
func(d *desugarer)sourceGlobalDeclarationBlock(wr w[in.Stmt])in.Stmt{
    decls,known:=wr.ScopedSourceDeclarations()
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"source global Writer decls"})}
    if decls.Len()==0{
        stmts,known:=wr.ScopedSourceStatements();if !known{panic(scopedLoweringAttributionUnavailable{stage:"source global Writer stmts"})}
        if stmts.Len()==0{res,known:=wr.ScopedSourceResult();if !known{panic(scopedLoweringAttributionUnavailable{stage:"source global Writer res"})};return res}
    }
    decls,known=wr.ScopedSourceDeclarations();if !known{panic(scopedLoweringAttributionUnavailable{stage:"source global Writer block decls"})}
    stmts,known:=wr.ScopedSourceStatements();if !known{panic(scopedLoweringAttributionUnavailable{stage:"source global Writer block stmts"})}
    res,known:=wr.ScopedSourceResult();if !known{panic(scopedLoweringAttributionUnavailable{stage:"source global Writer block res"})}
    appended,known:=util.SourceWriterVectorAppendOne(stmts,res);if !known{panic(scopedLoweringAttributionUnavailable{stage:"source global Writer block :+"})}
    metaRes,known:=wr.ScopedSourceResult();if !known{panic(scopedLoweringAttributionUnavailable{stage:"source global Writer block info"})}
    return in.NewSourceWriterBlock(in.NewSourceDesugarResultVectorFromEffects(decls),in.NewSourceDesugarResultVectorFromEffects(appended),metaRes.GetInfo())
}
func(d *desugarer)sourceGlobalVarDeclD(decl *ast.PVarDecl)*in.GlobalVarDecl{
    util.ViolationCondition(decl.Left.Len()==decl.Right.Len()||decl.Right.Len()==0||decl.Right.Len()==1,func()string{return "Unexpected case reached"})
    src:=d.meta(decl,d.info)
    left:=decl.Left
    regulars:=make([]st.Regular,left.Len())
    for i:=range regulars{regulars[i]=d.loweringRegular(d.info,left.At(i))}
    regularVector:=in.NewSourceDesugarResultVectorFromMappedResult(regulars)
    globals:=make([]*in.GlobalVar,regularVector.Len())
    for i:=range globals{
        switch e:=regularVector.At(i).(type){
        case *st.GlobalVariable:globals[i]=d.globalVarD(e,src)
        case *st.Wildcard:
            typ:=d.typeD(d.loweringIdType(d.info,e.Decl),theory.Wildcard,src)
            scope:=d.loweringCodeRoot(d.info,decl).(*ast.PPackage)
            globals[i]=d.freshGlobalVar(typ,scope,contextInfo(e.Context()),src)
        default:util.Violation(fmt.Sprintf("Expected a global variable or wildcard, but instead got %v",e))
        }
    }
    gvars:=in.NewSourceDesugarResultVectorFromMappedResult(globals)
    right:=decl.Right
    rhsContext:=emptyFunctionContext()
    writers:=make([]w[in.Expr],right.Len())
    for i:=range writers{writers[i]=d.exprD(rhsContext,d.info,right.At(i))}
    exps:=in.NewSourceDesugarResultVectorFromMappedResult(writers)
    assume:=func(l *in.GlobalVar,r in.Expr)in.Stmt{return in.NewAssume(in.NewExprAssertion(in.NewGhostEqCmp(l,r,src),src),src)}
    isShared:=func(v *in.GlobalVar)bool{return v.GetTyp().GetAddressability().IsShared()}
    var assigns []in.Stmt
    if decl.Right.Len()==0{
        for i:=0;i<gvars.Len();i++{
            v:=gvars.At(i)
            if isShared(v){assigns=append(assigns,d.singleAss(in.NewAssigneeVar(v),in.NewDfltVal(v.GetTyp().WithAddressability(theory.Exclusive),src),src))}else{assigns=append(assigns,assume(v,in.NewDfltVal(v.GetTyp(),src)))}
        }
    }else if decl.Right.Len()==1&&decl.Right.Len()!=decl.Left.Len(){
        // Original Tuple result from impure call has not yet retained
        // its actual source target Vector. Do not mark native Args.
        panic(scopedLoweringAttributionUnavailable{stage:"actual global multi-assignment Tuple source vector"})
    }else{
        type pair struct{l *in.GlobalVar;wr w[in.Expr]}
        count:=gvars.Len();if exps.Len()<count{count=exps.Len()}
        zipped:=make([]*pair,count)
        for i:=range zipped{zipped[i]=&pair{gvars.At(i),exps.At(i)}}
        pairs:=in.NewSourceDesugarResultVectorFromMappedResult(zipped)
        for i:=0;i<pairs.Len();i++{
            p:=pairs.At(i)
            // Source pattern guard before actual Writer.map.
            if isShared(p.l){
                assigns=append(assigns,d.sourceGlobalDeclarationBlock(mapW(p.wr,func(r in.Expr)in.Stmt{return d.singleAss(in.NewAssigneeVar(p.l),r,src)})))
            }else{
                assigns=append(assigns,d.sourceGlobalDeclarationBlock(mapW(p.wr,func(r in.Expr)in.Stmt{return assume(p.l,r)})))
            }
        }
    }
    return in.NewSourceGlobalVarDecl(in.SourceGlobalVarFields{Left:gvars,Statements:in.NewSourceDesugarResultVectorFromMappedResult(assigns)},src)
}
