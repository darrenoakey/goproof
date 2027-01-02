/*
 * Scala (https://www.scala-lang.org)
 *
 * Copyright EPFL and Lightbend, Inc. dba Akka
 *
 * Licensed under Apache License 2.0
 * (http://www.apache.org/licenses/LICENSE-2.0).
 *
 * See the NOTICE file distributed with this work for
 * additional information regarding copyright ownership.
 */
//
// Modified 2027-01-01: selected Scala 2.13.18 Either Left/Right,
// LeftProjection and toOption; Gobra AmbiguityResolution.scala19–45.
// Prior notices retained under viper/port/licenses, publication hold.
// No arbitrary Either values or generic source representation.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

type scopedSourceExprOrType interface{sourceExprOrType()}
type scopedSourceExprLeft struct{value ast.PExpression}
type scopedSourceExprRight struct{value ast.PType}
func(*scopedSourceExprLeft)sourceExprOrType(){}
func(*scopedSourceExprRight)sourceExprOrType(){}

func(a *scopedAmbiguity)exprOrTypeSourceIn(s *sourcebase.AttributeScope,n ast.PExpressionOrType)scopedSourceExprOrType{
    switch node:=n.(type){
    case *ast.PNamedOperand:
        if a.pointsToType(s,node.Id){return &scopedSourceExprRight{value:node}}
        return &scopedSourceExprLeft{value:node}
    case *ast.PDeref:
        if _,left:=a.exprOrTypeSourceIn(s,node.Base).(*scopedSourceExprLeft);left{
            return &scopedSourceExprLeft{value:node}
        }
        return &scopedSourceExprRight{value:node}
    case *ast.PDot:
        // Original Either.fold; base expression branch must never demand
        // type/underlying resolution, qualified type branch only.
        switch base:=a.exprOrTypeSourceIn(s,node.Base).(type){
        case *scopedSourceExprLeft:return &scopedSourceExprLeft{value:node}
        case *scopedSourceExprRight:
            switch a.underlying(s,a.symb(s,base.value)).(type){
            case *st.ImportT,*st.AdtT:
                if a.pointsToType(s,node.Id){return &scopedSourceExprRight{value:node}}
            }
            return &scopedSourceExprLeft{value:node}
        default:panic(scopedReceiverCollectionUnavailable{stage:"actual Ambiguity Either.fold"})
        }
    case ast.PExpression:return &scopedSourceExprLeft{value:node}
    case ast.PType:return &scopedSourceExprRight{value:node}
    default:
        util.Violation("ExprOrType: unmatched expression-or-type")
        return nil
    }
}

type scopedSourceExprLeftProjection struct{either scopedSourceExprOrType}
func(p *scopedSourceExprLeftProjection)toOption()ast.SourceAstOption[ast.PExpression]{
    switch x:=p.either.(type){
    case *scopedSourceExprLeft:return ast.NewSourceAstSome[ast.PExpression](x.value)
    case *scopedSourceExprRight:return ast.NewSourceAstNone[ast.PExpression]()
    default:panic(scopedReceiverCollectionUnavailable{stage:"actual Ambiguity LeftProjection.toOption"})
    }
}
func(a *scopedAmbiguity)asSourceExprIn(s *sourcebase.AttributeScope,n ast.PExpressionOrType)ast.SourceAstOption[ast.PExpression]{
    // Original exprOrType(n).left.toOption, fresh LeftProjection.
    p:=&scopedSourceExprLeftProjection{either:a.exprOrTypeSourceIn(s,n)}
    return p.toOption()
}
func(a *scopedAmbiguity)asSourceTypeIn(s *sourcebase.AttributeScope,n ast.PExpressionOrType)ast.SourceAstOption[ast.PType]{
    switch x:=a.exprOrTypeSourceIn(s,n).(type){
    case *scopedSourceExprRight:return ast.NewSourceAstSome[ast.PType](x.value)
    case *scopedSourceExprLeft:return ast.NewSourceAstNone[ast.PType]()
    default:panic(scopedReceiverCollectionUnavailable{stage:"actual Ambiguity Either.toOption"})
    }
}
