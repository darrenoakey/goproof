// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source: Gobra Program.scala:175,206–216,238,264–272,294,314–315,
// 541–567,605–607,1160–1175,1219–1221,1318–1347 and Rewritable.scala:19–47.
package internal

import "gobra-direct/reporting"

// Source create re-invokes the actual primary constructor, including
// require body evaluation. Retain the existing native constructor
// failure taxonomy; Scala reflection exception wrappers and malformed
// input diagnostics remain unresolved. No vector/BigInt occurrence
// identity is inferred from the existing native projections.
func recreateSourceRequired(n Node,info func()reporting.ParserInfo)(Node,bool){
    if isNilNode(n){return nil,false}
    switch x:=n.(type){
    case *GlobalVarDecl:
        if x.ScopedSourceGlobalVarMarked(){
            f,known:=x.ScopedSourceGlobalVarFields();if !known{panic(sourceDesugarResultVectorUnavailable{})}
            return NewSourceGlobalVarDecl(f,info()),true
        }
        return NewGlobalVarDecl(x.Left,x.DeclStmts,info()),true
    case *PureMethod:return NewPureMethod(x.Receiver,x.Name,x.Args,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body,x.IsOpaque,info()),true
    case *BuiltInMethod:return NewBuiltInMethod(x.ReceiverT,x.Tag,x.Name,x.ArgsT,info()),true
    case *PureMethodSubtypeProof:return NewPureMethodSubtypeProof(x.SubProxy,x.SuperT,x.SuperProxy,x.Receiver,x.Args,x.Results,x.Body,info()),true
    case *PureFunction:return NewPureFunction(x.Name,x.Args,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body,x.IsOpaque,info()),true
    case *BuiltInFunction:return NewBuiltInFunction(x.Tag,x.Name,x.ArgsT,info()),true
    case *BuiltInFPredicate:return NewBuiltInFPredicate(x.Tag,x.Name,x.ArgsT,info()),true
    case *BuiltInMPredicate:return NewBuiltInMPredicate(x.ReceiverT,x.Tag,x.Name,x.ArgsT,info()),true
    case *Access:return NewAccess(x.E,x.P,info()),true
    case *ItfTupleTerminationMeasure:
        if ScopedSourceTerminationMeasureMarked(x){return recreateSourceTerminationMeasure(x,info)}
        return NewItfTupleTerminationMeasure(x.Tuple,x.Cond,info()),true
    case *NonItfTupleTerminationMeasure:
        if ScopedSourceTerminationMeasureMarked(x){return recreateSourceTerminationMeasure(x,info)}
        return NewNonItfTupleTerminationMeasure(x.Tuple,x.Cond,info()),true
    case *Asserting:return NewAsserting(x.Assertion,x.In,info()),true
    case *Receive:return NewReceive(x.Channel,x.RecvChannel,x.RecvGivenPerm,x.RecvGotPerm,info()),true
    case *PermLit:return NewPermLit(x.Dividend,x.Divisor,info()),true
    case *PureFunctionLit:return NewPureFunctionLit(x.Name,x.Args,x.Captured,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body,info()),true
    case *BoundVar:return NewBoundVar(x.Id,x.Typ,info()),true
    case *ParameterIn:return NewParameterIn(x.Id,x.Typ_,info()),true
    case *ParameterOut:return NewParameterOut(x.Id,x.Typ_,info()),true
    case *GlobalConstVal:return NewGlobalConstVal(x.Id,x.Typ_,info()),true
    default:return nil,false
    }
}
