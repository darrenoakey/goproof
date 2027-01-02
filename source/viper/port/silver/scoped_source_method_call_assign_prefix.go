// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Translator.scala300–322 actual methodCallAssign target map,
// complete zipWithIndex then concrete target tuple/temporary Some.
package silver
import(
    "fmt"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceMethodCallIndexedTarget struct{target Exp;index int32}
type sourceMethodCallTemps struct{
    receiverDecl,targetDecl *LocalVarDecl
    receiverInit *LocalVarAssign
    fieldAssign *FieldAssign
}
type sourceMethodCallTargetPair struct{
    temporary sourceoption.Option[*sourceMethodCallTemps]
    target *LocalVar
}
func(x *Translator)sourceMethodCallAssignPrefix(targets sourcewriterlist.List[PAssignTarget])(sourcewriterlist.List[*sourceMethodCallTargetPair],bool){
    var no sourcewriterlist.List[*sourceMethodCallTargetPair]
    if !targets.Known(){return no,false}
    // Original complete tTargets = targets map exp.
    translated,k:=sourcewriterlist.MapQualified(targets,func(t PAssignTarget)(Exp,bool){
        p,ok:=t.(PExp);if !ok{return nil,false}
        v:=x.Exp(p);return v,sourcePureFunctionNodeOwned(v)
    });if !k{return no,false}
    // Original full zipWithIndex (fresh Tuple2 in order) before next
    // strict source map selects LocalVar or FieldAccess.
    var index int32
    indexed:=sourcewriterlist.Map(translated,func(v Exp)*sourceMethodCallIndexedTarget{
        pair:=&sourceMethodCallIndexedTarget{v,index};index++;return pair
    })
    return sourcewriterlist.MapQualified(indexed,func(p *sourceMethodCallIndexedTarget)(*sourceMethodCallTargetPair,bool){
        switch v:=p.target.(type){
        case *LocalVar:
            return &sourceMethodCallTargetPair{sourceoption.None[*sourceMethodCallTemps](),v},true
        case *FieldAccess:
            // Original precisely independent receiver and target declarations.
            receiverName:=fmt.Sprintf("_receiver%d",p.index)
            receiverDecl:=NewLocalVarDecl(receiverName,v.Rcv().Typ(),NoPosition,NoInfo,NoTrafos)
            targetName:=fmt.Sprintf("_target%d",p.index)
            targetDecl:=NewLocalVarDecl(targetName,v.Typ(),NoPosition,NoInfo,NoTrafos)
            receiverUse:=NewLocalVar(receiverDecl.Name(),receiverDecl.Typ(),v.Rcv().Pos(),NoInfo,NoTrafos)
            // Original repeated receiver getter for RHS and position.
            receiverInit:=NewLocalVarAssign(receiverUse,v.Rcv(),v.Rcv().Pos(),NoInfo,NoTrafos)
            targetUse:=NewLocalVar(targetDecl.Name(),targetDecl.Typ(),v.Pos(),NoInfo,NoTrafos)
            field:=v.Field()
            pos:=v.Pos()
            info:=v.Info()
            nodeTrafo,k:=newSourceNodeTrafo(v);if !k{return nil,false}
            transformed,k:=sourceSelectedTrafoPlus(nodeTrafo,v.ErrT());if !k{return nil,false}
            accessed:=NewFieldAccess(receiverUse,field,pos,info,transformed)
            assigned:=NewFieldAssign(accessed,targetUse,accessed.Pos(),NoInfo,NoTrafos)
            // Actual fresh inner Tuple4 then Some then outer Tuple2.
            temps:=&sourceMethodCallTemps{receiverDecl,targetDecl,receiverInit,assigned}
            return &sourceMethodCallTargetPair{sourceoption.Some(temps),targetUse},true
        default:return nil,false
        }
    })
}
