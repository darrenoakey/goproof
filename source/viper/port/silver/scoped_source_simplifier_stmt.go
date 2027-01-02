// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Simplifier.scala245–251 actual selected statement rules.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceSimplifierStmt(n Node)(Node,bool,bool){
 if !sourceParsedProductAdmitted(n){return nil,false,false}
 switch x:=n.(type){
 case *Seqn:
    if x.sourceTerminationSeqn!=nil{return sourceSimplifierMixedSeqn(x)}
    fields,known:=sourceParsedSeqnFieldsOf(x);if !known{return nil,false,false}
    // Original first stable pattern Seqn(EmptyStmt, _) compares
    // the actual EmptyStmt Seqn object to first-list Seq[Stmt].
    // Those distinct actual classes cannot match. Do not silently
    // change the original rule to a new ss.isEmpty condition.
    _=actualSourceParsedEmptyStmt()
    target:=actualSourceParsedEmptyStmt()
    contains:=false;valid:=true
    sourcewriterlist.Forall(fields.statements,func(s Stmt)bool{
        same,known:=sourceParsedNodeEqual(s,target)
        if !known{valid=false;return false};if same{contains=true;return false};return true
    })
    if !valid{return nil,false,false}
    if contains{
        filtered,known:=sourcewriterlist.FilterQualified(fields.statements,func(s Stmt)(bool,bool){
            same,known:=sourceParsedNodeEqual(s,actualSourceParsedEmptyStmt());return !same,known
        })
        if !known{return nil,false,false}
        result,known:=newSourceParsedSeqn(sourceParsedSeqnFields{statements:filtered,declarations:fields.declarations},x.Pos(),x.Info(),x.ErrT())
        return result,known,known
    }
 case *If:
    c,t,f:=x.Cond(),x.Thn(),x.Els()
    same,known:=sourceParsedNodeEqual(actualSourceParsedEmptyStmt(),t);if !known{return nil,false,false}
    if same{
        same,known=sourceParsedNodeEqual(actualSourceParsedEmptyStmt(),f);if !known{return nil,false,false}
        if same{return actualSourceParsedEmptyStmt(),true,true}
    }
    if _,ok:=c.(*TrueLit);ok{return t,true,true}
    if _,ok:=c.(*FalseLit);ok{return f,true,true}
 }
 return nil,false,true
}
