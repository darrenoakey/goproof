// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// InverseFunctions.scala37–44 actual selected field inverse replacement.
package silver
import "gobra-direct/viper/deps/sourceoption"
type sourceInverseFieldReplaced struct{
 cond Exp
 receiver Exp
 perm sourceoption.Option[Exp]
}
func sourceInverseReplaceExp(e Exp,from *LocalVar,to *DomainFuncApp)(Exp,bool){
 n,known:=sourcePermissionReplace(e,from,to);if !known{return nil,false}
 result,ok:=n.(Exp)
 return result,ok&&sourceTriggerPrefixBodyOwner(result)
}
func sourceInverseFieldReplace(p *sourceInverseFieldPrefix)(*sourceInverseFieldReplaced,bool){
 if p==nil||p.acc==nil{return nil,false}
 cond:=p.cond
 loc,ok:=p.acc.Loc().(*FieldAccess);if !ok||loc==nil||loc.Self()!=loc{return nil,false}
 receiver:=loc.Rcv()
 perm,known:=ScopedSourceAccessPermissionOption(p.acc);if !known{return nil,false}
 count,known:=sourceInverseSeqLength(p.qvars);if !known{return nil,false}
 for i:=0;i<count;i++{
    // Three independent replacements; actual localVar and invsOfR(i)
    // demands repeat, last pair only inside the Option.map callback.
    v,known:=sourceInverseSeqIndex(p.qvars,i);if !known||v==nil||v.Self()!=v{return nil,false}
    from:=v.LocalVar()
    to,known:=sourceInverseSeqIndex(p.invsOfR,i);if !known{return nil,false}
    cond,known=sourceInverseReplaceExp(cond,from,to);if !known{return nil,false}
    v,known=sourceInverseSeqIndex(p.qvars,i);if !known||v==nil||v.Self()!=v{return nil,false}
    from=v.LocalVar()
    to,known=sourceInverseSeqIndex(p.invsOfR,i);if !known{return nil,false}
    receiver,known=sourceInverseReplaceExp(receiver,from,to);if !known{return nil,false}
    perm,known=sourceAccessOptionMap(perm,func(e Exp)(Exp,bool){
        v,known:=sourceInverseSeqIndex(p.qvars,i);if !known||v==nil||v.Self()!=v{return nil,false}
        from:=v.LocalVar()
        to,known:=sourceInverseSeqIndex(p.invsOfR,i);if !known{return nil,false}
        return sourceInverseReplaceExp(e,from,to)
    })
    if !known{return nil,false}
 }
 return &sourceInverseFieldReplaced{cond,receiver,perm},true
}
