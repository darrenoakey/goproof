// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// QuantifiedPermissions.scala184–236,287–294 actual source List Forall
// direct structural branches and original dual metadata constructor.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceLibraryQPAttachMeta(fields *scopedSourceLibraryQuantifierOwner,body Exp,pos Position,info Info,errT ErrorTrafo)(*Forall,bool){
 if fields==nil||!fields.vars.list.Known()||!fields.triggers.list.Known(){return nil,false}
 first,known:=ScopedSourceNewLibraryForall(fields.vars.list,fields.triggers.list,body,pos,info,errT)
 if !known{return nil,false}
 finalInfo,known:=scopedSourceQuantifiedAttachMetaInfo(first,info)
 if !known{return nil,false}
 return ScopedSourceNewLibraryForall(fields.vars.list,fields.triggers.list,body,pos,finalInfo,errT)
}
func sourceLibraryQPAttachDefault(q *Forall,fields *scopedSourceLibraryQuantifierOwner,body Exp)(*Forall,bool){
 return sourceLibraryQPAttachMeta(fields,body,q.Pos(),q.Info(),NoTrafos)
}
func sourceLibraryQPDoDesugar(q *Forall,active map[Exp]bool)(sourcewriterlist.List[*Forall],bool){
 var no sourcewriterlist.List[*Forall]
 if !ScopedSourceLibraryQuantifierMarked(q){return no,false}
 matched,known:=sourceQuantifiedPermissionImplies(q);if !known{return no,false}
 if matched.IsEmpty(){return sourcewriterlist.Literal(q),true}
 pair:=matched.Get();cond,rhs:=pair.implies.Left(),pair.implies.Right()
 if !sourceTriggerPrefixBodyOwner(cond)||!sourceTriggerPrefixBodyOwner(rhs){return no,false}
 pure,known:=sourceQuantifiedPure(rhs);if !known{return no,false}
 if pure{return sourcewriterlist.Literal(q),true}
 if active[rhs]{return no,false};active[rhs]=true;defer delete(active,rhs)
 fields,known:=sourceLibraryQuantifierFields(q)
 if !known||!fields.vars.list.Known()||!fields.triggers.list.Known(){return no,false}
 switch r:=rhs.(type){
 case *And:
    e0,e1:=r.Left(),r.Right()
    first,known:=sourceLibraryQPAttachDefault(q,fields,NewImplies(cond,e0,rhs.Pos(),rhs.Info(),NoTrafos));if !known{return no,false}
    a,known:=sourceLibraryQPDoDesugar(first,active);if !known{return no,false}
    second,known:=sourceLibraryQPAttachDefault(q,fields,NewImplies(cond,e1,rhs.Pos(),rhs.Info(),NoTrafos));if !known{return no,false}
    rest,known:=sourceLibraryQPDoDesugar(second,active);if !known{return no,false}
    return sourcewriterlist.Concat(a,rest),true
 case *Implies:
    e0,e1:=r.Left(),r.Right()
    nextCond,known:=sourcePermissionAndWithInfo(cond,e0,cond.Pos(),cond.Info(),e0.Info());if !known{return no,false}
    next,known:=sourceLibraryQPAttachDefault(q,fields,NewImplies(nextCond,e1,rhs.Pos(),rhs.Info(),NoTrafos));if !known{return no,false}
    return sourceLibraryQPDoDesugar(next,active)
 case *CondExp:
    b,e0,e1:=r.Cond(),r.Thn(),r.Els()
    c0,known:=sourcePermissionAndWithInfo(cond,b,cond.Pos(),cond.Info(),b.Info());if !known{return no,false}
    c1,known:=sourcePermissionAndWithInfo(cond,NewNot(b,b.Pos(),b.Info(),NoTrafos),cond.Pos(),cond.Info(),b.Info());if !known{return no,false}
    first,known:=sourceLibraryQPAttachDefault(q,fields,NewImplies(c0,e0,rhs.Pos(),rhs.Info(),NoTrafos));if !known{return no,false}
    a,known:=sourceLibraryQPDoDesugar(first,active);if !known{return no,false}
    second,known:=sourceLibraryQPAttachDefault(q,fields,NewImplies(c1,e1,rhs.Pos(),rhs.Info(),NoTrafos));if !known{return no,false}
    rest,known:=sourceLibraryQPDoDesugar(second,active);if !known{return no,false}
    return sourcewriterlist.Concat(a,rest),true
 case *Forall:
    return sourceLibraryQPNested(q,fields,cond,r,active)
 case *Let:
    return sourceLibraryQPLet(q,fields,cond,r,active)
 default:
    return sourcewriterlist.Literal(q),true
 }
}
