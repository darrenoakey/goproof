// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// InverseFunctions.scala19–102 actual selected List resource dispatch;
// ImpureAssumeRewriter.scala198–210/225–227 original first Assume rule.
package silver
func(i *InverseFunctionsT)sourceInverseMatchedWandList(m *scopedSourceQuantifiedPermissionMatch,p *Program)(*sourceInverseFunctionsResult,bool){
 if m==nil||m.forall==nil{return nil,false}
 owner,known:=sourceLibraryQuantifierFields(m.forall)
 if !known||!owner.vars.list.Known(){return nil,false}
 actual,ok:=m.access.(*MagicWand)
 if !ok||!sourceParsedProductAdmitted(actual){return nil,false}
 prefix,known:=i.sourceInverseWandPrefix(m,p);if !known{return nil,false}
 return sourceInverseWandListResult(prefix)
}
func(i *InverseFunctionsT)sourceInverseMatchedList(m *scopedSourceQuantifiedPermissionMatch,p *Program)(*sourceInverseFunctionsResult,bool){
 if m==nil{return nil,false}
 switch m.access.(type){
 case *FieldAccessPredicate:return i.sourceInverseMatchedFieldList(m,p)
 case *PredicateAccessPredicate:return i.sourceInverseMatchedPredicateList(m,p)
 case *MagicWand:return i.sourceInverseMatchedWandList(m,p)
 }
 // Actual unsupported resource diagnostic formatting remains held.
 return nil,false
}
func sourceImpureAssumeForallList(q *Forall,p *Program,state *sourceImpureAssumeState)(Exp,bool){
 return sourceImpureAssumeForall(q,p,state,InverseFunctions.sourceInverseMatchedList)
}
func sourceImpureAssumeQPsRule(a *Assume,p *Program,state *sourceImpureAssumeState)(Node,bool){
 if !sourceParsedProductAdmitted(a){return nil,false}
 // Original a.replace(a.exp,rewriteQPs(a.exp,p)) independently
 // demands each a.exp, then original stable identifier match/replace.
 original:=a.Exp()
 result,known:=sourceImpureAssumeRewriteQPs(a.Exp(),p,state,sourceImpureAssumeForallList,make(map[Exp]bool))
 if !known{return nil,false}
 strategy:=newSourceParsedSlimStrategyQualified(func(n Node)(bool,bool){return sourceParsedNodeEqual(original,n)},func(n Node)(Node,bool){
    same,known:=sourceParsedNodeEqual(original,n);if !known||!same{return nil,false}
    return result,true
 })
 return strategy.executeInnermost(a)
}
