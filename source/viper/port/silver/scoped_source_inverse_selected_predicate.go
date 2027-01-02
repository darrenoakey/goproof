// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Actual selected InverseFunctions predicate List occurrence callback.
package silver
func(i *InverseFunctionsT)sourceInverseMatchedPredicateList(m *scopedSourceQuantifiedPermissionMatch,p *Program)(*sourceInverseFunctionsResult,bool){
 if m==nil||m.forall==nil{return nil,false}
 owner,known:=sourceLibraryQuantifierFields(m.forall)
 if !known||!owner.vars.list.Known(){return nil,false}
 actual,ok:=m.access.(*PredicateAccessPredicate)
 if !ok||actual==nil||!ScopedSourceAccessPermissionMarked(actual){return nil,false}
 if _,known:=ScopedSourceAccessPermissionOption(actual);!known{return nil,false}
 prefix,known:=i.sourceInversePredicatePrefix(m,p);if !known{return nil,false}
 return sourceInversePredicateListResult(prefix)
}
