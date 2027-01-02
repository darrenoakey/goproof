// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Actual selected InverseFunctions FieldAccessPredicate branch.
package silver
func(i *InverseFunctionsT)sourceInverseMatchedFieldList(m *scopedSourceQuantifiedPermissionMatch,p *Program)(*sourceInverseFunctionsResult,bool){
 if m==nil||m.forall==nil{return nil,false}
 // Source admission deliberately limited to actual retained List
 // declaration owner and actual marked resource, not native projection.
 // No semantic branch runs when this source occurrence is unknown.
 owner,known:=sourceLibraryQuantifierFields(m.forall)
 if !known||!owner.vars.list.Known(){return nil,false}
 actual,ok:=m.access.(*FieldAccessPredicate)
 if !ok||actual==nil||!ScopedSourceAccessPermissionMarked(actual){return nil,false}
 if _,known:=ScopedSourceAccessPermissionOption(actual);!known{return nil,false}
 prefix,known:=i.sourceInverseFieldPrefix(m);if !known{return nil,false}
 return sourceInverseFieldLibraryListResult(prefix)
}
