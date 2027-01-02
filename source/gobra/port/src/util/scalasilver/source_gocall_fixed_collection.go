// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Selected fixed original Silver collection-expression case products.
// Explicit recursive child-law callbacks allow use by the independently
// admitted complete Exp domain without duplicating Trigger's narrower law.
package scalasilver

import vpr "gobra-direct/viper/silver"

// The source generated hashCode evaluates actual first-list children in
// order, then combines their admitted value hashes with the class prefix.
// No collection-family hash applies: these products contain only Exp.
func SourceGoCallFixedCollectionHash(e vpr.Exp,childHash func(vpr.Exp)(uint32,bool))(uint32,bool){
    return vpr.ScopedSourceGoCallFixedCollectionHash(e,childHash)
}

// Source same-reference, exact case class, then first-list child equality
// short-circuits. Domain admission of both inputs belongs to the owner;
// this body neither infers unknown class equality nor broadens a child law.
func SourceGoCallFixedCollectionEqual(a,b vpr.Exp,childEqual func(vpr.Exp,vpr.Exp)(bool,bool))(bool,bool){
    return vpr.ScopedSourceGoCallFixedCollectionEqual(a,b,childEqual)
}

// The non-forced Rewritable.withChildren branch compares complete mapped
// children with the actual original retained lazy List in source order.
// No pointer-only change inference; changed-but-equal children retain root.
func SourceGoCallFixedCollectionChildrenEqual(e vpr.Exp,mapped []vpr.Exp,childEqual func(vpr.Exp,vpr.Exp)(bool,bool))(bool,bool){
    _,getters,known:=vpr.ScopedSourceGoCallFixedCollectionGetters(e)
    if !known||len(getters)!=len(mapped)||childEqual==nil{return false,false}
    // Traversal already checked actual constructor correspondence.
    // withChildren itself re-reads the retained list, not its getters.
    originals:=e.Children()
    if len(originals)!=len(mapped){return false,false}
    for i,old:=range originals{
        child,ok:=old.(vpr.Exp)
        if !ok{return false,false}
        same,known:=childEqual(child,mapped[i])
        if !known||!same{return same,known}
    }
    return true,true
}
