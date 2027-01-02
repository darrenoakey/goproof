// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// GhostType.scala23, GhostAssignability.scala263,266, Scala Seq.scala35–38,
// 853–862 and Vector.scala367–372: selected concrete tuple product
// first-list equality, retained Vector reference and ordered Boolean
// comparison. No arbitrary unmarked native slice admits a source match.
package separation

func ScopedSourceGhostEqual(a,b GhostType)bool{
    x,xok:=a.(*TupleGhostType)
    y,yok:=b.(*TupleGhostType)
    if !xok||!yok||x==nil||y==nil||x.source==nil||y.source==nil{panic(sourceGhostVectorUnavailable{})}
    xv:=x.sourceOwner().vector
    yv:=y.sourceOwner().vector
    if x==y{return true}
    if xv.identity==yv.identity{return true}
    if len(xv.values)!=len(yv.values){return false}
    for i,value:=range xv.values{
        if value!=yv.values[i]{return false}
    }
    return true
}
