// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Gobra ControlEncoding.scala85–87,98–105; Silver Statement.scala185–189.
// Scala 2.13.18 immutable Seq delegates to List; List.empty is Nil.
// Actual direct selected producer only, not arbitrary native Label/invs.
package silver

// Actual source Label(name, Seq.empty)(pos,info,errT). A nil native
// projection is not a proof of Scala Nil in the ordinary constructor;
// only this explicit constructor site records canonical source Nil.
func ScopedSourceNewControlLabel(name string,pos Position,info Info,trafo ErrorTrafo)*Label{
    stmt:=NewLabel(name,nil,pos,info,trafo)
    stmt.sourceControlLabel=stmt
    return stmt
}

// Exact source occurrence, not equality or recursive Label/label-set law.
// Nil is retained by this source constructor, and the value's own witness
// rejects a copied projection before any child demand.
func ScopedSourceControlLabelBound(stmt *Label)bool{
    return stmt!=nil&&stmt.Self()==stmt&&stmt.sourceControlLabel==stmt&&stmt.sourceParsedLabel==nil&&stmt.invs==nil
}
