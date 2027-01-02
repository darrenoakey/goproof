// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Gobra ControlEncoding.scala34–38 and Names.scala18;
// Silver Statement.scala185, actual return Label invariant Vector.empty.
package silver

// The return label is a distinct producer from the ordinary control
// label (Seq.empty => Nil). Retain the existing canonical source
// Vector0 and actual new Label constructor occurrence.
type sourceMethodReturnLabelUnavailable struct{}
func(sourceMethodReturnLabelUnavailable)Error()string{return "actual source MethodBodySeqn return label unavailable"}
func ScopedSourceNewMethodReturnLabel(name string,pos Position,info Info,trafo ErrorTrafo)*Label{
    if name!="returnLabel"{panic(sourceMethodReturnLabelUnavailable{})}
    stmt:=NewLabel(name,nil,pos,info,trafo)
    stmt.sourceMethodReturnLabel=stmt
    stmt.sourceMethodReturnInvs=scopedSourceOutlineVector0
    return stmt
}
func ScopedSourceMethodReturnLabelBound(stmt *Label)bool{
    return stmt!=nil&&stmt.Self()==stmt&&stmt.sourceMethodReturnLabel==stmt&&stmt.sourceMethodReturnInvs==scopedSourceOutlineVector0&&
        stmt.sourceControlLabel==nil&&stmt.sourceParsedLabel==nil&&stmt.name=="returnLabel"&&stmt.invs==nil
}
