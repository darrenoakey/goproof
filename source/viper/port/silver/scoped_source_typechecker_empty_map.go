// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala754–758 actual empty Map case guard and separate
// repeated component checks; preserve original left-first short circuit.
package silver
func sourceTypeCheckerEmptyMapSpecial(x *TypeChecker,m *PEmptyMap)bool{
    valid,keyKnown:=sourceParserSubLeafValid(m.PKeyType());if !keyKnown{return false}
    bad:=!valid
    if !bad{
        value,known:=sourceParserSubLeafValid(m.PValueType());if !known{return false}
        bad=!value
    }
    if !bad{return true}
    key,known:=sourceParserSubLeafValid(m.PKeyType());if !known{return false}
    if !key&&!sourceTypeCheckerCheckType(x,m.PKeyType()){return false}
    value,known:=sourceParserSubLeafValid(m.PValueType());if !known{return false}
    if !value&&!sourceTypeCheckerCheckType(x,m.PValueType()){return false}
    return true
}
