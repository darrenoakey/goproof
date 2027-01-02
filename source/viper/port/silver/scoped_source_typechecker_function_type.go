// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala450–452 actual selected PFunctionType type check.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceTypeCheckerCheckFunctionType(x *TypeChecker,t *PFunctionType)bool{
    o,k:=sourceParsedFunctionTypeFields(t);if !k{return false}
    // Original argTypes map check (not foreach) actually builds
    // the complete source List[Unit] before independent result.
    _,k=sourcewriterlist.MapQualified(o.args,func(a PType)(struct{},bool){
        return struct{}{},sourceTypeCheckerCheckType(x,a)
    })
    return k&&sourceTypeCheckerCheckType(x,o.result)
}
