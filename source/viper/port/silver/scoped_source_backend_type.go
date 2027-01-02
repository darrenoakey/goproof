// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Type.scala203 BackendType(name,interpretations) source map.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue")
type sourceBackendTypeOwner struct{
    self *BackendType
    name string
    interpretations *sourceInterpretationMap
}
func sourceNewBackendType(name string,m *sourceInterpretationMap)(*BackendType,bool){
    if !sourceInterpretationMapKnown(m){return nil,false}
    x:=NewBackendType(name,m.native)
    x.sourceBackendType=&sourceBackendTypeOwner{x,name,m}
    return x,sourceBackendTypeKnown(x)
}
func sourceBackendTypeMarked(x *BackendType)bool{return x!=nil&&x.sourceBackendType!=nil}
func sourceBackendTypeKnown(x *BackendType)bool{
    if !sourceBackendTypeMarked(x)||x.Self()!=x{return false}
    o:=x.sourceBackendType
    return o.self==x&&o.name==x.viperName&&sourceInterpretationMapKnown(o.interpretations)&&o.interpretations.native==x.interpretations
}
func sourceBackendTypeEqual(a,b *BackendType)(bool,bool){
    if !sourceBackendTypeKnown(a)||!sourceBackendTypeKnown(b){return false,false}
    if a==b{return true,true}
    x,y:=a.sourceBackendType,b.sourceBackendType
    same,k:=SourceCauseStringEqual(x.name,y.name);if !k||!same{return same,k}
    return sourceInterpretationMapEqual(x.interpretations,y.interpretations)
}
func sourceInterpretationMapHash(m *sourceInterpretationMap)(uint32,bool){
    if !sourceInterpretationMapKnown(m){return 0,false}
    var tuples []uint32
    if !scalachamp.SourceMapEachForHash(m.source,func(k uint32,value string)bool{
        v,known:=scalavalue.ScalaUTF16StringHash(value);if !known{return false}
        h,known:=scalavalue.ScalaCaseClassValueHash("Tuple2",k,v);if !known{return false}
        tuples=append(tuples,h);return true
    }){return 0,false}
    return scalavalue.ScalaMapValueHash(tuples),true
}
func sourceBackendTypeHash(x *BackendType)(uint32,bool){
    if !sourceBackendTypeKnown(x){return 0,false}
    o:=x.sourceBackendType
    name,k:=scalavalue.ScalaUTF16StringHash(o.name);if !k{return 0,false}
    hash,k:=sourceInterpretationMapHash(o.interpretations);if !k{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("BackendType",name,hash)
}
