// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original ParseAst.scala803–824 selected generic same-name actual
// eager typeArguments and receiver-specific withTypeArguments.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceParserGenericClass(t PType)(PGenericType,bool){
    if d,ok:=t.(*PDomainType);ok{if !sourceParserSubLeafKnown(d){return nil,false};return d,true}
    return sourceParserCollectionClass(t)
}
func sourceParserGenericArgs(t PGenericType)(sourcewriterlist.List[PType],bool){
    if d,ok:=t.(*PDomainType);ok{return sourceParsedDomainTypeEager(d,false)}
    o,k:=sourceParserCollectionFields(t);if !k{return sourcewriterlist.List[PType]{},false}
    return o.args,true
}
func sourceParserGenericWithArgs(t PGenericType,args sourcewriterlist.List[PType])(PGenericType,bool){
    if d,ok:=t.(*PDomainType);ok{return sourceParserDomainWithArgs(d,args)}
    return sourceParserCollectionWithArgs(t,args)
}
