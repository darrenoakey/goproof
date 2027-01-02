// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Selected actual inverse Map.empty applications in original Ast.replace.
package silver
func sourceInverseEmptyMapAppKnown(x *DomainFuncApp)bool{
 return scopedSourceDomainAppMapNKnown(x)&&x.sourceDomainAppMapN.types.owner.source.Len()==0
}
func sourceInverseMap0AppTransform(x *DomainFuncApp,next func(Node)(Node,bool),nextExp func(Exp)(Exp,bool),equal func(Exp,Exp)(bool,bool))(*DomainFuncApp,bool){
 if !sourceInverseEmptyMapAppKnown(x){return nil,false}
 o:=x.sourceDomainAppMapN
 children:=x.Children();if len(children)!=3{return nil,false}
 name,ok:=children[0].(string);if !ok||name!=o.name||!sourceDomainMetadataSlot(children[1],x.args,o.args)||!sourcePermissionMap1Slot(children[2],x.typVarMap){return nil,false}
 args,known:=sourceLibrarySeqMap(o.args,nextExp);if !known{return nil,false}
 types,known:=sourcePermissionMapNRewrite(o.types,next);if !known{return nil,false}
 // Complete both maps before the original repeated lazy slot compare.
 c:=x.Children();if len(c)!=3{return nil,false}
 current,ok:=c[0].(string);if !ok{return nil,false}
 nameSame,known:=SourceCauseStringEqual(current,name);if !known{return nil,false}
 if nameSame{
    if !sourceDomainMetadataSlot(c[1],x.args,o.args){return nil,false}
    argsSame,known:=sourceDomainAppSeqEqual(o.args,args,equal);if !known{return nil,false}
    if argsSame{
        if !sourcePermissionMap1Slot(c[2],x.typVarMap){return nil,false}
        typesSame,known:=sourcePermissionMapNEqual(o.types,types);if !known{return nil,false}
        if typesSame{return x,true}
    }
 }
 // Actual primary mirror lookup then original special DomainFuncApp
 // second-list metadata, type and domainName retained.
 _=RewritableObj.primaryConstructors(x)
 return scopedSourceNewDomainAppMapN(name,args,types,x.Pos(),x.Info(),x.Typ(),x.DomainName(),x.ErrT())
}
