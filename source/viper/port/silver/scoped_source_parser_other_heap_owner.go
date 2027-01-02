// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1085–1101/1206 actual selected four heap constructors,
// trait deque then eager argument List then signature List.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceNewPUnfolding(k *PReserved,acc PAccAssertion,in *PReserved,e PExp,pos Pos)*PUnfolding{
    x:=NewPUnfolding(k,acc,in,e,pos)
    if !sourceBindParserOp(x,&x.POpAppMixin,k,6,acc,e){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PUnfolding args/signatures"})}
    return x
}
func sourceNewPApplying(k *PReserved,wand PExp,in *PReserved,e PExp,pos Pos)*PApplying{
    x:=NewPApplying(k,wand,in,e,pos)
    if !sourceBindParserOp(x,&x.POpAppMixin,k,7,wand,e){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PApplying args/signatures"})}
    return x
}
func sourceNewPAsserting(k *PReserved,a PExp,in *PReserved,e PExp,pos Pos)*PAsserting{
    x:=NewPAsserting(k,a,in,e,pos)
    if !sourceBindParserOp(x,&x.POpAppMixin,k,8,a,e){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAsserting args/signatures"})}
    return x
}
func sourceNewPCurPerm(k *PReserved,res *PGrouped[PResourceAccess],pos Pos)*PCurPerm{
    x:=&PCurPerm{op:k,res:res}
    x.InitPExp(x,pos)
    x.InitPOpApp()
    // Original trait deque BEFORE the first res.inner demand.
    deque:=sourceNewParserDeque[PTypeSubstitution]()
    if !sourcePNodeOwned(res){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCurPerm resource"})}
    elem:=res.Inner()
    if !sourcePNodeOwned(elem){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCurPerm argument"})}
    args:=sourcewriterlist.Literal[PExp](elem)
    signatures,known:=sourceParserOtherHeapSignatures(9)
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCurPerm signatures"})}
    x.sourceOp=&sourceParserOpOwner{self:x,mixin:&x.POpAppMixin,op:k,kind:9,args:args,signatures:signatures,deque:deque,native:x.typeSubstitutions_,heapGroup:res}
    x.signatures=signatures.Values()
    if _,known:=sourceParserOpFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCurPerm owner"})}
    return x
}
