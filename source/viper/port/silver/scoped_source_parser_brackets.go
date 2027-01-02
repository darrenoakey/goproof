// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala622 actual PExp bracket var Option; FastParser443
// source atomParen actual Some(g) setter before repeated inner getter.
package silver
import "gobra-direct/viper/deps/sourceoption"
type sourceParserBracketsOwner struct{
    self PExp
    base *PExpBase
    value sourceoption.Option[*PGrouped[PExp]]
    invalid bool
}
func sourceInitParserBrackets(b *PExpBase,self any){
    if x,ok:=self.(PExp);ok{
        b.sourceBrackets=&sourceParserBracketsOwner{self:x,base:b,value:sourceoption.None[*PGrouped[PExp]]()}
    }
}
func sourceParserBracketsFields(x PExp)(*sourceParserBracketsOwner,bool){
    b,known:=sourceLiteralBase(x);if !known||b.sourceBrackets==nil{return nil,false}
    o:=b.sourceBrackets
    if o.self!=x||o.base!=b||o.invalid||!sourcePDelimitedOptionMatches(b.brackets,o.value){return nil,false}
    if o.value.IsDefined(){
        g:=o.value.Get()
        if !sourcePNodeOwned(g)||g.Inner()!=x{return nil,false}
    }
    return o,true
}
func sourceParserSetBrackets(x PExp,v sourceoption.Option[*PGrouped[PExp]])bool{
    o,known:=sourceParserBracketsFields(x);if !known||!v.Known(){return false}
    if v.IsDefined(){
        g:=v.Get()
        if !sourcePNodeOwned(g)||g.Inner()!=x{return false}
    }
    o.value=v
    o.base.brackets=sourcePDelimitedProjection(v)
    return true
}
