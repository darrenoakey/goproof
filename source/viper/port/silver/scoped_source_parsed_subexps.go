// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Expression.scala36 and Expressions.scala256–258 selected source
// List subExps on same original Lazy; no second cache.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func(b *expBase)sourceParsedExpBase()*expBase{return b}
func sourceParsedExpSubExps(e Exp)(sourcewriterlist.List[Exp],bool){
 var no sourcewriterlist.List[Exp]
 if !sourceParsedProductAdmitted(e){return no,false}
 owner,ok:=e.(interface{sourceParsedExpBase()*expBase});if !ok{return no,false}
 b:=owner.sourceParsedExpBase();if b==nil||b.Self()!=e{return no,false}
 _,known:=b.subExps.GetQualified(func()([]Exp,bool){
    // Actual selected Nodes List including independent Typed suffix;
    // complete collect of only immediate Exp children, no descent.
    nodes,known:=sourceParsedMethodLabelChildren(e);if !known{return nil,false}
    result:=sourcewriterlist.Collect(nodes,func(n Node)(Exp,bool){v,ok:=n.(Exp);return v,ok})
    b.sourceParsedSubExps=result
    return result.Values(),true
 },func(v []Exp)bool{return sourceProgramListMatches(b.sourceParsedSubExps,v)})
 if !known{return no,false};return b.sourceParsedSubExps,true
}
