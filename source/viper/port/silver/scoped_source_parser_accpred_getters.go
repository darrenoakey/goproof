// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1215–1230 actual PAccPred def permExp and perm.
// Eager source args constructor must not reuse later default demands.
package silver
import "gobra-direct/viper/deps/sourceoption"
func sourceParserAccPredPermExp(x *PAccPred)(sourceoption.Option[PExp],bool){
    no:=sourceoption.None[PExp]()
    if !sourcePNodeOwned(x)||!sourcePNodeOwned(x.amount){return no,false}
    o,known:=sourceMaybePairFields(x.amount.Inner());if !known{return no,false}
    // Actual amount.inner.second.map(_._2), fresh Some or None.
    if o.second.IsEmpty(){return no,true}
    p:=o.second.Get();if p==nil||!sourcePNodeOwned(p.value){return no,false}
    return sourceoption.Some(p.value),true
}
func sourceParserAccPredPerm(x *PAccPred)(PExp,bool){
    option,known:=sourceParserAccPredPermExp(x);if !known{return nil,false}
    if option.IsDefined(){return option.Get(),true}
    // Original default thunk invoked only on None, fresh literal
    // with actual source singleton identity substitution list.
    p:=PFullPermObj.Implied()
    if _,known:=sourceLiteralSubstitutions(p);!known{return nil,false}
    return p,true
}
