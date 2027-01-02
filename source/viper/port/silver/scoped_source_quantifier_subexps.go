// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Expression.scala36, Expressions.scala256–258 and actual quantified
// Nodes source Vector: one original subExps lazy, not a second cache.
package silver
import "gobra-direct/viper/deps/sourcewritervec"
func(b *quantifiedExpBase)SubExps()[]Exp{
    q,ok:=b.Self().(QuantifiedExp)
    if ok&&scopedSourceLowerQuantifierMarked(q){
        source,known:=ScopedSourceQuantifiedSubExps(q)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source quantifier subExps"})}
        return source.Values()
    }
    return b.expBase.SubExps()
}
func ScopedSourceQuantifiedSubExps(q QuantifiedExp)(sourcewritervec.SourceWriterEffectVector[Exp],bool){
    var no sourcewritervec.SourceWriterEffectVector[Exp]
    if _,known:=sourceQuantifiedProductFields(q);!known{return no,false}
    var b *quantifiedExpBase
    switch x:=q.(type){case *Forall:b=&x.quantifiedExpBase;case *Exists:b=&x.quantifiedExpBase;default:return no,false}
    _,known:=b.expBase.subExps.GetQualified(func()([]Exp,bool){
        nodes,known:=ScopedSourceLowerQuantifierSubnodes(q);if !known{return nil,false}
        var exps []Exp
        // Actual subnodes.collect, all callback type matches before
        // result builder publication; no descent into Trigger.
        for i:=0;i<nodes.Len();i++{if e,match:=nodes.At(i).(Exp);match{exps=append(exps,e)}}
        source,known:=sourcewritervec.BuildFrom(nodes,exps);if !known{return nil,false}
        b.sourceQuantifierSubExps=source
        return source.Values(),true
    },func(native []Exp)bool{
        source:=b.sourceQuantifierSubExps
        if !source.Known()||source.Len()!=len(native){return false}
        for i,e:=range native{if source.At(i)!=e{return false}}
        return true
    })
    if !known{return no,false}
    return b.sourceQuantifierSubExps,true
}
