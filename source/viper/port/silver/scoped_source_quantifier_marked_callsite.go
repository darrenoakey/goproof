// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Actual selected lower source Forall/Exists lazy operations for
// Gobra AssertionEncoding.scala41–59. No ordinary route replacement.
package silver

func ScopedSourceLowerQuantifierAutoTrigger(q QuantifiedExp)(QuantifiedExp,bool){
    fields,known:=scopedSourceLowerQuantifierFields(q)
    if !known{return nil,false}
    if fields.listMarked{
        // Actual selected generated nonempty trigger List: original
        // autoTrigger lazily returns self without invoking generator.
        // Empty generated input would need its independent source
        // generator receiver law; it is not inferred or retried.
        if fields.triggers==nil{return nil,false}
        switch x:=q.(type){
        case *Forall:
            result,known:=x.autoTrigger.GetQualified(func()(*Forall,bool){return x,true},func(v *Forall)bool{return v==x})
            if !known{return nil,false}
            return result,true
        case *Exists:
            result,known:=x.autoTrigger.GetQualified(func()(*Exists,bool){return x,true},func(v *Exists)bool{return v==x})
            if !known{return nil,false}
            return result,true
        default:return nil,false
        }
    }
    result,known:=scopedSourceAutoTrigger(q)
    if !known{return nil,false}
    if _,known:=scopedSourceLowerQuantifierFields(result);!known{return nil,false}
    return result,true
}
// Actual original Seq() pattern and errors.head on nonempty source
// List. The selected caller does not reconstruct this List from the
// projected native Check slice.
func ScopedSourceLowerQuantifierCheckHead(q QuantifiedExp)(*ConsistencyError,bool){
    errors,known:=sourceFullQuantifierCheck(q)
    if !known{return nil,false}
    if errors==nil{return nil,true}
    if errors.head==nil{return nil,false}
    return errors.head,true
}
