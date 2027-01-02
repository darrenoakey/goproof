// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Translator.scala655–680 actual selected lookup/update/size
// pattern captures and collection type match before translated arguments.
package silver
func sourceTranslateCollectionAccess(e POpApp,goExp func(PExp)Exp,meta func(func(Position,Info,ErrorTrafo)Exp)Exp)(Exp,bool){
 if _,k:=sourceParserOpFields(e);!k{return nil,false}
 selected:=func(base PExp)(PGenericType,bool){
    actual:=base.Typ()
    c,ok:=actual.(PGenericType);if !ok{return nil,false}
    _,k:=sourceParserCollectionFields(c);return c,k
 }
 switch x:=e.(type){
 case *PLookup:
    // Original extractor captures base/index before base.typ match.
    base,index:=x.Base(),x.Idx()
    t,k:=selected(base);if !k{return nil,false}
    switch t.(type){
    case *PSeqType:
       a,b:=goExp(base),goExp(index)
       return meta(func(p Position,i Info,r ErrorTrafo)Exp{return NewSeqIndex(a,b,p,i,r)}),true
    case *PMapType:
       a,b:=goExp(base),goExp(index)
       return meta(func(p Position,i Info,r ErrorTrafo)Exp{return NewMapLookup(a,b,p,i,r)}),true
    }
 case *PUpdate:
    base,key,value:=x.Base(),x.Key(),x.Value()
    t,k:=selected(base);if !k{return nil,false}
    switch t.(type){
    case *PSeqType:
       a,b,c:=goExp(base),goExp(key),goExp(value)
       return meta(func(p Position,i Info,r ErrorTrafo)Exp{return NewSeqUpdate(a,b,c,p,i,r)}),true
    case *PMapType:
       a,b,c:=goExp(base),goExp(key),goExp(value)
       return meta(func(p Position,i Info,r ErrorTrafo)Exp{return NewMapUpdate(a,b,c,p,i,r)}),true
    }
 case *PSize:
    base:=x.Seq()
    t,k:=selected(base);if !k{return nil,false}
    switch t.(type){
    case *PSeqType:
       a:=goExp(base);return meta(func(p Position,i Info,r ErrorTrafo)Exp{return NewSeqLength(a,p,i,r)}),true
    case *PMapType:
       a:=goExp(base);return meta(func(p Position,i Info,r ErrorTrafo)Exp{return NewMapCardinality(a,p,i,r)}),true
    case *PSetType,*PMultisetType:
       a:=goExp(base);return meta(func(p Position,i Info,r ErrorTrafo)Exp{return NewAnySetCardinality(a,p,i,r)}),true
    }
 }
 return nil,false
}
