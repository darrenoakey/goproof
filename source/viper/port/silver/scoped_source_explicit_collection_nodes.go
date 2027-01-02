// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Nodes.scala selected source Explicit collection List and independent Typed suffix.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceExplicitCollectionMarked(x Exp)bool{
    switch v:=x.(type){
    case *ExplicitSeq:return v!=nil&&v.sourceExplicitCollection!=nil
    case *ExplicitSet:return v!=nil&&v.sourceExplicitCollection!=nil
    case *ExplicitMultiset:return v!=nil&&v.sourceExplicitCollection!=nil
    case *ExplicitMap:return v!=nil&&v.sourceExplicitCollection!=nil
    }
    return false
}
func sourceExplicitCollectionNodes(x Exp)(sourcewriterlist.List[Node],bool){
    var no sourcewriterlist.List[Node]
    o,known:=sourceExplicitCollectionFields(x);if !known{return no,false}
    base,known:=sourcewriterlist.CovariantView[Exp,Node](o.elems);if !known{return no,false}
    typ:=x.Typ()
    if !sourcePureFunctionNodeOwned(typ){return no,false}
    return sourcewriterlist.Concat(base,sourcewriterlist.Literal[Node](typ)),true
}
func sourceExplicitCollectionWithMeta(x Exp,second []any)(Exp,bool){
    o,known:=sourceExplicitCollectionFields(x);if !known||len(second)!=3{return nil,false}
    var raw []Exp
    switch v:=x.(type){
    case *ExplicitSeq:raw=v.elems
    case *ExplicitSet:raw=v.elems
    case *ExplicitMultiset:raw=v.elems
    case *ExplicitMap:raw=v.elems
    default:return nil,false
    }
    c:=x.Children();if len(c)!=1||!sourceProgramMetadataSlot(c[0],raw,o.elems){return nil,false}
    pos,ok:=second[0].(Position);if !ok{return nil,false}
    info,ok:=second[1].(Info);if !ok{return nil,false}
    trafo,ok:=second[2].(ErrorTrafo);if !ok{return nil,false}
    return sourceExplicitCollectionRecreate(x,o.elems,pos,info,trafo)
}
func sourceExplicitCollectionRecreate(x Exp,elems sourcewriterlist.List[Exp],p Position,i Info,t ErrorTrafo)(Exp,bool){
    switch x.(type){
    case *ExplicitSeq:return sourceNewExplicitSeqList(elems,p,i,t)
    case *ExplicitSet:return sourceNewExplicitSetList(elems,p,i,t)
    case *ExplicitMultiset:return sourceNewExplicitMultisetList(elems,p,i,t)
    case *ExplicitMap:return sourceNewExplicitMapList(elems,p,i,t)
    }
    return nil,false
}
