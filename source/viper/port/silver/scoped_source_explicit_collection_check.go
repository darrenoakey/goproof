// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Expression.scala explicit collection selected checks.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
func sourceExplicitCollectionCheck(x Exp,lazy *rt.Lazy[[]*ConsistencyError])[]*ConsistencyError{
    o,known:=sourceExplicitCollectionFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual explicit collection check owner"})}
    value,known:=lazy.GetQualified(func()([]*ConsistencyError,bool){
        out:=sourcewriterlist.Nil[*ConsistencyError]()
        fail:=func(msg string,p Position){out=sourcewriterlist.Concat(out,sourcewriterlist.Literal(NewConsistencyError(msg,p)))}
        // Actual source owner requires nonempty; original first region Nil.
        if m,ok:=x.(*ExplicitMap);ok{
            n:=o.elems.Len()
            pairs,k:=sourceExplicitMapPairs(m);if !k{return nil,false}
            if n!=pairs.Len(){fail("All elements of a map must be key-value pairs.",m.Pos())}
            // Original tail on an empty pairs List throws; technical.
            for _,key:=range []bool{true,false}{
                pairs,k=sourceExplicitMapPairs(m);if !k||pairs.IsEmpty(){return nil,false}
                valid:=true
                same:=sourcewriterlist.Forall(sourcewriterlist.DropOne(pairs),func(e *Maplet)bool{
                    var lhs Type
                    if key{lhs=e.Key().Typ()}else{lhs=e.Value().Typ()}
                    h,k:=sourceExplicitMapPairs(m);if !k||h.IsEmpty(){valid=false;return false}
                    head:=sourcewriterlist.Head(h)
                    var rhs Type
                    if key{rhs=head.Key().Typ()}else{rhs=head.Value().Typ()}
                    eq,k:=SourceTypeEqual(lhs,rhs);if !k{valid=false;return false};return eq
                })
                if !valid{return nil,false}
                if !same{
                    h,k:=sourceExplicitMapPairs(m);if !k||h.IsEmpty(){return nil,false};head:=sourcewriterlist.Head(h)
                    if key{fail("All keys within the map must have same type.",head.Key().Pos())}else{fail("All values within the map must have same type.",head.Value().Pos())}
                }
            }
        }else{
            valid:=true
            same:=sourcewriterlist.Forall(sourcewriterlist.DropOne(o.elems),func(e Exp)bool{
                lhs:=e.Typ();rhs:=sourcewriterlist.Head(o.elems).Typ()
                eq,k:=SourceTypeEqual(lhs,rhs);if !k{valid=false;return false};return eq
            })
            if !valid{return nil,false}
            if !same{
                msg:=""
                switch x.(type){
                case *ExplicitSeq:msg="All elements of sequence must have same type."
                case *ExplicitSet:msg="All elements of set must have same type."
                case *ExplicitMultiset:msg="All elements of multiset must have same type."
                default:return nil,false
                }
                fail(msg,sourcewriterlist.Head(o.elems).Pos())
            }
        }
        // Existing inner Consistency native result remains explicit projection.
        out=sourcewriterlist.Concat(out,sourcewriterlist.FlatMapProjected(o.elems,Consistency.CheckPure))
        o.check=out
        return out.Values(),true
    },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.check,v)})
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual explicit collection check cache"})}
    return value
}
