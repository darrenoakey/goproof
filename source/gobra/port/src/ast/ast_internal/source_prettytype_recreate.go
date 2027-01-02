// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra Program.scala:1374–1666, PrettyType.toString lazy val.
// Actual constructor after a changed native Type product projection.
package internal

import "reflect"

// A fresh primary constructor owns its new PrettyType cache and any
// subclass derived cells. Existing native traversal selection,
// collection occurrence and shared Scala monitor semantics remain
// separate prerequisites. VoidT and SortT have no changed product fields.
func recreateSourceChangedPrettyType(old Type,v reflect.Value)(Type,bool){
    switch old.(type){
    case *BoolT:x:=v.Interface().(BoolT);return NewBoolT(x.Addressability),true
    case *IntT:x:=v.Interface().(IntT);return NewIntT(x.Addressability,x.Kind),true
    case *Float32T:x:=v.Interface().(Float32T);return NewFloat32T(x.Addressability),true
    case *Float64T:x:=v.Interface().(Float64T);return NewFloat64T(x.Addressability),true
    case *StringT:x:=v.Interface().(StringT);return NewStringT(x.Addressability),true
    case *FunctionT:
        x:=v.Interface().(FunctionT)
        before:=old.(*FunctionT)
        if before.sourceTypeVectors!=nil{
            args,res,known:=before.ScopedSourceFunctionTypeVectors()
            if !known||!sourceInternalTypeVectorBound(args,x.Args)||!sourceInternalTypeVectorBound(res,x.Res){panic(sourceDesugarResultVectorUnavailable{})}
            return NewSourceFunctionT(args,res,x.Addressability),true
        }
        return NewFunctionT(x.Args,x.Res,x.Addressability),true
    case *PermissionT:x:=v.Interface().(PermissionT);return NewPermissionT(x.Addressability),true
    case *ArrayT:x:=v.Interface().(ArrayT);return NewArrayT(x.Length,x.Elems,x.Addressability),true
    case *SliceT:x:=v.Interface().(SliceT);return NewSliceT(x.Elems,x.Addressability),true
    case *MapT:x:=v.Interface().(MapT);return NewMapT(x.Keys,x.Values,x.Addressability),true
    case *SequenceT:x:=v.Interface().(SequenceT);return NewSequenceT(x.T,x.Addressability),true
    case *SetT:x:=v.Interface().(SetT);return NewSetT(x.T,x.Addressability),true
    case *MultisetT:x:=v.Interface().(MultisetT);return NewMultisetT(x.T,x.Addressability),true
    case *MathMapT:x:=v.Interface().(MathMapT);return NewMathMapT(x.Keys,x.Values,x.Addressability),true
    case *OptionT:x:=v.Interface().(OptionT);return NewOptionT(x.T,x.Addressability),true
    case *DefinedT:x:=v.Interface().(DefinedT);return NewDefinedT(x.Name,x.Addressability),true
    case *PointerT:x:=v.Interface().(PointerT);return NewPointerT(x.T,x.Addressability),true
    case *TupleT:
        x:=v.Interface().(TupleT)
        before:=old.(*TupleT)
        if before.sourceTypeVector!=nil{
            original,known:=before.ScopedSourceTypeVector()
            if !known||!sourceInternalTypeVectorBound(original,x.Ts){panic(sourceDesugarResultVectorUnavailable{})}
            return NewSourceTupleT(original,x.Addressability),true
        }
        return NewTupleT(x.Ts,x.Addressability),true
    case *PredT:
        x:=v.Interface().(PredT)
        before:=old.(*PredT)
        if before.sourceTypeVector!=nil{
            original,known:=before.ScopedSourceTypeVector()
            if !known||!sourceInternalTypeVectorBound(original,x.Args){panic(sourceDesugarResultVectorUnavailable{})}
            return NewSourcePredT(original,x.Addressability),true
        }
        return NewPredT(x.Args,x.Addressability),true
    case *StructT:x:=v.Interface().(StructT);return NewStructT(x.Fields,x.Ghost,x.Addressability),true
    case *InterfaceT:x:=v.Interface().(InterfaceT);return NewInterfaceT(x.Name,x.Addressability),true
    case *DomainT:x:=v.Interface().(DomainT);return NewDomainT(x.Name,x.Addressability),true
    case *AdtT:x:=v.Interface().(AdtT);return NewAdtT(x.Name,x.DefinedName,x.Addressability),true
    case *AdtClauseT:
        x:=v.Interface().(AdtClauseT)
        before:=old.(*AdtClauseT)
        if before.sourceFields!=nil{
            source,known:=before.SourceAdtClauseFields()
            if !known||!source.matchesFields(x.Fields){panic(sourceStructFieldsVectorUnavailable{})}
            return NewSourceAdtClauseT(x.Name,x.AdtT,source,x.Addressability),true
        }
        return NewAdtClauseT(x.Name,x.AdtT,x.Fields,x.Addressability),true
    case *ChannelT:x:=v.Interface().(ChannelT);return NewChannelT(x.Elem,x.Addressability),true
    default:return nil,false
    }
}
