// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06 Type.scala.
// Closed actual concrete source product/case-object class discriminator.
package base

import "reflect"

// Source arithmetic's compact Set only needs known distinct class proof
// and, for actual case objects, the canonical class equality. No arbitrary
// Type implementors, derived fields, formatting or structural reflection.
func ScopedSourceArithmeticTypeClass(t Type)(reflect.Type,bool,bool){
    singleton:=false
    switch t.(type){
    case *unknownType,*voidType,*nilType,*booleanType,*stringType,*sortType,
      *unboundedFloatT,*float32T,*float64T,*assertionT,*permissionT:
        singleton=true
    case *IntT,*ArrayT,*SliceT,*VariadicT,*OptionT,*MapT,
      *ActualPointerT,*GhostPointerT,*ChannelT,*GhostSliceT,*SequenceT,
      *SetT,*MultisetT,*MathMapT,*FunctionT,*PredT,*InternalTupleT,
      *InternalSingleMulti,*DeclaredT,*DomainT,*AdtT,*AdtClauseT,
      *StructT,*InterfaceT,*AbstractType,*ImportT:
    default:return nil,false,false
    }
    // Only the exact concrete pointer families above; reject typed nil.
    if reflect.ValueOf(t).IsNil(){return nil,false,false}
    return reflect.TypeOf(t),singleton,true
}
