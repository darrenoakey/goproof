// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Assignability.scala142–167,355–363; Addressability.scala36–49;
// BaseProperty.scala70–101 and StmtTyping.scala65–83.
// Selected source PropertyResult/failure-label occurrences; legacy
// unqualified native Boolean helpers remain unchanged.
package implementation

import (
    "fmt"
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
)

func sourceAssignmentPropertyMessages(n ast.PNode,r property.ScopedSourcePropertyResult)sourceGhostMessagesVector{
    label,failed:=r.ScopedSourceErrorText()
    if failed{return sourceGhostError(n,label,true)}
    return sourceGhostEmptyMessages()
}

func(o *scopedLocalTypingOwner)sourceMutablePlaceIn(s *sourcebase.AttributeScope,e ast.PExpression)bool{
    p,_:=o.ambiguity.ResolveIn(s,e)
    var holds bool
    switch x:=p.(type){
    case *ap.GlobalVariable: holds=x.Symb.Addressable()
    case *ap.IndexedExp: holds=o.sourceMutablePlaceIn(s,x.Base)
    case *ap.FieldSelection: holds=o.sourceMutablePlaceIn(s,x.Base)
    default: holds=true
    }
    return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: got %v that is not mutable",e)},!holds).Holds()
}

func(a *scopedGoAddressability)sourceGoAddressableIn(s *sourcebase.AttributeScope,e ast.PExpression)bool{
    var holds bool
    switch x:=e.(type){
    case *ast.PNamedOperand:
        _,holds=a.entity(s,x.Id).(st.Variable)
    case *ast.PDeref:
        p,_:=a.ambiguity.ResolveIn(s,x)
        _,holds=p.(*ap.Deref)
    case *ast.PIndexedExp:
        switch a.underlying(s,a.expr(s,x.Base)).(type){
        case *st.SliceT,*st.GhostSliceT: holds=true
        case *st.ArrayT: holds=a.sourceGoAddressableIn(s,x.Base)
        }
    case *ast.PDot:
        p,_:=a.ambiguity.ResolveIn(s,x)
        switch r:=p.(type){
        case *ap.FieldSelection: holds=a.sourceGoAddressableIn(s,r.Base)
        case *ap.GlobalVariable: holds=true
        }
    }
    return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: got %v that is not addressable",e)},!holds).Holds()
}

func(o *scopedLocalTypingOwner)sourceAssignmentPlaceResultIn(s *sourcebase.AttributeScope,e ast.PExpression)property.ScopedSourcePropertyResult{
    var holds bool
    if o.sourceMutablePlaceIn(s,e){
        switch x:=e.(type){
        case *ast.PIndexedExp:
            switch b:=o.underlying.UnderlyingTypeIn(s,o.ExprTypeIn(s,x.Base)).(type){
            case *st.ArrayT,*st.SliceT,*st.GhostSliceT:
                holds=o.sourceAssignmentPlaceResultIn(s,x.Base).Holds()
            case st.PointerT:
                if _,ok:=b.Elem().(*st.ArrayT);ok{holds=o.sourceAssignmentPlaceResultIn(s,x.Base).Holds()}
            case *st.VariadicT,*st.MapT:
                holds=o.sourceAssignmentPlaceResultIn(s,x.Base).Holds()
            case *st.SequenceT,*st.MathMapT: holds=true
            }
        case *ast.PBlankIdentifier: holds=true
        default: holds=o.addressability.sourceGoAddressableIn(s,e)
        }
    }
    return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: got %v that is not assignable",e)},!holds)
}

func(o *scopedLocalTypingOwner)sourceCompoundCompatibleResultIn(s *sourcebase.AttributeScope,t st.Type,op ast.PAssOp)property.ScopedSourcePropertyResult{
    var holds bool
    if single,ok:=st.Single.Unapply(t);ok{
        switch op.(type){
        case *ast.PAddOp,*ast.PSubOp,*ast.PMulOp,*ast.PDivOp,*ast.PModOp,
            *ast.PBitAndOp,*ast.PBitOrOp,*ast.PBitXorOp,*ast.PBitClearOp,*ast.PShiftLeftOp,*ast.PShiftRightOp:
            _,holds=o.underlying.UnderlyingTypeIn(s,single).(*st.IntT)
        }
    }
    if !holds{
        if single,ok:=st.Single.Unapply(t);ok{
            if _,add:=op.(*ast.PAddOp);add{
                holds=o.underlying.UnderlyingTypeIn(s,single)==st.StringT
            }
        }
    }
    return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: type error: got %v, but expected type compatible with %v",t,op)},!holds)
}
