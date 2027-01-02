// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// StmtTyping.scala compound assignment; Assignability.scala local properties.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
)

// scopedCompoundAssignmentLocalIn handles both PAssignmentWithOp branches.
// Actual child validity must be checked by the one outer statement attribute.
func (o *scopedLocalTypingOwner) scopedCompoundAssignmentLocalIn(s *sourcebase.AttributeScope, n ast.PActualStatement) ([]sourcebase.Message, bool) {
	x, ok := n.(*ast.PAssignmentWithOp)
	if !ok {
		return nil, false
	}
	mayInit := o.mayInit.MayInitIn(s, x)
	out := scopedAppendMessages(o.typeSafety.isExpr.OutIn(s, x.Right), o.typeSafety.isExpr.OutIn(s, x.Left))
    out = scopedAppendMessages(out,sourceAssignmentPropertyMessages(x,o.sourceAssignmentPlaceResultIn(s,x.Left)).values())
    left:=o.ExprTypeIn(s,x.Left)
    compatible:=o.sourceCompoundCompatibleResultIn(s,left,x.Op)
    out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(x,compatible).values())
    right:=o.ExprTypeIn(s,x.Right)
    var target st.Type
    switch x.Op.(type){
    case *ast.PShiftLeftOp,*ast.PShiftRightOp:
        target=o.expressions.untypedIntConst
    default:
        target=o.ExprTypeIn(s,x.Left)
    }
    result:=o.assignability.SourceAssignableResultIn(s,right,target,mayInit)
    return scopedAppendMessages(out,sourceAssignmentPropertyMessages(x,result).values()),true
}

func (o *scopedLocalTypingOwner) scopedCompoundCompatibleIn(s *sourcebase.AttributeScope, typ st.Type, op ast.PAssOp) bool {
	single, ok := st.Single.Unapply(typ)
	if !ok {
		return false
	}
	switch op.(type) {
	case *ast.PAddOp, *ast.PSubOp, *ast.PMulOp, *ast.PDivOp, *ast.PModOp,
		*ast.PBitAndOp, *ast.PBitOrOp, *ast.PBitXorOp, *ast.PBitClearOp, *ast.PShiftLeftOp, *ast.PShiftRightOp:
		under := o.underlying.UnderlyingTypeIn(s, single)
		if _, integer := under.(*st.IntT); integer {
			return true
		}
		_, add := op.(*ast.PAddOp)
		return add && under == st.StringT
	default:
		return false
	}
}

func (o *scopedLocalTypingOwner) scopedAssignmentPlaceIn(s *sourcebase.AttributeScope, e ast.PExpression) bool {
	if !o.scopedMutablePlaceIn(s, e) {
		return false
	}
	switch x := e.(type) {
	case *ast.PIndexedExp:
		switch base := o.underlying.UnderlyingTypeIn(s, o.ExprTypeIn(s, x.Base)).(type) {
		case *st.ArrayT, *st.SliceT, *st.GhostSliceT, *st.VariadicT, *st.MapT:
			return o.scopedAssignmentPlaceIn(s, x.Base)
		case st.PointerT:
			_, array := base.Elem().(*st.ArrayT)
			return array && o.scopedAssignmentPlaceIn(s, x.Base)
		case *st.SequenceT, *st.MathMapT:
			return true
		default:
			return false
		}
	case *ast.PBlankIdentifier:
		return true
	default:
		return o.addressability.GoAddressableIn(s, e)
	}
}

func (o *scopedLocalTypingOwner) scopedMutablePlaceIn(s *sourcebase.AttributeScope, e ast.PExpression) bool {
	resolved, _ := o.ambiguity.ResolveIn(s, e)
	switch x := resolved.(type) {
	case *ap.GlobalVariable:
		return x.Symb.Addressable()
	case *ap.IndexedExp:
		return o.scopedMutablePlaceIn(s, x.Base)
	case *ap.FieldSelection:
		return o.scopedMutablePlaceIn(s, x.Base)
	default:
		return true
	}
}
