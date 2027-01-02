// Source: property/Addressability.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// MPL-2.0; Copyright (c) 2011-2020 ETH Zurich.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
)

// Property.createBinaryProperty adds diagnostics, not memoized evaluation.
// These callers use the Boolean apply path, not Property.Errors.
type scopedGoAddressability struct {
	entity sourcebase.ScopedEval[ast.PIdnNode,st.Entity]
	ambiguity *scopedAmbiguity
	expr sourcebase.ScopedEval[ast.PExpression,st.Type]
	underlying sourcebase.ScopedEval[st.Type,st.Type]
}
func scopedEffAddressable(s *sourcebase.AttributeScope,n ast.PExpression, base sourcebase.ScopedEval[ast.PExpression,bool]) bool {
	if _,ok:=n.(*ast.PCompositeLit); ok { return true }
	return base(s,n)
}
func (a *scopedGoAddressability) GoEffIn(s *sourcebase.AttributeScope,n ast.PExpression) bool {
	return scopedEffAddressable(s,n,a.GoAddressableIn)
}
func (a *scopedGoAddressability) GoAddressableIn(s *sourcebase.AttributeScope,n ast.PExpression) bool {
	switch x:=n.(type) {
	case *ast.PNamedOperand:
		_,ok:=a.entity(s,x.Id).(st.Variable)
		return ok
	case *ast.PDeref:
		p,_:=a.ambiguity.ResolveIn(s,x)
		_,ok:=p.(*ap.Deref)
		return ok
	case *ast.PIndexedExp:
		switch a.underlying(s,a.expr(s,x.Base)).(type) {
		case *st.SliceT,*st.GhostSliceT: return true
		case *st.ArrayT: return a.GoAddressableIn(s,x.Base)
		default: return false
		}
	case *ast.PDot:
		p,_:=a.ambiguity.ResolveIn(s,x)
		switch r:=p.(type) {
		case *ap.FieldSelection: return a.GoAddressableIn(s,r.Base)
		case *ap.GlobalVariable: return true
		}
	}
	return false
}
