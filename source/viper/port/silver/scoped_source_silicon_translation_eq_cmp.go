// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silver
func ScopedSourceSiliconEqCmpFields(x *EqCmp)(Exp,Exp,bool){
    if x==nil||!sourcePermissionNodeProductAdmitted(x){return nil,nil,false}
    left,right:=x.Left(),x.Right()
    return left,right,sourcePureFunctionNodeOwned(left)&&sourcePureFunctionNodeOwned(right)
}

// Technical qualification only; original extractor/accessor occurrence
// is independently performed by the actual evaluator after its logs.
func ScopedSourceSiliconLocalEqCmpKnown(x *EqCmp)bool{
 if x==nil||!sourcePermissionNodeProductAdmitted(x){return false}
 l,lk:=x.left.(*LocalVar);r,rk:=x.right.(*LocalVar)
 return lk&&rk&&SourceLocalVarAdmitted(l)&&SourceLocalVarAdmitted(r)
}

// Selected Main equality operands are actual retained ordinary locals
// or the marked Function Result. Technical check only (without getters).
func ScopedSourceSiliconFunctionEqCmpKnown(x *EqCmp)bool{
 if x==nil||!sourcePermissionNodeProductAdmitted(x){return false}
 known:=func(e Exp)bool{switch v:=e.(type){case *LocalVar:return SourceLocalVarAdmitted(v);case *Result:return ScopedSourceFunctionResultKnown(v)};return false}
 return known(x.left)&&known(x.right)
}
