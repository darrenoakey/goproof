// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silver
func ScopedSourceSiliconEqCmpFields(x *EqCmp)(Exp,Exp,bool){
    if x==nil||!sourcePermissionNodeProductAdmitted(x){return nil,nil,false}
    left,right:=x.Left(),x.Right()
    return left,right,sourcePureFunctionNodeOwned(left)&&sourcePureFunctionNodeOwned(right)
}
