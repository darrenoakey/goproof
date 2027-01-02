// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Equals.apply selected App operands.
package silicon
type sourceEqualsEffects struct{
    self *sourceEqualsEffects;module func(*EqualsObjT)bool;keys *sourceTermKeyEffects
    bools *sourceBooleanLiteralWitness
}
func(w *sourceEqualsEffects)known()bool{return w!=nil&&w.self==w&&w.module!=nil&&w.keys.known()&&w.bools.known()}
func sourceEqualsModule(w *sourceEqualsEffects)(*EqualsObjT,bool){if !w.known()||!w.module(EqualsObj){return nil,false};return EqualsObj,true}
func sourceEqualsApplyApps(module *EqualsObjT,e0,e1 Term,w *sourceEqualsEffects)(Term,bool){
    if module==nil||module!=EqualsObj||!w.known(){return nil,false}
    a,ak:=e0.(*App);b,bk:=e1.(*App);if !ak||!bk||!sourceAppKnown(a)||!sourceAppKnown(b){return nil,false}
    // Original assertion operands before fresh primary pair match:
    // first stable e0 then second stable e0, Scala stable pattern left equality.
    s0,s1:=e0.Sort(),e1.Sort();same,k:=sourceSortEqual(s0,s1);if !k||!same{return nil,false}
    pair:=&sourceBuiltinEqualsMembers{left:e0,right:e1}
    same,k=sourceTermKeyEqual(e0,pair.left,w.keys);if !k{return nil,false}
    if same{same,k=sourceTermKeyEqual(e0,pair.right,w.keys);if !k{return nil,false};if same{return sourceBooleanLiteralAccess(true,w.bools)}}
    // Both App values cannot match Literal or SortWrapper cases.
    sort:=e0.Sort();snap,k:=sourceAtomicSort("Snap",w.bools.sorts);if !k{return nil,false}
    isSnap,k:=sourceSortEqual(snap,sort);if !k{return nil,false}
    if !isSnap{switch sort.(type){case *Seq,*Set,*Multiset,*Map:
        if !sourceSelectedFactoryModule(CustomEqualsObj,w.keys.factories){return nil,false}
        return sourceCustomEqualsApply(CustomEqualsObj,e0,e1,w.keys.factories,w.bools.sorts)
    }}
    if !sourceSelectedFactoryModule(BuiltinEqualsObj,w.keys.factories){return nil,false}
    return sourceBuiltinEqualsApply(BuiltinEqualsObj,e0,e1,w.keys.factories,w.bools.sorts)
}

// Original Equals.apply selected actual snapshot Var and terms.Unit.
func sourceEqualsApplyVarUnit(module *EqualsObjT,e0 *Var,e1 *UnitObjT,w *sourceEqualsEffects)(Term,bool){
 if module!=EqualsObj||!w.known()||!sourceVarKnown(e0)||!sourceSnapshotUnitKnown(e1){return nil,false}
 s0,s1:=e0.Sort(),e1.Sort();same,k:=sourceSortEqual(s0,s1);if !k||!same{return nil,false}
 pair:=&sourceBuiltinEqualsMembers{left:e0,right:e1}
 same,k=sourceTermKeyEqual(e0,pair.left,w.keys);if !k||!same{return nil,false};same,k=sourceTermKeyEqual(e0,pair.right,w.keys);if !k||same{return nil,false}
 // Original not both Literal; stable Snap match demands module after
 // independently repeated e0.sort; neither operand SortWrapper.
 sort:=e0.Sort();snap,k:=sourceAtomicSort("Snap",w.bools.sorts);if !k{return nil,false}
 isSnap,k:=sourceSortEqual(snap,sort);if !k||!isSnap{return nil,false}
 if !sourceSelectedFactoryModule(BuiltinEqualsObj,w.keys.factories){return nil,false}
 return sourceBuiltinEqualsApply(BuiltinEqualsObj,e0,e1,w.keys.factories,w.bools.sorts)
}

// Actual selected two Vars with atomic sorts. Original stable term
// comparisons, then independent sort match including actual Snap.
func sourceEqualsApplyVars(module *EqualsObjT,e0,e1 *Var,w *sourceEqualsEffects)(Term,bool){
 if module!=EqualsObj||!w.known()||!sourceVarKnown(e0)||!sourceVarKnown(e1)||!sourceAtomicSortKnown(e0.sourceVar.members.sort)||!sourceAtomicSortKnown(e1.sourceVar.members.sort){return nil,false}
 s0,s1:=e0.Sort(),e1.Sort();same,k:=sourceSortEqual(s0,s1);if !k||!same{return nil,false}
 pair:=&sourceBuiltinEqualsMembers{left:e0,right:e1}
 same,k=sourceTermKeyEqual(e0,pair.left,w.keys);if !k{return nil,false}
 if same{same,k=sourceTermKeyEqual(e0,pair.right,w.keys);if !k{return nil,false};if same{return sourceBooleanLiteralAccess(true,w.bools)}}
 sort:=e0.Sort();snap,k:=sourceAtomicSort("Snap",w.bools.sorts);if !k{return nil,false}
 _,k=sourceSortEqual(snap,sort);if !k{return nil,false}
 // Var/Var cannot match either SortWrapper. All selected atomic
 // sorts (including Snap) use the independent BuiltinEquals module.
 if !sourceSelectedFactoryModule(BuiltinEqualsObj,w.keys.factories){return nil,false}
 return sourceBuiltinEqualsApplyVars(BuiltinEqualsObj,e0,e1,w)
}

// Original Equals selected source Snap Var/projection vs actual
// Unit or Combine. Stable term pair, actual stable Snap then
// independent BuiltinEquals companion and original no simplifier.
func sourceEqualsApplySnapshot(module *EqualsObjT,left,right Term,w *sourceEqualsEffects)(Term,bool){
 if module!=EqualsObj||!w.known()||!sourceSnapshotProjectionInputKnown(left){return nil,false}
 switch x:=right.(type){case *UnitObjT:if !sourceSnapshotUnitKnown(x){return nil,false};case *Combine:if !sourceSnapshotCombineKnown(x){return nil,false};default:return nil,false}
 l,r:=left.Sort(),right.Sort();same,k:=sourceSortEqual(l,r);if !k||!same{return nil,false}
 pair:=&sourceBuiltinEqualsMembers{left,right}
 same,k=sourceTermKeyEqual(left,pair.left,w.keys);if !k{return nil,false}
 if same{same,k=sourceTermKeyEqual(left,pair.right,w.keys);if !k{return nil,false};if same{return sourceBooleanLiteralAccess(true,w.bools)}}
 // Original not both Literal and neither SortWrapper.
 sort:=left.Sort();snap,k:=sourceAtomicSort("Snap",w.bools.sorts);if !k{return nil,false}
 same,k=sourceSortEqual(snap,sort);if !k||!same{return nil,false}
 if !sourceSelectedFactoryModule(BuiltinEqualsObj,w.keys.factories){return nil,false}
 return sourceBuiltinEqualsApply(BuiltinEqualsObj,left,right,w.keys.factories,w.bools.sorts)
}
