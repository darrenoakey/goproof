// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/rt")
type sourceBuiltinEqualsMembers struct{left,right Term}
type sourceBuiltinEqualsOwner struct{self *BuiltinEquals;members *sourceBuiltinEqualsMembers;sort Sort;op string;stringKnown bool}
func sourceBuiltinEqualsApply(module *BuiltinEqualsObjT,left,right Term,w *sourceSelectedFactoryWitness,sorts *sourceAtomicSortModuleWitness)(*BuiltinEquals,bool){
    if !sourceSelectedFactoryKnown(module,w){return nil,false}
    // Original primary Tuple2 and override PF: actual App operands
    // are neither Var nor PermLiteral, so no simplification.
    tuple:=&sourceBuiltinEqualsMembers{left,right}
    if !sourceBuiltinEqualsSelectedOperands(left,right){return nil,false}
    if _,a:=left.(*Var);a{if _,b:=right.(*Var);b{return nil,false}}
    return sourceActualBuiltinEqualsFromTuple(tuple,w,sorts)
}
func sourceActualBuiltinEqualsFromTuple(tuple *sourceBuiltinEqualsMembers,w *sourceSelectedFactoryWitness,sorts *sourceAtomicSortModuleWitness)(*BuiltinEquals,bool){
    if tuple==nil||!sourceBuiltinEqualsSelectedOperands(tuple.left,tuple.right){return nil,false}
    fly,k:=w.useFlyweight();if !k||fly{return nil,false}
    x:=&BuiltinEquals{p0:tuple.left,p1:tuple.right};x.InitSelf(x)
    // ConditionalFlyweightBinaryOp original eager pair, independently
    // BooleanTerm sort and Equals.op following trait linearization.
    members:=&sourceBuiltinEqualsMembers{x.p0,x.p1};x.initCF(x,members)
    s,k:=sourceAtomicSort("Bool",sorts);if !k{return nil,false}
    x.sourceBuiltinEquals=&sourceBuiltinEqualsOwner{self:x,members:members,sort:s,op:"=="}
    return x,sourceBuiltinEqualsKnown(x)
}
func sourceBuiltinEqualsKnown(x *BuiltinEquals)bool{
    if x==nil||x.sourceBuiltinEquals==nil||x.Self()!=x{return false}
    o:=x.sourceBuiltinEquals
    if o.self!=x||o.members==nil||x.CondFlyweight.self!=x||x.CondFlyweight.equalityDefiningMembers!=o.members||o.members.left!=x.p0||o.members.right!=x.p1||o.sort!=Bool||!sourceSortKnown(o.sort)||o.op!="=="{return false}
    return sourceBuiltinEqualsSelectedOperands(x.p0,x.p1)
}
func sourceBuiltinEqualsString(x *BuiltinEquals)(string,bool){
    if !sourceBuiltinEqualsKnown(x){return "",false};o:=x.sourceBuiltinEquals
    return x.toString.GetQualified(func()(string,bool){
        // Original BinaryOp interpolated argument expressions complete
        // before the StringContext conversion: p0, op, p1.
        left:=x.p0;op:=x.Op();right:=x.p1
        l,k:=sourceSelectedTermString(left);if !k{return "",false}
        r,k:=sourceSelectedTermString(right);if !k{return "",false}
        o.stringKnown=true;return l+" "+op+" "+r,true
    },func(string)bool{return o.stringKnown})
}
func(x *BuiltinEquals)requireSourceBuiltinEquals(){if !sourceBuiltinEqualsKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"invalid source BuiltinEquals"})}}
func(x *BuiltinEquals)requireOrdinaryBuiltinEquals(){if x.sourceBuiltinEquals!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source BuiltinEquals native entry held"})}}
func(o *BuiltinEqualsObjT)Unapply(x *BuiltinEquals)rt.Option[rt.Tuple2[Term,Term]]{
    sourceSelectedFactoryNativeGuard(o.sourceModule);sourceTermNativeGuard(x);return o.condFlyweightFactoryBase.Unapply(x)
}

func sourceBuiltinEqualsSelectedOperands(left,right Term)bool{
 if sourceSnapshotProjectionInputKnown(left){
  if unit,k:=right.(*UnitObjT);k{return sourceSnapshotUnitKnown(unit)}
  if combine,k:=right.(*Combine);k{return sourceSnapshotCombineKnown(combine)}
 }
 if a,k:=left.(*App);k{
  if !sourceAppKnown(a){return false}
  if b,k:=right.(*App);k{return sourceAppKnown(b)}
  // Selected direct function axiom result from retained App and
  // same atomic source formal/literal. No extra original sort calls.
  if b,k:=right.(*Var);k{return sourceVarKnown(b)&&sourceAtomicSortKnown(a.sourceApp.sort)&&a.sourceApp.sort==b.sourceVar.members.sort}
  if a.sourceApp.sort==Bool&&sourceAtomicSortKnown(Bool){
   switch b:=right.(type){case *TrueObjT:return sourceBooleanLiteralKnown(b);case *FalseObjT:return sourceBooleanLiteralKnown(b);case *BuiltinEquals:return sourceBuiltinEqualsKnown(b)}
  }
  return false
 }
 if a,k:=left.(*Var);k{
  if b,k:=right.(*Var);k{return sourceVarKnown(a)&&sourceVarKnown(b)}
  // Original direct BuiltinEquals factory for formal Boolean result
  // and selected actual literal; unlike Equals there is no sort match.
  // Scope qualification only, no original extra sort accessor.
  if sourceVarKnown(a)&&a.sourceVar.members.sort==Bool&&sourceAtomicSortKnown(Bool){
   switch b:=right.(type){case *TrueObjT:return sourceBooleanLiteralKnown(b);case *FalseObjT:return sourceBooleanLiteralKnown(b);case *BuiltinEquals:return sourceBuiltinEqualsKnown(b)}
  }
  b,k:=right.(*UnitObjT);return k&&sourceVarKnown(a)&&sourceSnapshotUnitKnown(b)
 }
 return false
}

// Original override actual Var/Var factory branch, independent
// original v0==v1 after primary Tuple2; equal returns stable True.
func sourceBuiltinEqualsApplyVars(module *BuiltinEqualsObjT,left,right *Var,w *sourceEqualsEffects)(Term,bool){
 if !w.known()||!sourceSelectedFactoryKnown(module,w.keys.factories)||!sourceVarKnown(left)||!sourceVarKnown(right){return nil,false}
 pair:=&sourceBuiltinEqualsMembers{left,right}
 same,k:=sourceTermKeyEqual(left,right,w.keys);if !k{return nil,false}
 if same{return sourceBooleanLiteralAccess(true,w.bools)}
 return sourceActualBuiltinEqualsFromTuple(pair,w.keys.factories,w.bools.sorts)
}
