// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Terms.scala1183–1189 actual selected CustomEquals.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/rt")
type sourceCustomEqualsOwner struct{self *CustomEquals;members *sourceBuiltinEqualsMembers;sort Sort;op string;stringKnown bool}
func sourceCustomEqualsApply(module *CustomEqualsObjT,left,right Term,w *sourceSelectedFactoryWitness,sorts *sourceAtomicSortModuleWitness)(*CustomEquals,bool){
    if !sourceSelectedFactoryKnown(module,w){return nil,false}
    tuple:=&sourceBuiltinEqualsMembers{left,right}
    a,ak:=left.(*App);b,bk:=right.(*App);if !ak||!bk||!sourceAppKnown(a)||!sourceAppKnown(b){return nil,false}
    // Original inherited factory apply, no BuiltinEquals simplifier.
    fly,k:=w.useFlyweight();if !k||fly{return nil,false}
    x:=&CustomEquals{p0:tuple.left,p1:tuple.right};x.InitSelf(x)
    members:=&sourceBuiltinEqualsMembers{x.p0,x.p1};x.initCF(x,members)
    // Actual inherited BooleanTerm Bool and Equals.op overridden by
    // concrete final "===" (selected retained eager logical value).
    s,k:=sourceAtomicSort("Bool",sorts);if !k{return nil,false}
    x.sourceCustomEquals=&sourceCustomEqualsOwner{self:x,members:members,sort:s,op:"==="}
    return x,sourceCustomEqualsKnown(x)
}
func sourceCustomEqualsKnown(x *CustomEquals)bool{
    if x==nil||x.Self()!=x||x.sourceCustomEquals==nil{return false}
    o:=x.sourceCustomEquals
    if o.self!=x||o.members==nil||x.CondFlyweight.self!=x||x.CondFlyweight.equalityDefiningMembers!=o.members||o.members.left!=x.p0||o.members.right!=x.p1||o.sort!=Bool||!sourceSortKnown(o.sort)||o.op!="==="{return false}
    a,ak:=x.p0.(*App);b,bk:=x.p1.(*App);return ak&&bk&&sourceAppKnown(a)&&sourceAppKnown(b)
}
func sourceCustomEqualsString(x *CustomEquals)(string,bool){
    if !sourceCustomEqualsKnown(x){return "",false};o:=x.sourceCustomEquals
    return x.toString.GetQualified(func()(string,bool){left:=x.p0;op:=x.Op();right:=x.p1;l,k:=sourceSelectedTermString(left);if !k{return "",false};r,k:=sourceSelectedTermString(right);if !k{return "",false};o.stringKnown=true;return l+" "+op+" "+r,true},func(string)bool{return o.stringKnown})
}
func(x *CustomEquals)requireSourceCustomEquals(){if !sourceCustomEqualsKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"invalid source CustomEquals"})}}
func(x *CustomEquals)requireOrdinaryCustomEquals(){if x.sourceCustomEquals!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source CustomEquals native entry held"})}}
func(o *CustomEqualsObjT)Unapply(x *CustomEquals)rt.Option[rt.Tuple2[Term,Term]]{sourceSelectedFactoryNativeGuard(o.sourceModule);sourceTermNativeGuard(x);return o.condFlyweightFactoryBase.Unapply(x)}
