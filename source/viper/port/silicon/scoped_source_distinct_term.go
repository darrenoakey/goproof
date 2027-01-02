// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Distinct factory and actual retained DomainFun Set primary.
package silicon
import("strings";"gobra-direct/viper/silver";"gobra-direct/viper/rt";"gobra-direct/viper/deps/scalachamp")
type sourceDistinctOwner struct{self *Distinct;set *sourceUserDomainUniqueSet;sort Sort;authority *sourceBuiltinKeyAuthority;bools *sourceBooleanLiteralWitness;stringKnown bool}
func sourceDistinctSetKnown(s *sourceUserDomainUniqueSet,a *sourceBuiltinKeyAuthority)bool{
    return s!=nil&&a.known()&&scalachamp.SourceSetUsesOps(s.value,a.functions)&&s.value.Each(sourceDomainFunKeyKnown)
}
func sourceDistinctKnown(x *Distinct)bool{
    if x==nil||x.Self()!=x||x.sourceDistinct==nil{return false};o:=x.sourceDistinct
    return o.self==x&&sourceDistinctSetKnown(o.set,o.authority)&&o.set.value.Len()>=2&&
        o.bools.known()&&o.sort==Bool&&sourceSortKnown(o.sort)&&x.ts.IsEmpty()&&x.CondFlyweight.self==x&&x.CondFlyweight.equalityDefiningMembers==o.set
}
func sourceDistinctApply(module *DistinctObjT,set *sourceUserDomainUniqueSet,a *sourceBuiltinKeyAuthority,bools *sourceBooleanLiteralWitness)(Term,bool){
    if !sourceDistinctSetKnown(set,a)||!sourceSelectedFactoryKnown(module,a.terms.factories)||!bools.known(){return nil,false}
    // Original singleton/empty simpler; otherwise original false
    // flyweight config and concrete class.
    if set.value.Len()<2{return sourceBooleanLiteralAccess(true,bools)}
    fly,k:=a.terms.factories.useFlyweight();if !k||fly{return nil,false}
    x:=&Distinct{};x.InitSelf(x)
    s,k:=sourceAtomicSort("Bool",bools.sorts);if !k{return nil,false}
    if set.value.Len()<2{return nil,false}
    x.initCF(x,set);x.sourceDistinct=&sourceDistinctOwner{self:x,set:set,sort:s,authority:a,bools:bools};return x,sourceDistinctKnown(x)
}
func sourceDistinctHash(x *Distinct,w *sourceTermKeyEffects)(uint32,bool){
    if !sourceDistinctKnown(x)||x.sourceDistinct.authority.terms!=w{return 0,false}
    return sourceCFKeyHash(&x.CondFlyweight,x,"Distinct",w,func()(uint32,bool){return scalachamp.SourceSetValueHash(x.sourceDistinct.set.value)})
}
func sourceDistinctTermEqual(a,b Term,w *sourceTermKeyEffects)(bool,bool){
    if !w.known()||!sourceBuiltinAxiomTermKeyKnown(a)||!sourceBuiltinAxiomTermKeyKnown(b){return false,false}
    if a==b{return true,true}
    if _,ok:=a.(*UnitObjT);ok{return false,true}
    if sourceBooleanLiteralKnown(a){return false,true}
    if _,ok:=b.(*UnitObjT);ok{fly,k:=w.factories.useFlyweight();_=fly;return false,k}
    if sourceBooleanLiteralKnown(b){fly,k:=w.factories.useFlyweight();_ = fly;return false,k}
    same,k:=sourceTermKeyComparableClass(a,b,w);if !k||!same{return same,k}
    x,xk:=a.(*Distinct);y,yk:=b.(*Distinct);if !xk||!yk||x.sourceDistinct.authority!=y.sourceDistinct.authority||x.sourceDistinct.authority.terms!=w{return false,false}
    left,right:=x.sourceDistinct.set,y.sourceDistinct.set
    if left==right{return true,true}
    return scalachamp.SourceSetValueEqual(left.value,right.value)
}
func sourceDistinctString(x *Distinct)(string,bool){
    if !sourceDistinctKnown(x){return "",false};o:=x.sourceDistinct
    return x.toString.GetQualified(func()(string,bool){
        // Actual Set.toString logical className and inner mkString,
        // before outer interpolated Distinct(...).
        var b strings.Builder;prefix:="Set(";if o.set.value.Factory()==scalachamp.HashSetFactory{prefix="HashSet("};b.WriteString(prefix)
        it,k:=scalachamp.NewSourceSetIterator(o.set.value);if !k{return "",false}
        first:=true
        for{more,k:=it.HasNext();if !k{return "",false};if !more{break};if !first{b.WriteString(", ")};f,k:=it.Next();if !k{return "",false};text,k:=sourceOtherFunString(f,&f.toString,f.sourceOtherFun);if !k{return "",false};b.WriteString(text);first=false}
        b.WriteString(")");o.stringKnown=true;return "Distinct("+b.String()+")",true
    },func(string)bool{return o.stringKnown})
}
func(x *Distinct)requireOrdinaryDistinct(){if x.sourceDistinct!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Distinct native product/collection held"})}}
func sourceDistinctNativeInputs(s rt.Set[*DomainFun]){for _,f:=range s.ToSeq(){sourceTermNativeGuard(f)}}
func(o *DistinctObjT)Unapply(x *Distinct)rt.Option[rt.Set[*DomainFun]]{sourceSelectedFactoryNativeGuard(o.sourceModule);sourceTermNativeGuard(x);return o.condFlyweightFactoryBase.Unapply(x)}
