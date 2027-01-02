// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original ConditionalFlyweight selected DomainFun false path.
package silicon
import(
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceDomainFunKeyWitness struct{
    self *sourceDomainFunKeyWitness
    factories *sourceSelectedFactoryWitness
    className func(*DomainFun)(string,bool)
    sameClass func(*DomainFun,*DomainFun)(bool,bool)
    commonModule func()bool
}
func(w *sourceDomainFunKeyWitness)known()bool{return w!=nil&&w.self==w&&w.factories.known()&&w.className!=nil&&w.sameClass!=nil&&w.commonModule!=nil}
func sourceDomainFunKeyKnown(x *DomainFun)bool{return sourceOtherFunKnown(x)&&x.sourceOtherFun.members.args.Known()}
func sourceDomainFunHash(x *DomainFun,w *sourceDomainFunKeyWitness)(uint32,bool){
    if !sourceDomainFunKeyKnown(x)||!w.known(){return 0,false};o:=x.sourceOtherFun
    h,k:=x.hashCode.GetQualified(func()(int32,bool){
        // Original useFlyweight before false branch Common receiver,
        // concrete class-name demand, fresh outer tuple, then hash.
        fly,k:=w.factories.useFlyweight();if !k||fly||!w.commonModule(){return 0,false}
        name,k:=w.className(x);if !k||name!="viper.silicon.state.terms.DomainFun"{return 0,false}
        m:=o.members
        nameHash,k:=scalavalue.ScalaUTF16StringHash(name);if !k{return 0,false}
        idHash,k:=sourceSimpleIdentifierHash(m.id);if !k{return 0,false}
        argsHash,k:=sourcewriterlist.Hash(m.args,sourceSortHash);if !k{return 0,false}
        resultHash,k:=sourceSortHash(m.result);if !k{return 0,false}
        tuple,k:=scalavalue.ScalaCaseClassValueHash("Tuple3",idHash,argsHash,resultHash);if !k{return 0,false}
        outer,k:=scalavalue.ScalaCaseClassValueHash("Tuple2",nameHash,tuple);if !k{return 0,false}
        // Common.generateHashCode(single supplied Tuple2): 0*41 + tuple hash.
        o.hashKnown=true;o.hashAuthority=w;return int32(outer),true
    },func(int32)bool{return o.hashKnown&&o.hashAuthority==w})
    return uint32(h),k
}
func sourceDomainFunEqual(a,b *DomainFun,w *sourceDomainFunKeyWitness)(bool,bool){
    if !sourceDomainFunKeyKnown(a)||!sourceDomainFunKeyKnown(b)||!w.known(){return false,false}
    // Scala universal equals reference shortcut, then original
    // ConditionalFlyweight.equals current config and class checks.
    if a==b{return true,true}
    fly,k:=w.factories.useFlyweight();if !k{return false,false};if fly{return false,true}
    same,k:=w.sameClass(a,b);if !k||!same{return same,k}
    left,right:=a.sourceOtherFun.members,b.sourceOtherFun.members
    same,k=sourceSimpleIdentifierEqual(left.id,right.id);if !k||!same{return same,k}
    same,k=sourcewriterlist.Equal(left.args,right.args,sourceSortEqual);if !k||!same{return same,k}
    return sourceSortEqual(left.result,right.result)
}
func sourceBuiltinDomainFunOps(w *sourceDomainFunKeyWitness)(*scalachamp.Ops[*DomainFun],bool){
    if !w.known(){return nil,false}
    return scalachamp.NewOps(func(x *DomainFun)(uint32,bool){return sourceDomainFunHash(x,w)},func(a,b *DomainFun)(bool,bool){return sourceDomainFunEqual(a,b,w)},func(a,b *DomainFun)(bool,bool){return a==b,sourceDomainFunKeyKnown(a)&&sourceDomainFunKeyKnown(b)})
}
