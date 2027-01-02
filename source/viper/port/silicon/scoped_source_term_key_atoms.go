// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original ConditionalFlyweight false hash/equality selected Var/IntLiteral.
package silicon
import("gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/scallop")
type sourceTermKeyEffects struct{
    self *sourceTermKeyEffects
    factories *sourceSelectedFactoryWitness
    className func(any)(string,bool)
    sameClass func(any,any)(bool,bool)
    commonModule func()bool
    domainFunctions *sourceDomainFunKeyWitness
}
func(w *sourceTermKeyEffects)known()bool{return w!=nil&&w.self==w&&w.factories.known()&&w.className!=nil&&w.sameClass!=nil&&w.commonModule!=nil&&w.domainFunctions.known()&&w.domainFunctions.factories==w.factories}
func sourceCFKeyHash(c *CondFlyweight,self any,kind string,w *sourceTermKeyEffects,members func()(uint32,bool))(uint32,bool){
    if c==nil||c.self!=self||!w.known()||members==nil{return 0,false}
    h,k:=c.hashCode.GetQualified(func()(int32,bool){
        fly,k:=w.factories.useFlyweight();if !k||fly||!w.commonModule(){return 0,false}
        actual,k:=w.className(self);if !k||actual!="viper.silicon.state.terms."+kind{return 0,false}
        name,k:=scalavalue.ScalaUTF16StringHash(actual);if !k{return 0,false}
        fields,k:=members();if !k{return 0,false}
        out,k:=scalavalue.ScalaCaseClassValueHash("Tuple2",name,fields);if !k{return 0,false}
        c.sourceTermHashAuthority=w;return int32(out),true
    },func(int32)bool{return c.sourceTermHashAuthority==w})
    return uint32(h),k
}
func sourceTermKeyVarHash(x *Var,w *sourceTermKeyEffects)(uint32,bool){
    if !sourceVarKnown(x){return 0,false}
    m:=x.sourceVar.members
    return sourceCFKeyHash(&x.CondFlyweight,x,"Var",w,func()(uint32,bool){
        id,k:=sourceSimpleIdentifierHash(m.id);if !k{return 0,false}
        sort,k:=sourceSortHash(m.sort);if !k{return 0,false}
        boolHash:=uint32(1237);if m.wildcard{boolHash=1231}
        return scalavalue.ScalaCaseClassValueHash("Tuple3",id,sort,boolHash)
    })
}
func sourceTermKeyIntHash(x *IntLiteral,w *sourceTermKeyEffects)(uint32,bool){
    if !sourceIntLiteralKnown(x){return 0,false}
    return sourceCFKeyHash(&x.CondFlyweight,x,"IntLiteral",w,func()(uint32,bool){
        // Original BigInt.hashCode valid Long → unifiedPrimitiveHashcode
        // cached signed Int value; no reconstructed Java number identity.
        i,k:=scallop.SourceScalaBigIntCachedValue(x.sourceIntLiteral.number);return uint32(i),k
    })
}
func sourceTermKeyVarMembersEqual(a,b *Var)(bool,bool){
    if !sourceVarKnown(a)||!sourceVarKnown(b){return false,false}
    x,y:=a.sourceVar.members,b.sourceVar.members
    same,k:=sourceSimpleIdentifierEqual(x.id,y.id);if !k||!same{return same,k}
    same,k=sourceSortEqual(x.sort,y.sort);if !k||!same{return same,k}
    return x.wildcard==y.wildcard,true
}
func sourceTermKeyIntMembersEqual(a,b *IntLiteral)(bool,bool){
    if !sourceIntLiteralKnown(a)||!sourceIntLiteralKnown(b){return false,false}
    // Original cached BigInt universal eq or encoded Long equality.
    x,y:=a.sourceIntLiteral.number,b.sourceIntLiteral.number
    if x==y{return true,true}
    i,k:=scallop.SourceScalaBigIntCachedValue(x);if !k{return false,false}
    j,k:=scallop.SourceScalaBigIntCachedValue(y);return i==j,k
}
