// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original selected ConditionalFlyweight App and equality terms.
package silicon
import("gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourcewriterlist")
func sourceTermKeyFunctionMembers(f Applicable)(*sourceFunArgs,*CondFlyweight,string,bool){
    switch x:=f.(type){
    case *Fun:if sourceFunKnown(x)&&x.sourceFun.members.args.Known(){return x.sourceFun.members,&x.CondFlyweight,"Fun",true}
    case *HeapDepFun:if sourceOtherFunKnown(x)&&x.sourceOtherFun.members.args.Known(){return x.sourceOtherFun.members,&x.CondFlyweight,"HeapDepFun",true}
    case *SMTFun:if sourceOtherFunKnown(x)&&x.sourceOtherFun.members.args.Known(){return x.sourceOtherFun.members,&x.CondFlyweight,"SMTFun",true}
    case *DomainFun:if sourceDomainFunKeyKnown(x){return x.sourceOtherFun.members,&x.CondFlyweight,"DomainFun",true}
    };return nil,nil,"",false
}
func sourceTermKeyApplicableKnown(f Applicable)bool{
    if x,k:=f.(*Var);k{return sourceVarKnown(x)}
    _,_,_,k:=sourceTermKeyFunctionMembers(f);return k
}
func sourceTermKeyApplicableHash(f Applicable,w *sourceTermKeyEffects)(uint32,bool){
    if x,k:=f.(*Var);k{return sourceTermKeyVarHash(x,w)}
    if x,k:=f.(*DomainFun);k{return sourceDomainFunHash(x,w.domainFunctions)}
    m,c,kind,k:=sourceTermKeyFunctionMembers(f);if !k{return 0,false}
    return sourceCFKeyHash(c,f,kind,w,func()(uint32,bool){
        id,k:=sourceFreshIdentifierHash(m.id);if !k{return 0,false}
        args,k:=sourcewriterlist.Hash(m.args,sourceSortHash);if !k{return 0,false}
        result,k:=sourceSortHash(m.result);if !k{return 0,false}
        return scalavalue.ScalaCaseClassValueHash("Tuple3",id,args,result)
    })
}
func sourceTermKeyComparableClass(a,b any,w *sourceTermKeyEffects)(bool,bool){
    // Original ConditionalFlyweight.equals false branch class order
    // receiver before other; true flyweight distinct refs return false.
    fly,k:=w.factories.useFlyweight();if !k{return false,false};if fly{return false,true}
    return w.sameClass(a,b)
}
func sourceTermKeyApplicableEqual(a,b Applicable,w *sourceTermKeyEffects)(bool,bool){
    if !w.known()||!sourceTermKeyApplicableKnown(a)||!sourceTermKeyApplicableKnown(b){return false,false}
    if a==b{return true,true}
    if x,k:=a.(*DomainFun);k{if y,k:=b.(*DomainFun);k{return sourceDomainFunEqual(x,y,w.domainFunctions)}}
    same,k:=sourceTermKeyComparableClass(a,b,w);if !k||!same{return same,k}
    if x,k:=a.(*Var);k{y,k:=b.(*Var);if !k{return false,false};return sourceTermKeyVarMembersEqual(x,y)}
    x,_,kind,k:=sourceTermKeyFunctionMembers(a);if !k{return false,false}
    y,_,other,k:=sourceTermKeyFunctionMembers(b);if !k||other!=kind{return false,false}
    same,k=sourceFreshIdentifierEqual(x.id,y.id);if !k||!same{return same,k}
    same,k=sourcewriterlist.Equal(x.args,y.args,sourceSortEqual);if !k||!same{return same,k}
    return sourceSortEqual(x.result,y.result)
}
func sourceTermKeyHash(t Term,w *sourceTermKeyEffects)(uint32,bool){
    if !w.known(){return 0,false}
    switch x:=t.(type){
    case *First,*Second:
        o,c,k:=sourceSnapshotProjectionFields(t);if !k{return 0,false}
        return sourceCFKeyHash(c,t,o.kind,w,func()(uint32,bool){return sourceTermKeyHash(o.p,w)})
    case *Combine:
        if !sourceSnapshotCombineKnown(x){return 0,false};m:=x.sourceCombine.members
        return sourceCFKeyHash(&x.CondFlyweight,x,"Combine",w,func()(uint32,bool){return sourceTermKeyBinaryHash(m.left,m.right,w)})
    case *UnitObjT:return sourceSnapshotUnitHash(x)
    case *TrueObjT:return sourceBooleanLiteralHash(x)
    case *FalseObjT:return sourceBooleanLiteralHash(x)
    case *Var:return sourceTermKeyVarHash(x,w)
    case *IntLiteral:return sourceTermKeyIntHash(x,w)
    case *App:
        if !sourceAppKnown(x){return 0,false};m:=x.sourceApp.members
        return sourceCFKeyHash(&x.CondFlyweight,x,"App",w,func()(uint32,bool){
            a,k:=sourceTermKeyApplicableHash(m.applicable,w);if !k{return 0,false}
            args,k:=sourcewriterlist.Hash(m.args,func(t Term)(uint32,bool){return sourceTermKeyHash(t,w)});if !k{return 0,false}
            return scalavalue.ScalaCaseClassValueHash("Tuple2",a,args)
        })
    case *Let:return sourceLetHash(x,w)
    case *And:
        if !sourceAndKnown(x){return 0,false}
        return sourceCFKeyHash(&x.CondFlyweight,x,"And",w,func()(uint32,bool){return sourcewriterlist.Hash(x.sourceAnd.members.terms,func(t Term)(uint32,bool){return sourceTermKeyHash(t,w)})})
    case *Implies:
        if !sourceImpliesKnown(x){return 0,false};m:=x.sourceImplies.members
        return sourceCFKeyHash(&x.CondFlyweight,x,"Implies",w,func()(uint32,bool){return sourceTermKeyBinaryHash(m.left,m.right,w)})
    case *BuiltinEquals:
        if !sourceBuiltinEqualsKnown(x){return 0,false};m:=x.sourceBuiltinEquals.members
        return sourceCFKeyHash(&x.CondFlyweight,x,"BuiltinEquals",w,func()(uint32,bool){return sourceTermKeyBinaryHash(m.left,m.right,w)})
    case *CustomEquals:
        if !sourceCustomEqualsKnown(x){return 0,false};m:=x.sourceCustomEquals.members
        return sourceCFKeyHash(&x.CondFlyweight,x,"CustomEquals",w,func()(uint32,bool){return sourceTermKeyBinaryHash(m.left,m.right,w)})
    };return 0,false
}
func sourceTermKeyBinaryHash(a,b Term,w *sourceTermKeyEffects)(uint32,bool){
    x,k:=sourceTermKeyHash(a,w);if !k{return 0,false}
    y,k:=sourceTermKeyHash(b,w);if !k{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("Tuple2",x,y)
}
func sourceTermKeyBinaryEqual(a,b,c,d Term,w *sourceTermKeyEffects)(bool,bool){
    same,k:=sourceTermKeyEqual(a,c,w);if !k||!same{return same,k}
    return sourceTermKeyEqual(b,d,w)
}
func sourceTermKeyEqual(a,b Term,w *sourceTermKeyEffects)(bool,bool){
    if !w.known()||!sourceSelectedTermKnown(a)||!sourceSelectedTermKnown(b){return false,false}
    if a==b{return true,true}
    if _,ok:=a.(*UnitObjT);ok{return false,true}
    if sourceBooleanLiteralKnown(a){return false,true}
    if _,ok:=b.(*UnitObjT);ok{fly,k:=w.factories.useFlyweight();_=fly;return false,k}
    if sourceBooleanLiteralKnown(b){fly,k:=w.factories.useFlyweight();_ = fly;return false,k}
    same,k:=sourceTermKeyComparableClass(a,b,w);if !k||!same{return same,k}
    switch x:=a.(type){
    case *First,*Second:
        l,_,k:=sourceSnapshotProjectionFields(a);if !k{return false,false}
        r,_,k:=sourceSnapshotProjectionFields(b);if !k||l.kind!=r.kind{return false,false}
        return sourceTermKeyEqual(l.p,r.p,w)
    case *Combine:
        y,k:=b.(*Combine);if !k{return false,false};l,r:=x.sourceCombine.members,y.sourceCombine.members
        return sourceTermKeyBinaryEqual(l.left,l.right,r.left,r.right,w)
    case *Var:y,k:=b.(*Var);if !k{return false,false};return sourceTermKeyVarMembersEqual(x,y)
    case *IntLiteral:y,k:=b.(*IntLiteral);if !k{return false,false};return sourceTermKeyIntMembersEqual(x,y)
    case *App:
        y,k:=b.(*App);if !k{return false,false};m,n:=x.sourceApp.members,y.sourceApp.members
        same,k:=sourceTermKeyApplicableEqual(m.applicable,n.applicable,w);if !k||!same{return same,k}
        return sourcewriterlist.Equal(m.args,n.args,func(a,b Term)(bool,bool){return sourceTermKeyEqual(a,b,w)})
    case *Let:y,k:=b.(*Let);if !k{return false,false};return sourceLetMembersEqual(x,y,w)
    case *And:
        y,k:=b.(*And);if !k{return false,false}
        return sourcewriterlist.Equal(x.sourceAnd.members.terms,y.sourceAnd.members.terms,func(a,b Term)(bool,bool){return sourceTermKeyEqual(a,b,w)})
    case *Implies:
        y,k:=b.(*Implies);if !k{return false,false};m,n:=x.sourceImplies.members,y.sourceImplies.members
        return sourceTermKeyBinaryEqual(m.left,m.right,n.left,n.right,w)
    case *BuiltinEquals:
        y,k:=b.(*BuiltinEquals);if !k{return false,false};m,n:=x.sourceBuiltinEquals.members,y.sourceBuiltinEquals.members
        return sourceTermKeyBinaryEqual(m.left,m.right,n.left,n.right,w)
    case *CustomEquals:
        y,k:=b.(*CustomEquals);if !k{return false,false};m,n:=x.sourceCustomEquals.members,y.sourceCustomEquals.members
        return sourceTermKeyBinaryEqual(m.left,m.right,n.left,n.right,w)
    };return false,false
}
