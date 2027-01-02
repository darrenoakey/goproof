// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala863–882/984–1034 actual selected scalar operator
// ArrayDeque and eager args List, unary/conditional signatures val.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/rt"
)
type sourceParserOpOwner struct{
    self POpApp
    mixin *POpAppMixin
    op *PReserved
    kind int
    args sourcewriterlist.List[PExp]
    signatures sourcewriterlist.List[PTypeSubstitution]
    extra scalachamp.Set[*PDomainType]
    binaryInfer *PDomainType
    binaryExtraNative rt.Set[*PDomainType]
    deque *sourceParserDeque[PTypeSubstitution]
    native *rt.Buffer[PTypeSubstitution]
    invalid bool
    accAmount *PGrouped[*PMaybePairArgument[PLocationAccess,PExp]]
    accLoc PLocationAccess
    accPerm PExp
    heapIn *PReserved
    heapGroup *PGrouped[PResourceAccess]
    access *sourceParserAccessOwner
    mapLiteral *sourceParserMapLiteralOwner
    collectionLiteral *sourceParserCollectionLiteralOwner
    slice *sourceParserSeqSliceOwner
}
func sourceParserSupportedBinary(t PReservedString)bool{
    switch t{
    case PlusObj,PSymOp_MinusObj,ArithDiv,ModObj,Le,Ge,Lt,Gt,OrOr,Iff,EqEq,Ne,WandObj,AndAnd,ImpliesObj,MulObj,DivObj:return true
    default:return sourceParserCollectionBinaryOp(t)
    }
}
func sourceParserSupportedUnary(t PReservedString)bool{return t==Neg||t==NotObj}
func sourceBindParserOp(self POpApp,m *POpAppMixin,op *PReserved,kind int,args ...PExp)bool{
    if !sourcePNodeOwned(self)||m==nil||m.typeSubstitutions_==nil||!m.typeSubstitutions_.IsEmpty()||m.sourceOp!=nil{return false}
    // Original trait deque before subclass eager args Seq.
    deque:=sourceNewParserDeque[PTypeSubstitution]()
    for _,a:=range args{if !sourcePNodeOwned(a){return false}}
    actual:=sourcewriterlist.Literal(args...)
    o:=&sourceParserOpOwner{self:self,mixin:m,op:op,kind:kind,args:actual,deque:deque,native:m.typeSubstitutions_}
    // Original unary val signatures = op.rs.signatures and
    // conditional val signatures after actual args List.
    var known bool
    switch kind{
    case 0:
        // Original eager extraLocalTypeVariables after args.
        if _,collection:=op.Rs().(PCollectionOp);collection{
            if !sourceParserCollectionBinaryOp(op.Rs()){return false}
            infer:=sourceParserCollectionInfVar()
            args:=sourcewriterlist.Literal(infer)
            builder,k:=scalachamp.NewBuilder(sourceParserOpTypeSetOps,scalachamp.SetFactory);if !k{return false}
            if !sourcewriterlist.Forall(args,builder.Add){return false}
            o.extra=builder.Result()
            o.binaryInfer=infer
            o.binaryExtraNative=rt.SetOf(infer) // compatibility projection
        }else{
            o.extra,known=sourceParserOpEmptyExtra();if !known{return false}
            o.binaryExtraNative=rt.EmptySet[*PDomainType]()
        }
        // Binary signatures def, no eager demand.
    case 1:o.signatures,known=sourceParserOperatorSignatures(op.Rs());if !known{return false}
    case 2:o.signatures,known=sourceParserConditionalSignatures();if !known{return false}
    case 3: // field access signature def, no eager demand
    case 4:o.signatures,known=sourceParserOldSignatures();if !known{return false}
    case 5:o.signatures,known=sourceParserInhaleExhaleSignatures();if !known{return false}
    case 6,7,8:
        o.signatures,known=sourceParserOtherHeapSignatures(kind);if !known{return false}
        switch x:=self.(type){
        case *PUnfolding:o.heapIn=x.in
        case *PApplying:o.heapIn=x.in
        case *PAsserting:o.heapIn=x.in
        default:return false
        }
    default:return false
    }
    m.sourceOp=o;return true
}
func sourceParserOpMixin(self POpApp)(*POpAppMixin,*PReserved,int,[]PExp,bool){
    if !sourcePNodeOwned(self){return nil,nil,0,nil,false}
    switch x:=self.(type){
    case *PBinExpImpl:return &x.POpAppMixin,x.op,0,[]PExp{x.left,x.right},true
    case *PMagicWandExp:return &x.POpAppMixin,x.op,0,[]PExp{x.left,x.right},true
    case *PUnExp:return &x.POpAppMixin,x.op,1,[]PExp{x.exp},true
    case *PCondExp:return &x.POpAppMixin,nil,2,[]PExp{x.cond,x.thn,x.els},true
    case *PFieldAccess:return &x.POpAppMixin,x.dot,3,[]PExp{x.rcv},true
    case *POldExp:return &x.POpAppMixin,x.op,4,[]PExp{x.e.Inner()},true
    case *PInhaleExhaleExp:return &x.POpAppMixin,nil,5,[]PExp{x.in,x.ex},true
    case *PUnfolding:return &x.POpAppMixin,x.unfolding,6,[]PExp{x.acc,x.exp},true
    case *PApplying:return &x.POpAppMixin,x.applying,7,[]PExp{x.wand,x.exp},true
    case *PAsserting:return &x.POpAppMixin,x.asserting,8,[]PExp{x.a,x.exp},true
    case *PCurPerm:if !sourcePNodeOwned(x.res){return nil,nil,0,nil,false};return &x.POpAppMixin,x.op,9,[]PExp{x.res.Inner()},true
    case *PAccPred:return &x.POpAppMixin,x.op,11,x.args,true
    case *PRangeSeq:return &x.POpAppMixin,x.l,12,[]PExp{x.low,x.high},true
    case *PLookup:return &x.POpAppMixin,x.l,13,[]PExp{x.base,x.idx},true
    case *PUpdate:return &x.POpAppMixin,x.l,14,[]PExp{x.base,x.key,x.value},true
    case *PSize:return &x.POpAppMixin,x.l,15,[]PExp{x.seq},true
    case *PMaplet:return &x.POpAppMixin,x.a,16,nil,true
    case *PMapDomain:if !sourcePNodeOwned(x.base){return nil,nil,0,nil,false};return &x.POpAppMixin,x.keyword,17,[]PExp{x.base.Inner()},true
    case *PMapRange:if !sourcePNodeOwned(x.base){return nil,nil,0,nil,false};return &x.POpAppMixin,x.keyword,18,[]PExp{x.base.Inner()},true
    case *PSeqSlice:
        args:=[]PExp{x.seq}
        if x.s.IsDefined(){args=append(args,x.s.Get())}
        if x.e.IsDefined(){args=append(args,x.e.Get())}
        return &x.POpAppMixin,x.l,19,args,true
    case *PEmptySeq:return &x.POpAppMixin,x.op,20,nil,true
    case *PEmptySet:return &x.POpAppMixin,x.op,20,nil,true
    case *PEmptyMultiset:return &x.POpAppMixin,x.op,20,nil,true
    case *PExplicitSeq:return &x.POpAppMixin,x.op,21,nil,true
    case *PExplicitSet:return &x.POpAppMixin,x.op,21,nil,true
    case *PExplicitMultiset:return &x.POpAppMixin,x.op,21,nil,true
    case *PEmptyMap:return &x.POpAppMixin,x.op,22,nil,true
    case *PExplicitMap:return &x.POpAppMixin,x.op,23,nil,true
    case *PCall:return &x.POpAppMixin,nil,10,nil,true
    }
    return nil,nil,0,nil,false
}
func sourceParserOpFields(self POpApp)(*sourceParserOpOwner,bool){
    m,op,kind,args,known:=sourceParserOpMixin(self);if !known||m.sourceOp==nil{return nil,false}
    o:=m.sourceOp
    if o.self!=self||o.mixin!=m||o.op!=op||o.kind!=kind{return nil,false}
    if kind!=10&&kind!=16&&kind!=20&&kind!=21&&kind!=23&&!sourceProgramListMatches(o.args,args){return nil,false}
    switch kind{
    case 0:
        if !sourcePNodeOwned(op)||!sourceParserSupportedBinary(op.Rs())||o.signatures.Known()||!o.extra.Valid(){return nil,false}
        if sourceParserCollectionBinaryOp(op.Rs()){
            if o.binaryInfer==nil||o.extra.Len()!=1||o.binaryExtraNative.Len()!=1{return nil,false}
            if _,known:=sourceParserNullaryDomain(o.binaryInfer);!known{return nil,false}
            if !o.extra.Each(func(v *PDomainType)bool{return v==o.binaryInfer}){return nil,false}
        }else if o.binaryInfer!=nil||o.extra.Len()!=0||!o.binaryExtraNative.IsEmpty(){return nil,false}
    case 1:if !sourcePNodeOwned(op)||!sourceParserSupportedUnary(op.Rs())||!o.signatures.Known()||o.extra.Valid(){return nil,false}
    case 2:
        c:=self.(*PCondExp)
        if !o.signatures.Known()||!sourceProgramListMatches(o.signatures,c.signatures)||o.extra.Valid(){return nil,false}
    case 3:
        if !sourcePNodeOwned(op)||o.signatures.Known()||o.extra.Valid(){return nil,false}
    case 4:
        x:=self.(*POldExp)
        if _,known:=sourcePOldFields(x);!known||!o.signatures.Known()||!sourceProgramListMatches(o.signatures,x.signatures)||o.extra.Valid(){return nil,false}
    case 5:
        x:=self.(*PInhaleExhaleExp)
        if !o.signatures.Known()||!sourceProgramListMatches(o.signatures,x.signatures)||o.extra.Valid(){return nil,false}
    case 6,7,8,9:
        if !sourcePNodeOwned(op)||!o.signatures.Known()||o.extra.Valid(){return nil,false}
        switch v:=self.(type){
        case *PUnfolding:if op.Rs()!=UnfoldingObj||o.heapIn!=v.in{return nil,false}
        case *PApplying:if op.Rs()!=ApplyingObj||o.heapIn!=v.in{return nil,false}
        case *PAsserting:if op.Rs()!=AssertingObj||o.heapIn!=v.in{return nil,false}
        case *PCurPerm:if op.Rs()!=PKwOp_PermObj||o.heapGroup!=v.res||!sourceProgramListMatches(o.signatures,v.signatures){return nil,false}
        default:return nil,false
        }
        if kind!=9&&(!sourcePNodeOwned(o.heapIn)||o.heapIn.Rs()!=In||o.heapGroup!=nil){return nil,false}
        if kind==9&&o.heapIn!=nil{return nil,false}
    case 12,13,14,15,17,18:
        if !sourceParserAccessFields(self,o){return nil,false}
    case 16:
        if !sourceParserMapletFields(self.(*PMaplet),o){return nil,false}
    case 19:
        if !sourceParserSeqSliceFields(self.(*PSeqSlice),o){return nil,false}
    case 20,21:
        if !sourceParserCollectionLiteralFields(self,o){return nil,false}
    case 22,23:
        if !sourceParserMapLiteralFields(self,o){return nil,false}
    case 10:
        if _,known:=sourceParserCallStateFields(self.(*PCall));!known||o.args.Known()||o.signatures.Known()||o.extra.Valid(){return nil,false}
    case 11:
        x:=self.(*PAccPred)
        if !sourcePNodeOwned(op)||op.Rs()!=Acc||o.accAmount!=x.amount||!sourcePNodeOwned(o.accAmount)||!o.signatures.Known()||o.extra.Valid()||!sourceProgramListMatches(o.signatures,x.signatures){return nil,false}
        fields,known:=sourceMaybePairFields(o.accAmount.Inner());if !known||!sourcePDelimitedRef(fields.first,o.accLoc)||!sourcePNodeOwned(o.accPerm)||!sourceProgramListMatches(o.args,[]PExp{o.accLoc,o.accPerm}){return nil,false}
        // Validate actual retained eager args without demanding
        // permExp.map or recreating the original default.
        if fields.second.IsDefined(){
            if !sourcePDelimitedRef(fields.second.Get().value,o.accPerm){return nil,false}
        }else{
            p,ok:=o.accPerm.(*PFullPerm);if !ok{return nil,false}
            if _,known:=sourceLiteralSubstitutions(p);!known||!sourcePNodeOwned(p.Keyword())||p.Keyword().Rs()!=Write{return nil,false}
        }
    }
    return o,true
}
func sourceParserOpDequeFields(self POpApp)(*sourceParserOpOwner,bool){
    o,known:=sourceParserOpFields(self)
    if !known||o.invalid||!o.deque.known()||o.native==nil||o.native!=o.mixin.typeSubstitutions_||o.native.Len()!=o.deque.length(){return nil,false}
    for i:=0;i<o.deque.length();i++{
        s:=o.deque.at(i)
        if _,known:=sourceParserSubProductOf(s);!known||s!=o.native.At(i){return nil,false}
    }
    return o,true
}
func sourceParserOpArgs(self POpApp)(sourcewriterlist.List[PExp],bool){
    var no sourcewriterlist.List[PExp]
    o,known:=sourceParserOpFields(self);if !known{return no,false};if o.kind==10{return sourcePCallArgs(self.(*PCall))};if o.kind==16{x:=self.(*PMaplet);return sourcewriterlist.Literal(x.key,x.value),true};if o.kind==20||o.kind==21{return sourceParserCollectionLiteralArgs(o.collectionLiteral)};if o.kind==23{return sourceParserExplicitMapArgs(o.mapLiteral)};return o.args,true
}
func sourceParserOpSignatures(self POpApp)(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    o,known:=sourceParserOpFields(self);if !known{return no,false}
    if o.kind==0{if sourceParserCollectionBinaryOp(o.op.Rs()){return sourceParserCollectionOperatorSignatures(o.op.Rs())};return sourceParserOperatorSignatures(o.op.Rs())}
    if o.kind==3{return sourceParserFieldAccessSignatures(self.(*PFieldAccess))}
    if o.kind==10{return sourceParserCallSignatures(self.(*PCall))}
    if o.kind==22{return sourceParserEmptyMapSignatures(o.mapLiteral.annotation)}
    if o.kind==23{return sourceParserExplicitMapSignatures(o.mapLiteral.group)}
    if o.kind==20{return sourceParserEmptyLiteralSignatures(o.collectionLiteral.kind,o.collectionLiteral.annotation)}
    if o.kind==16{return sourceParserMapletSignatures()}
    return o.signatures,true
}
func sourceParserOpRequirePure(self POpApp)(sourcewriterlist.List[PExp],bool){
    var no sourcewriterlist.List[PExp]
    o,known:=sourceParserOpFields(self);if !known{return no,false}
    if o.kind==4{return o.args,true}
    if o.kind==0{
        token,ok:=o.op.Rs().(POperator);if !ok{return no,false}
        if token.RequirePureArgs(){return o.args,true}
    }
    return sourcewriterlist.Nil[PExp](),true
}
func sourceParserOpAdd(self POpApp,s PTypeSubstitution)bool{
    o,known:=sourceParserOpDequeFields(self);if !known{return false}
    if _,known:=sourceParserSubProductOf(s);!known||!o.deque.append(s){return false}
    o.native.Append(s)
    return true
}
func sourceParserOpClear(self POpApp)bool{
    o,known:=sourceParserOpDequeFields(self);if !known||!o.deque.clear(){return false}
    o.native.Clear()
    return true
}
