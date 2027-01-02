// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala930–1514 selected primary expression/statement child
// fields, actual marked quantifier List and actual trigger receiver.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func(x *PPairArgument[T,U])sourceResolverChildFields(emit func(PNode)bool)bool{
    if !sourcePNodeOwned(x){return false}
    return sourcePNodeSelectedValue(x.first,emit)&&emit(x.c)&&sourcePNodeSelectedValue(x.second,emit)
}
func sourceResolverFixedChildren(n PNode,emit func(PNode)bool)(recognized,known bool){
    switch x:=n.(type){
    case *PDecreasesTuple,*PDecreasesWildcard,*PDecreasesStar:
        o,known:=sourcePDecreasesFields(n.(PDecreasesClause));if !known{return true,false}
        if o.tuple!=nil{if !emit(o.tuple){return true,false}}else{if !emit(o.token){return true,false}}
        if _,star:=n.(*PDecreasesStar);star{return true,true}
        if o.condition.IsDefined(){p:=o.condition.Get();return true,emit(p.keyword)&&emit(p.exp)}
        return true,true
    case *PRefute:o,k:=sourcePRefuteFields(x);return true,k&&emit(o.keyword)&&emit(o.exp)
    case *PPredicateInstance:o,k:=sourcePPredicateInstanceFields(x);return true,k&&emit(o.marker)&&emit(o.id)&&emit(o.args)
    case *PIf:return true,sourcePIfChildFields(x,emit)
    case *PPackageWand:return true,sourcePPackageWandChildren(x,emit)
    case *PQuasihavoc,*PQuasihavocall:return true,sourceParserHavocChildren(n.(PStmt),emit)
    case *POldExp:return true,sourcePOldChildFields(x,emit)
    case *PDomainType:return true,sourceParsedDomainTypeChildFields(x,emit)
    case *PFunctionType:return true,sourceParsedFunctionTypeChildFields(x,emit)
    case *PAnnotatedExp:return true,emit(x.annotation)&&emit(x.e)
    case *PBinExpImpl:return true,emit(x.Left())&&emit(x.Op())&&emit(x.Right())
    case *PMagicWandExp:return true,emit(x.Left())&&emit(x.wand)&&emit(x.Right())
    case *PUnExp:return true,emit(x.op)&&emit(x.exp)
    case *PCondExp:return true,emit(x.cond)&&emit(x.q)&&emit(x.thn)&&emit(x.c)&&emit(x.els)
    case *PResultLit:return true,emit(x.result)
    case *PBoolLit:return true,emit(x.keyword)
    case *PNullLit:return true,emit(x.keyword)
    case *PNoPerm:return true,emit(x.keyword)
    case *PFullPerm:return true,emit(x.keyword)
    case *PWildcard:return true,emit(x.keyword)
    case *PEpsilon:return true,emit(x.keyword)
    case *PUnfolding:return true,emit(x.unfolding)&&emit(x.acc)&&emit(x.in)&&emit(x.exp)
    case *PApplying:return true,emit(x.applying)&&emit(x.wand)&&emit(x.in)&&emit(x.exp)
    case *PAsserting:return true,emit(x.asserting)&&emit(x.a)&&emit(x.in)&&emit(x.exp)
    case *PInhaleExhaleExp:return true,emit(x.l)&&emit(x.in)&&emit(x.c)&&emit(x.ex)&&emit(x.r)
    case *PCurPerm:return true,emit(x.op)&&emit(x.res)
    case *PAccPred:return true,emit(x.op)&&emit(x.amount)
    case *PTrigger:
        o,k:=sourcePTriggerFields(x);return true,k&&emit(o.group)
    case *PPermTrigger:return true,emit(x.accessRes)
    case *PForall,*PExists:
        o,k:=sourcePQuantifierFields(n.(PQuantifier));if !k{return true,false}
        return true,emit(o.keyword)&&emit(o.vars)&&emit(o.colon)&&sourcewriterlist.Forall(o.triggers,func(t *PTrigger)bool{return emit(t)})&&emit(o.body)
    case *PForPerm:
        o,k:=sourcePQuantifierFields(x);if !k{return true,false}
        return true,emit(o.keyword)&&emit(o.vars)&&emit(o.permTrigger)&&emit(o.colon)&&emit(o.body)
    case *PSeqSlice:
        o,k:=sourceParserOpFields(x);if !k||o.kind!=19{return true,false}
        v:=o.slice
        if !emit(v.seq)||!emit(v.l){return true,false}
        if v.s.IsDefined()&&!emit(v.s.Get()){return true,false}
        if !emit(v.d){return true,false}
        if v.e.IsDefined()&&!emit(v.e.Get()){return true,false}
        return true,emit(v.r)
    case *PEmptySeq,*PEmptySet,*PEmptyMultiset:
        o,k:=sourceParserOpFields(n.(POpApp));if !k||o.kind!=20{return true,false}
        v:=o.collectionLiteral
        if !emit(o.op){return true,false}
        if v.annotation.IsDefined()&&!emit(v.annotation.Get()){return true,false}
        return true,emit(v.group)
    case *PEmptyMap:
        o,k:=sourceParserOpFields(x);if !k||o.kind!=22{return true,false}
        v:=o.mapLiteral
        if !emit(o.op){return true,false}
        if v.annotation.IsDefined()&&!emit(v.annotation.Get()){return true,false}
        return true,emit(v.group)
    case *PRangeSeq:if _,k:=sourceParserOpFields(x);!k{return true,false};return true,emit(x.l)&&emit(x.low)&&emit(x.ds)&&emit(x.high)&&emit(x.r)
    case *PLookup:if _,k:=sourceParserOpFields(x);!k{return true,false};return true,emit(x.base)&&emit(x.l)&&emit(x.idx)&&emit(x.r)
    case *PUpdate:if _,k:=sourceParserOpFields(x);!k{return true,false};return true,emit(x.base)&&emit(x.l)&&emit(x.key)&&emit(x.a)&&emit(x.value)&&emit(x.r)
    case *PSize:if _,k:=sourceParserOpFields(x);!k{return true,false};return true,emit(x.l)&&emit(x.seq)&&emit(x.r)
    case *PExplicitSeq:if _,k:=sourceParserOpFields(x);!k{return true,false};return true,emit(x.op)&&emit(x.callArgs)
    case *PExplicitSet:if _,k:=sourceParserOpFields(x);!k{return true,false};return true,emit(x.op)&&emit(x.callArgs)
    case *PExplicitMultiset:if _,k:=sourceParserOpFields(x);!k{return true,false};return true,emit(x.op)&&emit(x.callArgs)
    case *PExplicitMap:if _,k:=sourceParserOpFields(x);!k{return true,false};return true,emit(x.op)&&emit(x.callArgs)
    case *PMaplet:if _,k:=sourceParserOpFields(x);!k{return true,false};return true,emit(x.key)&&emit(x.a)&&emit(x.value)
    case *PMapDomain:if _,k:=sourceParserOpFields(x);!k{return true,false};return true,emit(x.keyword)&&emit(x.base)
    case *PMapRange:if _,k:=sourceParserOpFields(x);!k{return true,false};return true,emit(x.keyword)&&emit(x.base)
    case *PAnnotatedStmt:return true,emit(x.annotation)&&emit(x.stmt)
    case *PFold:return true,emit(x.fold)&&emit(x.e)
    case *PUnfold:return true,emit(x.unfold)&&emit(x.e)
    case *PExhale:return true,emit(x.exhale)&&emit(x.e)
    case *PAssert:return true,emit(x.assert)&&emit(x.e)
    case *PAssume:return true,emit(x.assume)&&emit(x.e)
    case *PInhale:return true,emit(x.inhale)&&emit(x.e)
    case *PApplyWand:return true,emit(x.apply_)&&emit(x.e)
    case *PWhile:return true,emit(x.keyword)&&emit(x.cond)&&emit(x.invs)&&emit(x.body)
    case *PGoto:return true,emit(x.goto_)&&emit(x.target)
    case *PSkip:return true,true // actual empty first-list product
    case *PLabel:
        o,k:=sourcePLabelFields(x);return true,k&&emit(x.label)&&emit(x.idndef)&&emit(o.invs)
    case *PElse:return true,emit(x.k)&&emit(x.els)
    case *PLet:
        _,known:=sourcePLetFields(x);return true,known&&emit(x.l)&&emit(x.variable)&&emit(x.eq)&&emit(x.exp)&&emit(x.in)&&emit(x.nestedScope)
    case *PLetNestedScope:
        _,known:=sourcePLetScopeFields(x);return true,known&&emit(x.body)
    case *PSeqType:return true,emit(x.seq)&&emit(x.elementType)
    case *PSetType:return true,emit(x.set)&&emit(x.elementType)
    case *PMultisetType:return true,emit(x.multiset)&&emit(x.elementType)
    case *PMapType:return true,emit(x.map_)&&emit(x.typ)
    case *PNewExp:
        o,k:=sourcePNewExpFields(x);if !k{return true,false}
        // Actual retained source group itself is the PNode child,
        // never the separately projected native Either wrapper.
        return true,emit(o.keyword)&&emit(o.actual)
    default:return false,false
    }
}
