// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala647–656/765–800 actual selected scalar POpApp
// checkInternal; special resource/call/collection cases held.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/rt"
)
func sourceTypeCheckerOpArgsNonempty(op POpApp)(bool,bool){
    args,known:=sourceParserOpArgs(op);if !known{return false,false}
    k:=true
    result:=sourcewriterlist.Forall(args,func(a PExp)bool{
        subs,known:=sourceParserExpressionSubSeq(a);k=known;return known&&!subs.empty()
    })
    return result,k
}
func sourceTypeCheckerScalarArgData(op POpApp,ltr *PTypeRenaming,rrt *PDomainType,extra sourceoption.Option[PType])(sourcewritervec.SourceWriterEffectVector[*sourceTypeCheckerArgData],bool){
    var no sourcewritervec.SourceWriterEffectVector[*sourceTypeCheckerArgData]
    args,known:=sourceParserOpArgs(op);if !known{return no,false}
    // Original args.indices.map, fresh PArg(i) then substituted
    // into ltr before advancing. Actual Range IndexedSeq Vector.
    indices:=&sourceParserOpIndices{length:args.Len()}
    var values []PType
    for i:=0;i<indices.length;i++{
        v,known:=sourceParserSelectedSubstitute(POpAppObj.PArg(i),ltr);if !known{return no,false}
        values=append(values,v)
    }
    flat,known:=sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[PType](),values);if !known{return no,false}
    // Original independent flat.indices.map (three actual args
    // getter/index demands and one flat(i), strict fresh Tuple4).
    nextIndices:=&sourceParserOpIndices{length:flat.Len()}
    var pairs []*sourceTypeCheckerArgData
    for i:=0;i<nextIndices.length;i++{
        first,known:=sourceParserOpArgs(op);if !known{return no,false}
        a,known:=sourcewriterlist.At(first,i);if !known{return no,false}
        actual:=a.Typ()
        fresh:=flat.At(i)
        second,known:=sourceParserOpArgs(op);if !known{return no,false}
        b,known:=sourcewriterlist.At(second,i);if !known{return no,false}
        distinct,known:=sourceParserTypeSubsDistinct(b);if !known{return no,false}
        subs,known:=distinct.toSeq();if !known{return no,false}
        third,known:=sourceParserOpArgs(op);if !known{return no,false}
        arg,known:=sourcewriterlist.At(third,i);if !known{return no,false}
        pairs=append(pairs,&sourceTypeCheckerArgData{actual,fresh,subs,arg})
    }
    vector,known:=sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[*sourceTypeCheckerArgData](),pairs);if !known{return no,false}
    // Actual match after complete indexed argData map. None is
    // canonical Nil; Some constructs shared companion identity, fresh List and tuple.
    if !extra.Known()||rrt==nil{return no,false}
    suffix:=sourcewriterlist.Nil[*sourceTypeCheckerArgData]()
    if extra.IsDefined(){
        t:=extra.Get()
        id:=PTypeSubstitutionObj.Id()
        if _,known:=sourceParserEmptySubstitutionOwnerOf(id);!known{return no,false}
        subs:=sourcewriterlist.Literal(id)
        tuple:=&sourceTypeCheckerArgData{t,rrt,subs,op}
        suffix=sourcewriterlist.Literal(tuple)
    }
    if suffix.IsEmpty(){return vector,true}
    // Actual Vector ++ actual nonempty List (fitting source Vector).
    // Physical wider backing is explicitly held.
    if vector.Len()+suffix.Len()>32{return no,false}
    var combined []*sourceTypeCheckerArgData
    for i:=0;i<vector.Len();i++{combined=append(combined,vector.At(i))}
    if !sourcewriterlist.Forall(suffix,func(v *sourceTypeCheckerArgData)bool{combined=append(combined,v);return true}){return no,false}
    return sourcewritervec.BuildFrom(vector,combined)
}
func sourceTypeCheckerScalarOpRecovery(op POpApp,rlts sourcewriterlist.List[PTypeSubstitution],rrt *PDomainType)bool{
    if !sourceParserOpClear(op){return false}
    mapped,known:=sourcewriterlist.MapQualified(rlts,func(s PTypeSubstitution)(PType,bool){
        return sourceParserSelectedSubstitute(rrt,s)
    });if !known{return false}
    // Original strict distinct of mapped result types, source hash/equal.
    ops,known:=scalachamp.NewOps(sourceParserSubLeafHash,sourceParserSelectedTypeEqual,func(a,b PType)(bool,bool){
        if !sourceParserSubLeafKnown(a)||!sourceParserSubLeafKnown(b){return false,false}
        return a==b,true
    });if !known{return false}
    seen,known:=scalachamp.NewSourceDistinctSet(ops);if !known{return false}
    ts,known:=sourcewriterlist.DistinctQualified(mapped,seen.Add);if !known{return false}
    if ts.Len()==1{
        found,known:=sourcewriterlist.FindQualified(rlts,func(s PTypeSubstitution)(bool,bool){
            // Original _.contains(rrt) delegates string name to get.
            v,k:=sourceParserSubstitutionGet(s,rrt.Domain().Name());return k&&!v.IsEmpty(),k
        });if !known||found.IsEmpty(){return false}
        if !sourceParserOpAdd(op,found.Get()){return false}
        op.SetTyp(sourcewriterlist.Head(ts));return true
    }
    op.SetTyp(NewPUnknown());return true
}
func sourceTypeCheckerCheckScalarOp(x *TypeChecker,op POpApp,extra sourceoption.Option[PType])bool{
    o,known:=sourceParserOpDequeFields(op);if !known{return false}
    if o.deque.length()!=0{return true}
    args,known:=sourceParserOpArgs(op);if !known{return false}
    if !sourcewriterlist.Forall(args,func(a PExp)bool{return sourceTypeCheckerCheckSimpleInternal(x,a)}){return false}
    again,known:=sourceParserOpArgs(op);if !known{return false}
    k:=true
    nestedTypeError:=!sourcewriterlist.Forall(again,func(a PExp)bool{
        valid,known:=sourceParserSubLeafValid(a.Typ());k=known;return known&&valid
    })
    if !k{return false}
    if !nestedTypeError{
        pure,known:=sourceParserOpRequirePure(op);if !known{return false}
        if !sourcewriterlist.Forall(pure,func(a PExp)bool{
            typ:=a.Typ()
            if !sourceParserSubLeafKnown(typ){return false}
            if !typ.IsPure(){
                return sourceTypeCheckerIssueSimpleError(x,op,a,func()(string,bool){return "argument is not pure",true})
            }
            return true
        }){return false}
        // Actual selected PCall extractor/resolution before other
        // mutually exclusive cases; preserve updated nested flag
        // and actual explicit return Option through later argData.
        if call,ok:=op.(*PCall);ok{
            nested,ret,k:=sourceTypeCheckerCallPrefix(x,call,nestedTypeError,extra)
            if !k{return false}
            nestedTypeError,extra=nested,ret
        }
        // Actual selected special FieldAccess diagnostic branch
        // after independent argument validity and purity passes.
        if field,ok:=op.(*PFieldAccess);ok{
            ref:=field.FieldIdnref()
            all,known:=sourceIdnUseDecls(ref);if !known{return false}
            if all.IsEmpty(){
                if !sourceTypeCheckerIssueSimpleError(x,op,ref,func()(string,bool){return "undeclared field `"+ref.Name()+"`",true}){return false}
            }else{
                selected,known:=sourceIdnUseDecl(ref);if !known{return false}
                if selected.IsEmpty(){
                    if !sourceTypeCheckerIssueSimpleError(x,op,ref,func()(string,bool){return "ambiguous field `"+ref.Name()+"`",true}){return false}
                }
            }
        }
        if handled,k:=sourceTypeCheckerOtherHeapSpecial(x,op);handled&&!k{return false}
        if acc,ok:=op.(*PAccPred);ok{if !sourceTypeCheckerAccPredSpecial(x,acc){return false}}
        if empty,ok:=op.(PEmptyCollectionLiteral);ok{
            typ:=empty.PElementType()
            valid,known:=sourceParserSubLeafValid(typ);if !known{return false}
            if !valid&&!sourceTypeCheckerCheckType(x,empty.PElementType()){return false}
        }
        if empty,ok:=op.(*PEmptyMap);ok{if !sourceTypeCheckerEmptyMapSpecial(x,empty){return false}}
        // Scalar/Old/InhaleExhale original default; other special
        // resource/call branches still held.
    }
    signatures,known:=sourceParserOpSignatures(op);if !known{return false}
    if signatures.IsEmpty(){return true}
    all,known:=sourceTypeCheckerOpArgsNonempty(op);if !known{return false}
    if !all||nestedTypeError{return true}
    scope,known:=sourceParserOpLocalScope(op);if !known{return false}
    ltr,known:=sourceParserFreshTypeSubstitutionPTVs(scope);if !known{return false}
    againSignatures,known:=sourceParserOpSignatures(op);if !known{return false}
    rlts,known:=sourcewriterlist.MapQualified(againSignatures,func(ts PTypeSubstitution)(PTypeSubstitution,bool){
        return sourceTypeCheckerRefreshWith(ts,ltr)
    });if !known{return false}
    raw,known:=sourceParserSelectedSubstitute(POpAppObj.PRes(),ltr);if !known{return false}
    rrt,ok:=raw.(*PDomainType);if !ok{return false}
    if rlts.IsEmpty(){return sourceTypeCheckerScalarOpRecovery(op,rlts,rrt)}
    all,known=sourceTypeCheckerOpArgsNonempty(op);if !known{return false}
    if !all||nestedTypeError{return sourceTypeCheckerScalarOpRecovery(op,rlts,rrt)}
    argData,known:=sourceTypeCheckerScalarArgData(op,ltr,rrt,extra);if !known{return false}
    unified,known:=sourceTypeCheckerUnifySequence(rlts,argData);if !known||unified==nil||unified.self!=unified{return false}
    if unified.left!=nil{
        state,k:=sourceParserOpDequeFields(op);if !k{return false}
        // Actual mismatch diagnostic original PType.pretty is
        // not yet qualified; do not publish semantic success.
        if state.deque.length()==0{return false}
        return false // original .toOption.get failure held
    }
    if !unified.right.Known(){return false}
    // Original Either.toOption.get then List addAll unknownSize
    // => each actual ArrayDeque.addOne in source order.
    option:=sourceoption.Some(unified.right)
    if !sourcewriterlist.Forall(option.Get(),func(s PTypeSubstitution)bool{return sourceParserOpAdd(op,s)}){return false}
    ts,known:=sourceParserTypeSubsDistinct(op);if !known{return false}
    if ts.length()==1{
        one,known:=ts.head();if !known{return false}
        typ,known:=sourceParserSelectedSubstitute(rrt,one);if !known{return false}
        op.SetTyp(typ);return true
    }
    op.SetTyp(rrt);return true
}
func sourceParserSelectedGround(t PType)(bool,bool){
    if !sourceParserSubLeafKnown(t){return false,false}
    if _,ok:=sourceParserCollectionClass(t);ok{return sourceParserCollectionForall(t,sourceParserSelectedGround)}
    if d,ok:=t.(*PDomainType);ok{return sourceParserPopulatedDomainGround(d)}
    _,known:=sourceParserSimpleTypeTag(t);return known,known
}
func sourceParserOpForce(op POpApp,s PTypeSubstitution)bool{
    // Actual PCall override computes ts by domainTypeRenaming
    // match before invoking the original POpApp super force.
    if call,ok:=op.(*PCall);ok{
        state,known:=sourceParserCallStateFields(call);if !known{return false}
        option:=state.renaming
        if option.IsDefined(){
            rename:=option.Get()
            domain,known:=sourceParserDomainCallSubstitution(rename,s);if !known{return false}
            // Original fresh Some(s3) assignment before values fold.
            if !sourceParserCallSetDomainSub(call,sourceoption.Some(domain)){return false}
            next,known:=sourceParserDomainCallForceFold(rename,s);if !known{return false}
            s=next
        }
    }
    // Actual original deque.clear then += ts, then independent
    // type substitution and ground assert before args.foreach.
    if !sourceParserOpClear(op)||!sourceParserOpAdd(op,s){return false}
    typ,known:=sourceParserSelectedSubstitute(op.Typ(),s);if !known{return false}
    op.SetTyp(typ)
    ground,known:=sourceParserSelectedGround(op.Typ());if !known{return false}
    rt.Assert(ground,nil)
    args,known:=sourceParserOpArgs(op);if !known{return false}
    return sourcewriterlist.Forall(args,func(a PExp)bool{return sourceSimpleExpressionForce(a,s)})
}
