// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala481–512 actual source unifySequenceWithSubstitutions.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
type sourceTypeCheckerArgData struct{
    actual,fresh PType
    subs sourcewriterlist.List[PTypeSubstitution]
    arg PExp
}
type sourceTypeCheckerUnifyFailure struct{first,second PType;arg PExp}
type sourceTypeCheckerUnifyEither struct{
    self *sourceTypeCheckerUnifyEither
    left *sourceTypeCheckerUnifyFailure
    right sourcewriterlist.List[PTypeSubstitution]
}
func sourceTypeCheckerUnifyLeft(p *sourceTypeCheckerUnifyFailure)*sourceTypeCheckerUnifyEither{
    r:=&sourceTypeCheckerUnifyEither{left:p};r.self=r;return r
}
func sourceTypeCheckerUnifyRight(v sourcewriterlist.List[PTypeSubstitution])*sourceTypeCheckerUnifyEither{
    r:=&sourceTypeCheckerUnifyEither{right:v};r.self=r;return r
}
func sourceTypeCheckerUnifyCurrent(current sourcewriterlist.List[*sourceParserInternalEither],tri *sourceTypeCheckerArgData)(sourcewriterlist.List[*PTypeSubstitutionInternal],*sourceTypeCheckerUnifyEither,bool){
    var no sourcewriterlist.List[*PTypeSubstitutionInternal]
    if !current.Known()||tri==nil{return no,nil,false}
    // Original complete current then separate forall(isLeft).
    allBad:=sourcewriterlist.Forall(current,func(e *sourceParserInternalEither)bool{
        if !e.known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual internal Either.isLeft"})}
        return e.left!=nil
    })
    if allBad{
        badMatch,known:=sourcewriterlist.FindQualified(current,func(e *sourceParserInternalEither)(bool,bool){return e.known()&&e.left!=nil,e.known()})
        if !known||badMatch.IsEmpty(){return no,nil,false} // original empty get failure held
        bad:=badMatch.Get()
        swapped:=&sourceParserInternalSwap{right:bad.left}
        badTypes:=sourceoption.Some(swapped.right).Get()
        return no,sourceTypeCheckerUnifyLeft(&sourceTypeCheckerUnifyFailure{badTypes.first,badTypes.second,tri.arg}),true
    }
    pss,known:=sourcewriterlist.FlatMapOption(current,func(e *sourceParserInternalEither)sourceoption.Option[*PTypeSubstitutionInternal]{
        option,known:=e.toOption();if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual internal Either.toOption"})};return option
    })
    return pss,nil,known
}
func sourceTypeCheckerUnifySequence(rlts sourcewriterlist.List[PTypeSubstitution],args sourcewritervec.SourceWriterEffectVector[*sourceTypeCheckerArgData])(*sourceTypeCheckerUnifyEither,bool){
    if !rlts.Known()||!args.Known(){return nil,false}
    // Original complete initial rlts.map before either for-loop.
    pss,known:=sourcewriterlist.MapQualified(rlts,func(ts PTypeSubstitution)(*PTypeSubstitutionInternal,bool){
        // Actual ts.m implicit PTypeSubstitution.apply(Map): fresh
        // non-generalising constructor with same retained Map owner,
        // then independent default added argument.
        o,k:=sourceParserSubProductOf(ts);if !k{return nil,false}
        var m *PTypeSubstitutionImpl
        if o.positive==nil{m,k=sourceNewEmptyTypeSubstitution(false)}else{m,k=sourceNewParserTypeSubstitution(o.positive,false)}
        if !k{return nil,false}
        return sourceNewParserInternalDefault(m)
    });if !known{return nil,false}
    for i:=0;i<args.Len();i++{
        tri:=args.At(i)
        if tri==nil||!tri.subs.Known()||!sourcePNodeOwned(tri.arg){return nil,false}
        // Actual nested comprehension outer flatMap, each inner
        // strict map fully complete before outer append, no callback replay.
        current,known:=sourcewriterlist.FlatMapSeq(pss,func(ps *PTypeSubstitutionInternal)(sourcewriterlist.List[*sourceParserInternalEither],sourcewritervec.SourceWriterEffectVector[*sourceParserInternalEither],bool){
            l,k:=sourcewriterlist.MapQualified(tri.subs,func(aps PTypeSubstitution)(*sourceParserInternalEither,bool){return sourceParserInternalCompose(ps,aps)})
            return l,sourcewritervec.SourceWriterEffectVector[*sourceParserInternalEither]{},k
        });if !known{return nil,false}
        next,failure,known:=sourceTypeCheckerUnifyCurrent(current,tri);if !known{return nil,false}
        if failure!=nil{return failure,true}
        pss=next
    }
    for i:=0;i<args.Len();i++{
        tri:=args.At(i)
        if tri==nil{return nil,false}
        current,known:=sourcewriterlist.MapQualified(pss,func(ps *PTypeSubstitutionInternal)(*sourceParserInternalEither,bool){
            return sourceParserInternalAdd(ps,tri.actual,tri.fresh)
        });if !known{return nil,false}
        next,failure,known:=sourceTypeCheckerUnifyCurrent(current,tri);if !known{return nil,false}
        if failure!=nil{return failure,true}
        pss=next
    }
    result,known:=sourcewriterlist.MapQualified(pss,sourceParserInternalCollapse);if !known{return nil,false}
    return sourceTypeCheckerUnifyRight(result),true
}
