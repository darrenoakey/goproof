// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// MemberTyping.scala implementation proof; AdvancedMemberSet.scala collect;
// Implements.scala demanded implementation and MemberResolution.scala receiver context.
package implementation

import (
    "fmt"
    "strings"

    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/info/implementation/resolution"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/deps/scalachamp"
)

// The actual prepared immutable map now supplies source member traversal;
// no external order certificate or fallback is needed for this family.
func newScopedOrdinaryImplementationProof(o *scopedLocalTypingOwner) sourcebase.ScopedEval[*ast.PImplementationProof,[]sourcebase.Message] {
    return func(s *sourcebase.AttributeScope,ip *ast.PImplementationProof) []sourcebase.Message {
        subType := o.SymbTypeIn(s,ip.SubT)
        superType := o.SymbTypeIn(s,ip.SuperT)
        syntax:=o.implements.sourceSyntaxIn(s,subType,superType)
        syntaxLabel,failed:=syntax.ScopedSourceReasonText(func()string{
            return fmt.Sprintf("%v does not implement the interface %v",ip.SubT,ip.SuperT)
        })
        out:=sourceGhostError(ip,syntaxLabel,failed).values()
        if len(out)>0 { return out }
        if itf,ok := o.underlying.UnderlyingTypeIn(s,superType).(*st.InterfaceT); ok && !itf.IsEmpty() && subType!=st.NilType {
            o.demands.RequireIn(s,subType,itf)
        }

        receivers:=st.ScopedSourceMapProofReceiverTypes(ip.MemberProofs,func(m *ast.PMethodImplementationProof)st.Type{
            return o.MiscTypeIn(s,m.Receiver)
        })
        bad:=receivers.ScopedSourceFilterProofReceiverTypes(func(receiver st.Type)bool{return !o.identity.IdenticalIn(s,receiver,subType)})
        // Original error's label is strict: subType render then actual
        // badReceiverTypes.distinct.mkString even when bad is empty.
        prefix:=fmt.Sprintf("The receiver of all methods included in the implementation proof must be %v, ",subType)
        ops,known:=scalachamp.NewOps(scopedProofDemandTypeHash,scopedProofDemandTypeEqual,scopedProofDemandTypeSame)
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual implementation proof Type distinct law"})}
        unique,known:=scalachamp.SourceStrictVectorDistinct(bad.ScopedSourceValues(),ops)
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual implementation proof receiver distinct"})}
        labels:=make([]string,len(unique))
        for i,receiver:=range unique{labels[i]=receiver.String()}
        badSize,known:=bad.ScopedSourceSize()
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual implementation proof bad receiver Vector"})}
        out=sourceGhostError(ip,prefix+"but encountered: "+strings.Join(labels,", "),badSize!=0).values()

        set := o.methodSets.MemberSetIn(s,superType)
        predicates,known:=sourceCollectProofPredicateSpecs(set)
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"implementation proof predicate-spec collection"})}
        var results []property.ScopedSourcePropertyResult
        completed,known:=predicates.Each(func(pred *memberTypingPredicateSpec)bool{
            id := ast.Init(&ast.PIdnUse{Name:pred.name})
            found := scopedActualMemberLookup(o.members.receiverContext(subType).TryNonAddressableMethodLikeLookupIn(s,subType,id)).IsDefined()
            valid := found || memberProofHasPredicateAlias(ip,pred.name)
            results=append(results,property.ScopedSourceFailedProp(func() string {
                return scopedMissingImplementationPredicate(s,o,subType,*pred)
            },!valid))
            return true
        })
        if !known||!completed{panic(scopedReceiverCollectionUnavailable{stage:"actual predicate-spec Vector map"})}
        result:=property.ScopedSourceSuccessProp()
        for _,r:=range results{result=result.And(r)}
        label,failed:=result.ScopedSourceReasonText(func()string{return "Some predicate definitions are missing"})
        return scopedAppendMessages(out,sourceGhostError(ip,label,failed).values())
    }
}

func scopedMissingImplementationPredicate(s *sourcebase.AttributeScope,o *scopedLocalTypingOwner,subType st.Type,pred memberTypingPredicateSpec) string {
    args:=pred.symb.ScopedSourceArgsVector()
    context:=pred.symb.Context()
    argTypes:=st.ScopedSourceMapParameterTypes(args,func(p ast.PParameter)st.Type{
        if context==o.assignability.local{return o.MiscTypeIn(s,p)}
        return context.(scopedIdContext).MiscTypeIn(s,p)
    })
    mkString:=func()string{
        values:=argTypes.ScopedSourceValues()
        names:=make([]string,len(values))
        for i,t:=range values{names[i]=t.String()}
        return strings.Join(names,", ")
    }
    prefix:=fmt.Sprintf("predicate %s is not defined for type %v. ",pred.name,subType)
    either:=fmt.Sprintf("Either declare a predicate 'pred (%v) %s(",subType,pred.name)+mkString()+")' "
    orPrefix:=fmt.Sprintf("or declare a predicate 'pred p(%v",subType)
    size,known:=argTypes.ScopedSourceSize()
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual predicate spec args Type Vector"})}
    comma:=""
    if size!=0{comma=", "}
    forwarding:=comma+mkString()
    return prefix+either+orPrefix+forwarding+")' with some name p and add 'pred "+pred.name+" := p' to the implementation proof."
}

// Both original proof consumers use the actual fresh Tuple2(name,symb)
// in a strict collect result, not a native slice of copied tuple structs.
func sourceCollectProofPredicateSpecs(set scopedMethodSet)(resolution.SourceMemberCollectVector[*memberTypingPredicateSpec],bool){
    return resolution.PrepareSourceMemberCollect(set,
        func(_ string,m st.TypeMember)bool{_,ok:=m.(*st.MPredicateSpec);return ok},
        func(name string,m st.TypeMember)*memberTypingPredicateSpec{
            return &memberTypingPredicateSpec{name:name,symb:m.(*st.MPredicateSpec)}
        })
}
