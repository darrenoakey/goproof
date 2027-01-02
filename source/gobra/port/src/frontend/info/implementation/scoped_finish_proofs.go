// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// GhostMemberTyping.scala:205-end. Scoped replacement donor; do not publish
// alongside the old provisional wellImplementationProofs implementation.
package implementation

import (
    "fmt"
    "strings"

    ast "gobra-direct/ast/frontend"
    inf "gobra-direct/frontend/info"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/info/implementation/resolution"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
)

type scopedLocalImplProof struct {
    sub st.Type
    itf *st.InterfaceT
    alias, methods []string
}

func newScopedLocalImplementationProofs(o *scopedLocalTypingOwner, root *ast.PPackage) *sourcebase.ScopedOwnerLazy[[]*scopedLocalImplProof] {
    return sourcebase.NewScopedOwnerLazy(o.ownerMonitor,func(s *sourcebase.AttributeScope) []*scopedLocalImplProof {
        // Source collects the direct declaration vector completely before
        // its flatMap calls SymbType and underlyingType on each proof.
        var implementations []*ast.PImplementationProof
        for _,program:=range root.Programs.Values(){
            for _,decl:=range program.Declarations.Values(){
                if ip,ok:=decl.(*ast.PImplementationProof);ok{implementations=append(implementations,ip)}
            }
        }
        var out []*scopedLocalImplProof
        for _,ip:=range implementations{
            sub:=o.SymbTypeIn(s,ip.SubT)
            super:=o.underlying.UnderlyingTypeIn(s,o.SymbTypeIn(s,ip.SuperT))
            itf,ok:=super.(*st.InterfaceT)
            if sub==st.UnknownType||!ok{continue}
            proof:=&scopedLocalImplProof{sub:sub,itf:itf}
            for _,alias:=range ip.Alias.Values(){proof.alias=append(proof.alias,alias.Left.Name)}
            for _,method:=range ip.MemberProofs.Values(){proof.methods=append(proof.methods,method.Id.Name)}
            out=append(out,proof)
        }
        return out
    })
}

type scopedFinishPair struct { impl *st.MethodImpl; spec *st.MethodSpec }
type scopedFinishGroup struct {
    demand scopedImplementationDemand
    proofs scalachamp.Set[*scopedFinishProofBody]
}
type scopedFinishProofOrderUnavailable struct { stage string }
func (e scopedFinishProofOrderUnavailable) Error() string { return "unresolved pinned finish-proof collection order: "+e.stage }

func newScopedFinishImplementationProofs(t *TypeInfoImpl,o *scopedLocalTypingOwner, root *ast.PPackage, main bool) scopedFinishImplementationProofs {
    if t==nil || o==nil || root==nil { util.Violation("incomplete finish proof owner") }
    unavailable:=func(stage string) { panic(scopedFinishProofOrderUnavailable{stage:stage}) }
    return func(s *sourcebase.AttributeScope) (SourceMissingProofVector,[]sourcebase.Message,bool) {
        if !main { return SourceMissingProofVector{},sourcebase.NoMessages(),false }
        // Source getTransitiveTypeInfos() once; the same actual Set
        // drives required, guaranteed and provided proof flatMaps.
        owners,_,known:=scopedTransitiveOwnerSet(t,o.cacheGeneration,true)
        if !known{unavailable("transitive proof owner order")}
        requiredSet,ok:=scopedPreparedFinishRequiredDiff(owners,o.cacheGeneration)
        if !ok{unavailable("transitive required minus guaranteed")}
        if requiredSet.Len()==0{return SourceMissingProofVector{},sourcebase.NoMessages(),false}
        provided,ok:=scopedPreparedProvidedProofsIn(s,owners,o.cacheGeneration)
        if !ok{unavailable("transitive provided proof products")}
        required,known:=requiredSet.Elements()
        if !known{unavailable("required implementation toVector")}

        var grouped []scopedFinishGroup
        for _,demand:=range required{
            bodies,known:=scopedPreparedProvidedProofBodies(provided,demand)
            if !known{unavailable("grouped provided proof collect")}
            grouped=append(grouped,scopedFinishGroup{demand:demand.demand,proofs:bodies})
        }
        // groupedProofs2 is lazy in Scala and cannot precede this branch.
        var firstMultiples []scopedFinishGroup
        for _, g:=range grouped {
            if g.proofs.Len()>1 {firstMultiples=append(firstMultiples,g)}
        }
        if len(firstMultiples)>0 {
            first:=firstMultiples[0]
            return SourceMissingProofVector{},sourceGhostError(first.demand.itf.Decl(),
                fmt.Sprintf("There is more than one proof for type %v implementing an interface",first.demand.sub),true).values(),false
        }
        member:=func(t st.Type,n string)ast.SourceAstOption[*resolution.SourceMemberPathPair]{
            v,known:=o.methodSets.MemberSetIn(s,t).PrepareLookupWithSourcePath(n)
            if !known{unavailable("finish getMember lookup")}
            return v
        }
        // groupedProofs2's lazy fold starts with the original generic
        // immutable Map.empty, only after the first multiple-proof check.
        groupedMap,known:=scopedPreparedFinishEmptyGrouped()
        if !known{unavailable("grouped method proof map empty")}
        for _, g:=range grouped {
            if g.proofs.Len()==0 { continue }
            selected,known:=g.proofs.Elements()
            if !known||len(selected)!=1{unavailable("grouped proof body head")}
            var entries []scopedPreparedFinishXEntry
            for _, name:=range selected[0].methods {
                m:=member(g.demand.sub,name)
                i:=member(g.demand.itf,name)
                // Original outer Tuple2 is constructed after both lookups.
                pair:=&struct{left,right ast.SourceAstOption[*resolution.SourceMemberPathPair]}{m,i}
                if pair.left.IsEmpty(){continue}
                impl,okI:=pair.left.Get().Member().(*st.MethodImpl)
                if !okI||pair.right.IsEmpty(){continue}
                spec,okS:=pair.right.Get().Member().(*st.MethodSpec)
                if okS {
                    entries=append(entries,scopedPreparedFinishXEntry{
                        pair:&scopedFinishPair{impl,spec},
                        demand:&scopedProofDemandTuple{demand:g.demand},
                    })
                }
            }
            // Exact x.toMap, res.keySet ++ x.keySet, Map.from, tuple products.
            groupedMap,ok=scopedPreparedFinishGroupedStep(groupedMap,entries)
            if !ok { unavailable("grouped method proof map") }
        }
        // Source groupedProofs2.toVector.collect observes this actual
        // immutable Map's entry traversal, not a name or insertion list.
        var multiples []scopedPreparedFinishGroupBinding
        if !groupedMap.Each(func(e scalachamp.MapEntry[*scopedFinishPair,[]*scopedProofDemandTuple])bool{
            if len(e.Value)>1{multiples=append(multiples,scopedPreparedFinishGroupBinding{pair:e.Key,proves:e.Value})}
            return true
        }){unavailable("grouped method proof multiples traversal")}
        if len(multiples)>0 {
            first:=multiples[0].pair.impl
            // Actual source context.getTypeInfo.regular, on the same
            // request and owning published TypeInfo, without an unbound
            // foreign RegularIn interface or legacy Entity fallback.
            context,known:=first.Context().(interface{GetTypeInfo() inf.TypeInfo})
            if !known{unavailable("grouped proof regular context")}
            owner,known:=context.GetTypeInfo().(*TypeInfoImpl)
            if !known||!owner.ScopedTypeInfoReadyFor(o.cacheGeneration,nil){unavailable("grouped proof regular owner")}
            rep:=owner.requireScopedOwner().EntityIn(s,first.Decl.Id)
            names:=make([]string,0,len(multiples))
            for _, e:=range multiples { names=append(names,e.pair.impl.Decl.Id.Name) }
            return SourceMissingProofVector{},sourceGhostError(scopedFinishRegularRep(rep),"There is more than one proof for "+strings.Join(names,", ")+".",true).values(),false
        }

        var messages []sourcebase.Message
        for _, g:=range grouped {
            if g.proofs.Len()>0 { continue }
            set:=o.methodSets.MemberSetIn(s,g.demand.itf)
            preds,known:=sourceCollectProofPredicateSpecs(set)
            if !known{unavailable("inferred proof predicate specs")}
            var results []property.ScopedSourcePropertyResult
            completed,known:=preds.Each(func(pred *memberTypingPredicateSpec)bool{
                found:=scopedActualMemberLookup(o.members.receiverContext(g.demand.sub).
                    TryNonAddressableMethodLikeLookupIn(s,g.demand.sub,ast.Init(&ast.PIdnUse{Name:pred.name}))).IsDefined()
                results=append(results,property.ScopedSourceFailedProp(func() string {
                    return scopedMissingImplementationPredicate(s,o,g.demand.sub,*pred)
                },!found))
                return true
            })
            if !known||!completed{unavailable("actual inferred predicate Vector map")}
            // Original strict predicate map finishes before bigAnd's fold.
            result:=property.ScopedSourceSuccessProp()
            for _,r:=range results{result=result.And(r)}
            label,failed:=result.ScopedSourceReasonText(func() string {
                return fmt.Sprintf("The code requires that %v implements the interface %v. An implementation proof cannot be inferred because predicate definitions are missing.",g.demand.sub,g.demand.itf)
            })
            messages=scopedAppendMessages(messages,sourceGhostError(root,label,failed).values())
        }
        if len(messages)>0 { return SourceMissingProofVector{},messages,false }

        pairs,ok:=scopedPreparedFinishRequiredPairs(requiredSet,func(tuple *scopedProofDemandTuple)([]*scopedFinishPair,bool){
            g:=tuple.demand
            set:=o.methodSets.MemberSetIn(s,g.itf)
            // Original collect completes before superMethNames.flatMap
            // starts getMember calls on the implementation type.
            type namedSpec struct{name string;spec *st.MethodSpec}
            collected,known:=resolution.PrepareSourceMemberCollect(set,
                func(_ string,m st.TypeMember)bool{_,ok:=m.(*st.MethodSpec);return ok},
                func(name string,m st.TypeMember)*namedSpec{return &namedSpec{name,m.(*st.MethodSpec)}})
            if !known{unavailable("required interface method specs")}
            var specs []*scopedFinishPair
            completed,known:=collected.Each(func(entry *namedSpec)bool{
                o:=member(g.sub,entry.name)
                if !o.IsEmpty(){if impl,ok:=o.Get().Member().(*st.MethodImpl);ok{specs=append(specs,&scopedFinishPair{impl,entry.spec})}}
                return true
            })
            if !known||!completed{unavailable("actual required interface methods flatMap")}
            return specs,true
        })
        if !ok { unavailable("required method pair set") }
        pairVector,known:=pairs.Elements()
        if !known{unavailable("required method pair toVector")}
        for _, p:=range pairVector {
            if p.spec.Spec.Spec.TerminationMeasures.Len()>0 && p.impl.Decl.Spec.TerminationMeasures.Len()==0 {
                messages=scopedAppendMessages(messages,sourceGhostError(p.impl.Decl.Spec,
                    "This method tries to implement a terminating interface method, but it does not provide a termination measure.",true).values())
            }
        }
        if len(messages)>0 { return SourceMissingProofVector{},messages,false }

        missingPairs,ok:=scopedPreparedFinishMissingPairs(pairs,groupedMap)
        if !ok { unavailable("filtered missing pair set") }
        missingVector,known:=missingPairs.Elements()
        if !known{unavailable("missing method pair toVector")}
        var missing []*sourceMissingProofTuple
        sourceInput:=util.SourceWriterVectorFromMappedResult(ast.SourceCanonicalVector0Reference(),missingVector)
        for i:=0;i<sourceInput.Len();i++{
            p:=sourceInput.At(i)
            rec:=scopedFinishReceiverSyntax(p.impl.Decl.Receiver)
            ctx:=p.impl.Context()
            var typ st.Type
            if ctx==o.assignability.local { typ=o.SymbTypeIn(s,rec) } else { typ=ctx.(scopedSymbolContext).SymbTypeIn(s,rec) }
            specCtx:=p.spec.Context()
            var itf *st.InterfaceT
            // Do not call legacy MethodSpec.ItfType(), which reaches the
            // unscoped context; this is the same live InterfaceSymbType memo.
            if specCtx==o.assignability.local { itf=o.InterfaceSymbTypeIn(s,p.spec.ItfDef) } else {
                itf=specCtx.(interface{ InterfaceSymbTypeIn(*sourcebase.AttributeScope,*ast.PInterfaceType) *st.InterfaceT }).InterfaceSymbTypeIn(s,p.spec.ItfDef)
            }
            missing=append(missing,&sourceMissingProofTuple{fields:inf.MissingImplProof{Typ:typ,Itf:itf,Impl:p.impl,Spec:p.spec}})
        }
        return sourceMissingProofMapped(missing),nil,true
    }
}

func scopedFinishReceiverSyntax(n ast.PReceiver) ast.PMethodRecvType {
    switch x:=n.(type) {
    case *ast.PNamedReceiver: return x.Typ
    case *ast.PUnnamedReceiver: return x.Typ
    default: util.Violation("unexpected method receiver"); return nil
    }
}

func scopedFinishRegularRep(v st.Entity) ast.PNode {
    if r,ok:=v.(st.Regular); ok { return r.Rep() }
    util.Violation("found non-regular entity")
    return nil
}
