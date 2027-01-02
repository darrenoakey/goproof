// Source: resolution/MemberResolution.scala:151-208 at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/sourcebase"
)

// Technical unavailability cannot be cached as an empty member set or
// reported as an original Gobra diagnostic. Panic interrupts the unpublished
// request; ScopedOwnerLazy and ScopedCachedAttribute do not publish failures.
type scopedReceiverCollectionUnavailable struct { stage string }
func (e scopedReceiverCollectionUnavailable) Error() string {
    return "unavailable prepared receiver collection: "+e.stage
}

type scopedReceiverSets struct {
	// Bound once to the actual generation before the owner is published.
	preparedNameDomain *resolution.PreparedMemberNameDomain[st.TypeMember]
	root *ast.PPackage
	context st.ContextualTypeContext
	def sourcebase.ScopedEval[ast.PDefLikeId,st.Entity]
	misc sourcebase.ScopedEval[ast.PMisc,st.Type]
	builtinDefined func(*sourcebase.AttributeScope,st.BuiltInMemberTag,[]st.Type) bool
	methods *sourcebase.ScopedOwnerLazy[scopedPreparedReceiverMap]
	predicates *sourcebase.ScopedOwnerLazy[scopedPreparedReceiverMap]
	builtinMethods *sourcebase.ScopedOwnerLazy[[]st.BuiltInMethodLike]
	builtinPredicates *sourcebase.ScopedOwnerLazy[[]st.BuiltInMethodLike]
	set *sourcebase.ScopedCachedAttribute[st.Type,*resolution.PreparedAdvancedMemberSet[st.TypeMember]]
}

func newScopedReceiverSets(r *scopedReceiverSets,monitor *sourcebase.AttributeNode) *scopedReceiverSets {
    // The existing source lazy receiver maps publish only the completed
    // prepared typed map. No second cache and no ordinary-map fallback.
    r.methods=sourcebase.NewScopedOwnerLazy(monitor,func(s *sourcebase.AttributeScope) scopedPreparedReceiverMap {
        groups,_,known:=r.prepareReceiverMethodsIn(s)
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"receiverMethodSetMap"})}
        return groups
    })
    r.predicates=sourcebase.NewScopedOwnerLazy(monitor,func(s *sourcebase.AttributeScope) scopedPreparedReceiverMap {
        groups,_,known:=r.prepareReceiverPredicatesIn(s)
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"receiverPredicateSetMap"})}
        return groups
    })
    r.builtinMethods=sourcebase.NewScopedOwnerLazy(monitor,func(_ *sourcebase.AttributeScope) []st.BuiltInMethodLike { return r.builtins(false) })
    r.builtinPredicates=sourcebase.NewScopedOwnerLazy(monitor,func(_ *sourcebase.AttributeScope) []st.BuiltInMethodLike { return r.builtins(true) })
    r.set=&sourcebase.ScopedCachedAttribute[st.Type,*resolution.PreparedAdvancedMemberSet[st.TypeMember]]{
        Name:"receiverSet",Node:func(t st.Type) *sourcebase.AttributeNode { return t.AttributeNode() },
        Compute:func(s *sourcebase.AttributeScope,t st.Type) *resolution.PreparedAdvancedMemberSet[st.TypeMember] {
            // MemberResolution.receiverSet: finish the method operand
            // (forcing/filtering its own lazy maps) before starting the
            // predicate operand, then perform the final pure source union.
            method,known:=r.prepareReceiverMethodSetIn(s,r.methods.ValueIn(s),t)
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"receiverMethodSet"})}
            pred,known:=r.prepareReceiverPredicateSetIn(s,r.predicates.ValueIn(s),t)
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"receiverPredicateSet"})}
            result,known:=prepareReceiverMemberUnion(method,pred)
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"receiverSet"})}
            return result
        },
    }
    return r
}
func (r *scopedReceiverSets) ReceiverSetIn(s *sourcebase.AttributeScope,t st.Type) *resolution.PreparedAdvancedMemberSet[st.TypeMember] {
    return r.set.ApplyIn(s,t)
}
func (r *scopedReceiverSets) builtins(pred bool) []st.BuiltInMethodLike {
	var out []st.BuiltInMethodLike
	for _,tag:=range st.BuiltInMembers() {
		if pred {
			if p,ok:=tag.(st.BuiltInMPredicateTag); ok { out=append(out,st.NewBuiltInMPredicate(p,r.root,r.context)) }
		} else {
			if m,ok:=tag.(st.BuiltInMethodTag); ok { out=append(out,st.NewBuiltInMethod(m,r.root,r.context)) }
		}
	}
	return out
}
func (r *scopedReceiverSets) selectBuiltinReceiverMembersIn(s *sourcebase.AttributeScope,methods []st.BuiltInMethodLike,t st.Type) []st.TypeMember {
	var selected []st.TypeMember
	for _,m:=range methods {
		if r.builtinDefined(s,m.Tag(),[]st.Type{t}) { selected=append(selected,m) }
	}
	return selected
}
