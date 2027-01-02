// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// MemberResolution.scala:33-40,151-159,180-185.
// Dormant owner-bound receiver map computations; the prepared collection
// carrier is not the ordinary native AdvancedMemberSet.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/resolution"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/rt"
)

// The actual source lazy receiverMethodSetMap collects every original
// cached MethodImpl before its groupBy discriminator evaluates any
// receiver type. prepareReceiverGroupMap supplies the independently
// translated mutable grouping, immutable transform and member init.
// Its second result reports empty-transform reuse, its third availability.
// No new memo or legacy result is constructed here.
func (r *scopedReceiverSets) prepareReceiverMethodsIn(s *sourcebase.AttributeScope) (scopedPreparedReceiverMap,bool,bool) {
    if r==nil||r.preparedNameDomain==nil{return scopedPreparedReceiverMap{},false,false}
    var methods []*st.MethodImpl
    for _, declaration:=range r.root.Declarations().Values() {
        switch node:=declaration.(type) {
        case *ast.PMethodDecl:
            methods=append(methods,rt.As[*st.MethodImpl](r.def(s,node.Id)))
        case *ast.PExplicitGhostMember:
            if method,ok:=node.Actual.(*ast.PMethodDecl);ok {
                methods=append(methods,rt.As[*st.MethodImpl](r.def(s,method.Id)))
            }
        }
    }
    return prepareReceiverGroupMap(r.preparedNameDomain,methods,func(method *st.MethodImpl)(st.Type,bool){
        return r.misc(s,method.Decl.Receiver),true
    })
}

// The independent source lazy receiverPredicateSetMap selects direct
// PMPredicateDecl only, not the method declaration's ghost-wrapper case.
// Both DefEntity and MiscType retain the calling owner's exact scope.
func (r *scopedReceiverSets) prepareReceiverPredicatesIn(s *sourcebase.AttributeScope) (scopedPreparedReceiverMap,bool,bool) {
    if r==nil||r.preparedNameDomain==nil{return scopedPreparedReceiverMap{},false,false}
    var predicates []*st.MPredicateImpl
    for _, declaration:=range r.root.Declarations().Values() {
        if node,ok:=declaration.(*ast.PMPredicateDecl);ok {
            predicates=append(predicates,rt.As[*st.MPredicateImpl](r.def(s,node.Id)))
        }
    }
    return prepareReceiverGroupMap(r.preparedNameDomain,predicates,func(predicate *st.MPredicateImpl)(st.Type,bool){
        return r.misc(s,predicate.Decl.Receiver),true
    })
}

// These are the two actual prepared AdvancedMemberSet operands of
// receiver union. No ordinary-map conversion or union is performed here.
type scopedPreparedReceiverUnionInputs struct {
    local *resolution.PreparedAdvancedMemberSet[st.TypeMember]
    builtin *resolution.PreparedAdvancedMemberSet[st.TypeMember]
}

// The original builtInReceiverMethodSet / builtInReceiverPredicateSet
// completes every typing.isDefinedAt guard before AdvancedMemberSet.init.
// Unsupported member products after the filter are technical unknown,
// including when the native package is outside the admitted source domain.
func (r *scopedReceiverSets) prepareBuiltinReceiverSetIn(s *sourcebase.AttributeScope,t st.Type,
    builtin *sourcebase.ScopedOwnerLazy[[]st.BuiltInMethodLike],
) (*resolution.PreparedAdvancedMemberSet[st.TypeMember],bool) {
    if r==nil||r.preparedNameDomain==nil{return nil,false}
    selected:=r.selectBuiltinReceiverMembersIn(s,builtin.ValueIn(s),t)
    return prepareMethodMemberSet(r.preparedNameDomain,selected)
}

// Original receiverMethodSet / receiverPredicateSet first look up the
// source receiver key (or construct a fresh by-name empty set), then force
// and filter the corresponding independent builtin vector. Unknown
// prepared lookup is not absence and cannot reach the builtin phase.
func (r *scopedReceiverSets) prepareReceiverUnionInputsIn(s *sourcebase.AttributeScope,groups scopedPreparedReceiverMap,t st.Type,
    builtin *sourcebase.ScopedOwnerLazy[[]st.BuiltInMethodLike],
) (scopedPreparedReceiverUnionInputs,bool) {
    var zero scopedPreparedReceiverUnionInputs
    if r==nil||r.preparedNameDomain==nil||groups.domain!=r.preparedNameDomain{return zero,false}
    local,known:=groups.internal.GetOrElse(t,func()(*resolution.PreparedAdvancedMemberSet[st.TypeMember],bool){
        return resolution.PrepareEmptyAdvancedMemberSet(r.preparedNameDomain)
    })
    if !known||!local.UsesMemberNameDomain(r.preparedNameDomain){return zero,false}
    prepared,known:=r.prepareBuiltinReceiverSetIn(s,t,builtin)
    if !known{return zero,false}
    return scopedPreparedReceiverUnionInputs{local:local,builtin:prepared},true
}

func (r *scopedReceiverSets) prepareReceiverMethodUnionInputsIn(s *sourcebase.AttributeScope,groups scopedPreparedReceiverMap,t st.Type) (scopedPreparedReceiverUnionInputs,bool) {
    return r.prepareReceiverUnionInputsIn(s,groups,t,r.builtinMethods)
}

func (r *scopedReceiverSets) prepareReceiverPredicateUnionInputsIn(s *sourcebase.AttributeScope,groups scopedPreparedReceiverMap,t st.Type) (scopedPreparedReceiverUnionInputs,bool) {
    return r.prepareReceiverUnionInputsIn(s,groups,t,r.builtinPredicates)
}

// The source receiver method/predicate sets union their actual local and
// builtin prepared operands using the exact existing admitted product laws.
// The retained owner scope is used by the preceding lookup/filter phases;
// the collection union is pure and requires no additional attribution.
func prepareReceiverMemberUnion(left,right *resolution.PreparedAdvancedMemberSet[st.TypeMember]) (*resolution.PreparedAdvancedMemberSet[st.TypeMember],bool) {
    return resolution.PrepareAdvancedMemberSetUnion(left,right,
        preparedMethodMemberAdmitted,scalaMethodMemberHash,scalaMethodMemberEqual,
        func(e *st.Embbed)bool{_,ok:=scalaStructMemberDescribe(e);return ok},
        func(e *st.Embbed)(uint32,bool){return scalaStructMemberHash(e)},
        func(a,b *st.Embbed)(bool,bool){return scalaStructMemberEqual(a,b)})
}

func (r *scopedReceiverSets) prepareReceiverMethodSetIn(s *sourcebase.AttributeScope,groups scopedPreparedReceiverMap,t st.Type) (*resolution.PreparedAdvancedMemberSet[st.TypeMember],bool) {
    inputs,known:=r.prepareReceiverMethodUnionInputsIn(s,groups,t)
    if !known{return nil,false}
    return prepareReceiverMemberUnion(inputs.local,inputs.builtin)
}

func (r *scopedReceiverSets) prepareReceiverPredicateSetIn(s *sourcebase.AttributeScope,groups scopedPreparedReceiverMap,t st.Type) (*resolution.PreparedAdvancedMemberSet[st.TypeMember],bool) {
    inputs,known:=r.prepareReceiverPredicateUnionInputsIn(s,groups,t)
    if !known{return nil,false}
    return prepareReceiverMemberUnion(inputs.local,inputs.builtin)
}
