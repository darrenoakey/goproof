// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: BuiltInMemberTyping.scala:21-234; Desugar.scala:2198-2208,
// 4994-5005, Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Dormant public query bodies and explicit-scope AbstractType consumers.
package implementation

import (
    st "gobra-direct/frontend/info/base"
    gs "gobra-direct/frontend/info/implementation/typing/ghost/separation"
    "gobra-direct/frontend/sourcebase"
)

// Source typ(tag) is a def, not a cache: make its actual fresh AbstractType
// before the caller computes the argument Vector, then keep that exact
// object for both typing.isDefinedAt and typing.apply.
func (q scopedTypeQueryView) TypOfBuiltInMemberTag(tag st.BuiltInMemberTag) *st.AbstractType {
    return q.owner.builtins.abstractIn(q.scope,tag)
}
func (t *TypeInfoImpl) ScopedTypOfBuiltInMemberTagIn(s *sourcebase.AttributeScope,tag st.BuiltInMemberTag) *st.AbstractType {
    return t.scopedTypeQueriesIn(s).TypOfBuiltInMemberTag(tag)
}

// These are separate calls in the original Desugar. In particular, do
// not use scopedAbstractApplyIn: that helper already performs the first
// isDefinedAt before applying, and would repeat it here a third time.
// These calls use the given original scope and actual returned PF, not
// AbstractType.Typing().Lift(), which allocates a new independent scope.
// Actual Desugar argument Vector map or literal: separate source guard
// and source apply on the same retained Vector and AbstractType.
func ScopedBuiltinAbstractDefinedVectorIn(s *sourcebase.AttributeScope,a *st.AbstractType,args st.ScopedSourceFrontendTypeVector)bool{
    if s==nil{panic("scoped builtin typing requires its actual request scope")}
    return scopedAbstractRuleOf(a).IsDefinedAtIn(s,args.ScopedSourceValues())
}
func ScopedBuiltinAbstractApplyVectorIn(s *sourcebase.AttributeScope,a *st.AbstractType,args st.ScopedSourceFrontendTypeVector)(*st.FunctionT,bool){
    if s==nil{panic("scoped builtin typing requires its actual request scope")}
    r:=scopedAbstractRuleOf(a)
    if !r.IsDefinedAtIn(s,args.ScopedSourceValues()){return nil,false}
    if r.sourceBody==nil{panic(scopedReceiverCollectionUnavailable{stage:"actual AbstractType source body"})}
    return r.sourceBody(s,args),true
}
func ScopedBuiltinAbstractDefinedIn(s *sourcebase.AttributeScope,a *st.AbstractType,args []st.Type) bool {
    if s==nil{panic("scoped builtin typing requires its actual request scope")}
    return scopedAbstractRuleOf(a).IsDefinedAtIn(s,args)
}

// The caller performs the source's Violation on a false first guard. A
// false second guard would throw the original PF MatchError; its exact
// Vector constructor-class rendering is not yet established. The bool
// is a technical availability result, not a successful nil FunctionT.
func ScopedBuiltinAbstractApplyIn(s *sourcebase.AttributeScope,a *st.AbstractType,args []st.Type) (*st.FunctionT,bool) {
    if s==nil{panic("scoped builtin typing requires its actual request scope")}
    return scopedAbstractRuleOf(a).ApplyIn(s,args)
}

// BuiltInMemberTyping.argGhostTyping and returnGhostTyping have separate
// original tag matches. Reuse the retained owner bodies, including the
// ghost-member branch's independent fresh typ(tag) queries and guards.
func (q scopedTypeQueryView) ArgGhostTyping(tag st.BuiltInMemberTag,args []st.Type) gs.GhostType {
    return q.owner.requireGhostOwner().locations.builtinArgGhostIn(q.scope,tag,args)
}
func (q scopedTypeQueryView) ReturnGhostTyping(tag st.BuiltInMemberTag,args []st.Type) gs.GhostType {
    return q.owner.requireGhostOwner().locations.builtinReturnGhostIn(q.scope,tag,args)
}
func (t *TypeInfoImpl) ScopedArgGhostTypingIn(s *sourcebase.AttributeScope,tag st.BuiltInMemberTag,args []st.Type) gs.GhostType {
    return t.scopedTypeQueriesIn(s).ArgGhostTyping(tag,args)
}
func (t *TypeInfoImpl) ScopedReturnGhostTypingIn(s *sourcebase.AttributeScope,tag st.BuiltInMemberTag,args []st.Type) gs.GhostType {
    return t.scopedTypeQueriesIn(s).ReturnGhostTyping(tag,args)
}
