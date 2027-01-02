// Source: typing/MiscTyping.scala:188-208 and typing/ghost/GhostMiscTyping.scala:142-150, Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
    ast "gobra-direct/ast/frontend"
	"fmt"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

type scopedMemberTyping struct {
	builtin sourcebase.ScopedEval[st.BuiltInMemberTag,st.Type]
	attr *sourcebase.ScopedCachedAttribute[st.TypeMember,st.Type]
}
func newScopedMemberTyping(builtin sourcebase.ScopedEval[st.BuiltInMemberTag,st.Type]) *scopedMemberTyping {
	t:=&scopedMemberTyping{builtin:builtin}
	t.attr=&sourcebase.ScopedCachedAttribute[st.TypeMember,st.Type]{
		Name:"memberType",Node:func(m st.TypeMember) *sourcebase.AttributeNode { return m.AttributeNode() },Compute:t.infer,
	}
	return t
}
func (t *scopedMemberTyping) TypeIn(s *sourcebase.AttributeScope,n st.TypeMember) st.Type {
	return t.attr.ApplyIn(s,n)
}
func (t *scopedMemberTyping) infer(s *sourcebase.AttributeScope,n st.TypeMember) st.Type {
	switch x:=n.(type) {
	case *st.MethodImpl:
        args,result:=x.Decl.Args,x.Decl.Result
        return scopedSourceIdFunctionType(s,x.Context().(scopedIdContext),args,func()*ast.PResult{return result})
	case *st.MethodSpec:
        args,result:=x.Spec.Args,x.Spec.Result
        return scopedSourceIdFunctionType(s,x.Context().(scopedIdContext),args,func()*ast.PResult{return result})
	case *st.Field:
		return x.Context().(scopedSymbolContext).SymbTypeIn(s,x.Decl.Typ)
	case *st.Embbed:
		return x.Context().(scopedIdContext).MiscTypeIn(s,x.Decl.Typ)
	case *st.BuiltInMethod:
		return t.builtin(s,x.Tag())
	case *st.MPredicateImpl:
		return st.ScopedSourceNewFunctionT(scopedSourceIdArgs(s,x.Context().(scopedIdContext),x.Decl.Args),st.AssertionT)
	case *st.MPredicateSpec:
		return st.ScopedSourceNewFunctionT(scopedSourceIdArgs(s,x.Context().(scopedIdContext),x.Decl.Args),st.AssertionT)
	case *st.AdtDestructor:
		return x.Context().(scopedSymbolContext).SymbTypeIn(s,x.Decl.Typ)
	case *st.AdtDiscriminator:
		return st.BooleanT
	case *st.AdtClause:
		return x.Context().(scopedDeclarationContext).DeclaredSymbTypeIn(s,x.TypeDecl)
	case *st.BuiltInMPredicate:
		return t.builtin(s,x.Tag())
	case st.GhostStructMember: panic("scala.NotImplementedError: ghost struct member type")

	case *st.DomainFunction:
		return scopedSourceIdFunctionType(s,x.Context().(scopedIdContext),x.Decl.Args,x.Result)
	}
	// The pinned ghost-struct-member branch is itself ???; no replacement
	// produces a fabricated type if the source reaches it.
	util.Violation(fmt.Sprintf("unexpected type member %v",n))
	return nil
}
