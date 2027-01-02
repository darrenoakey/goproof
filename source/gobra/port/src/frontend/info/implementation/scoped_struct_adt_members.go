// Source: MemberResolution.scala:46-118 at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/sourcebase"
)

type scopedStructDefContext interface {
	CreateFieldIn(*sourcebase.AttributeScope,*ast.PFieldDecl) *st.Field
	CreateEmbbedIn(*sourcebase.AttributeScope,*ast.PEmbeddedDecl) *st.Embbed
}

type scopedDataMemberSets struct {
	local st.ContextualTypeContext
	def scopedStructDefContext
	preparedStructNameDomain *resolution.PreparedMemberNameDomain[st.StructMember]
	fields *sourcebase.ScopedCachedAttribute[st.Type,*resolution.PreparedAdvancedMemberSet[st.StructMember]]
	preparedAdtNameDomain *resolution.PreparedMemberNameDomain[st.AdtMember]
	preparedAdtConstructorNameDomain *resolution.PreparedMemberNameDomain[*st.AdtClause]
	adt *sourcebase.ScopedCachedAttribute[st.Type,*resolution.PreparedAdvancedMemberSet[st.AdtMember]]
	adtConstructor *sourcebase.ScopedCachedAttribute[st.Type,*resolution.PreparedAdvancedMemberSet[*st.AdtClause]]
}

func newScopedDataMemberSets(local st.ContextualTypeContext,def scopedStructDefContext) *scopedDataMemberSets {
	t:=&scopedDataMemberSets{local:local,def:def}
	t.fields=t.newPreparedStructFields()
	t.adt=t.newPreparedAdtMembers()
	t.adtConstructor=t.newPreparedAdtConstructors()
	return t
}

func (t *scopedDataMemberSets) FieldIn(s *sourcebase.AttributeScope,n st.Type,id *ast.PIdnUse) scopedLookup[st.StructMember] {
	o,known:=t.fields.ApplyIn(s,n).PrepareLookupWithSourcePath(id.Name)
	if !known{panic(scopedReceiverCollectionUnavailable{stage:"struct field lookup"})}
	return scopedRetainMemberLookup[st.StructMember](o)
}
func (t *scopedDataMemberSets) AdtIn(s *sourcebase.AttributeScope,n st.Type,id *ast.PIdnUse) scopedLookup[st.AdtMember] {
	o,known:=t.adt.ApplyIn(s,n).PrepareLookupWithSourcePath(id.Name)
	if !known{panic(scopedReceiverCollectionUnavailable{stage:"ADT member lookup"})}
	return scopedRetainMemberLookup[st.AdtMember](o)
}
