// Private integration operand for scoped package construction. Not a request.
package info

import (
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/resolution"
)

// ScopedTypeInfoGenerationID is opaque to TypeInfo clients. A nonzero-sized
// allocation has unique pointer identity for its lifetime. Only the selected
// scoped constructor's context adapter allocates one, not each verification.
type ScopedTypeInfoGenerationID struct {
    marker byte
    preparedNameDomain *resolution.PreparedMemberNameDomain[st.TypeMember]
    preparedStructNameDomain *resolution.PreparedMemberNameDomain[st.StructMember]
    preparedAdtNameDomain *resolution.PreparedMemberNameDomain[st.AdtMember]
    preparedAdtConstructorNameDomain *resolution.PreparedMemberNameDomain[*st.AdtClause]
    preparedDomainNameDomain *resolution.PreparedMemberNameDomain[*st.DomainFunction]
}

// Allocate the actual source collection law once for this constructor
// generation, not for each TypeInfo, package, receiver, or cache miss.
func NewScopedTypeInfoGenerationID() (*ScopedTypeInfoGenerationID,bool) {
    domain,ok:=resolution.NewPreparedMemberNameDomain[st.TypeMember]()
    if !ok{return nil,false}
    structDomain,ok:=resolution.NewPreparedMemberNameDomain[st.StructMember]()
    if !ok{return nil,false}
    adtDomain,ok:=resolution.NewPreparedMemberNameDomain[st.AdtMember]()
    if !ok{return nil,false}
    ctorDomain,ok:=resolution.NewPreparedMemberNameDomain[*st.AdtClause]()
    if !ok{return nil,false}
    domainFunctionDomain,ok:=resolution.NewPreparedMemberNameDomain[*st.DomainFunction]()
    if !ok{return nil,false}
    return &ScopedTypeInfoGenerationID{preparedNameDomain:domain,preparedStructNameDomain:structDomain,
        preparedAdtNameDomain:adtDomain,preparedAdtConstructorNameDomain:ctorDomain,preparedDomainNameDomain:domainFunctionDomain},true
}
func (id *ScopedTypeInfoGenerationID) PreparedMemberNameDomain() *resolution.PreparedMemberNameDomain[st.TypeMember] {
    if id==nil{return nil}
    return id.preparedNameDomain
}


// Struct collections use the exact same source name laws, but their
// separately typed boxed record Ops must be shared by every struct owner
// of this same generation instead of being recreated per result.
func (id *ScopedTypeInfoGenerationID) PreparedStructNameDomain() *resolution.PreparedMemberNameDomain[st.StructMember] {
    if id==nil{return nil}
    return id.preparedStructNameDomain
}

func (id *ScopedTypeInfoGenerationID) PreparedAdtNameDomain() *resolution.PreparedMemberNameDomain[st.AdtMember] {
    if id==nil{return nil}
    return id.preparedAdtNameDomain
}
func (id *ScopedTypeInfoGenerationID) PreparedAdtConstructorNameDomain() *resolution.PreparedMemberNameDomain[*st.AdtClause] {
    if id==nil{return nil}
    return id.preparedAdtConstructorNameDomain
}

func (id *ScopedTypeInfoGenerationID) PreparedDomainNameDomain() *resolution.PreparedMemberNameDomain[*st.DomainFunction] {
    if id==nil{return nil}
    return id.preparedDomainNameDomain
}
