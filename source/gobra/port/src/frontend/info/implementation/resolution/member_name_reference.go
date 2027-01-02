// This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/
// Copyright (c) 2011-2020 ETH Zurich.
//
// Dormant source-only member-name producer witness. AdvancedMemberSet.scala
// baa53cceb32035d0edf36bad9f132a92a16d8d06: extractMemberName, lines 95-106.
// No existing string-keyed collection calls this helper.
package resolution

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
    "unicode/utf8"
)

// MemberNameReference is a retained source String value plus a partial
// reference-identity witness. It is not a Go-string interner. The identifier
// occurrence is a concrete retained source field owner, not the address of
// the Go string storage. Distinct identifier occurrences may have retained
// the same source String through a case-class copy or another constructor;
// their alias relation is intentionally unavailable when the text is equal.
type MemberNameReference struct {
    text string
    identifier *ast.PIdnDef
    literal uint8
    generated *retainedGeneratedMemberName
    lookupOnly bool
}

// A token denotes the retained result of ONE actual source name-producing
// call. Token identity proves that copies of this retained result denote
// the same String reference. It does not assert that two calls with equal
// text allocate different (or identical) JVM String objects.
type retainedGeneratedMemberName struct { text string }

func (n MemberNameReference) valid() bool {
    return !n.lookupOnly && utf8.ValidString(n.text) &&
        ((n.generated==nil && ((n.identifier!=nil && n.literal==0) ||
        (n.identifier==nil && n.literal>=1 && n.literal<=14))) ||
        (n.generated!=nil && n.identifier==nil && n.literal==0 && n.generated.text==n.text))
}

func (n MemberNameReference) Text() (string,bool) {
    if !n.valid(){return "",false}
    return n.text,true
}

// The source map lookup tests only String value hash/equality. A query
// text may therefore be carried without a retained declaration/literal
// reference witness. The constructor is private; such keys are not admitted
// by valid(), cannot be emitted from source member extraction, and Same
// never guesses their reference identity.
func lookupMemberName(text string) (MemberNameReference,bool) {
    if !utf8.ValidString(text){return MemberNameReference{},false}
    return MemberNameReference{text:text,lookupOnly:true},true
}

func (n MemberNameReference) validForLookup() bool {
    return n.valid() || (n.lookupOnly && n.identifier==nil && n.literal==0 && n.generated==nil && utf8.ValidString(n.text))
}

func (n MemberNameReference) Hash() (uint32,bool) {
    if !n.validForLookup(){return 0,false}
    return util.ScalaUTF16StringHash(n.text)
}

func (n MemberNameReference) inconsistent(other MemberNameReference) bool {
    // The source identifier name is an immutable constructor field.
    return n.identifier!=nil && n.identifier==other.identifier && n.text!=other.text ||
        n.literal!=0 && n.literal==other.literal && n.text!=other.text ||
        n.generated!=nil && n.generated==other.generated && n.text!=other.text
}

func (n MemberNameReference) Equal(other MemberNameReference) (bool,bool) {
    if !n.validForLookup()||!other.validForLookup()||n.inconsistent(other){return false,false}
    return n.text==other.text,true
}

func (n MemberNameReference) Same(other MemberNameReference) (bool,bool) {
    if !n.valid()||!other.valid()||n.inconsistent(other){return false,false}
    // An immutable String cannot be the same object at different values.
    if n.text!=other.text{return false,true}
    if n.identifier!=nil && n.identifier==other.identifier{return true,true}
    // Each admitted source tag returns one exact JVM string literal. The
    // fourteen literal spellings in this closed tag domain are distinct.
    if n.literal!=0 && n.literal==other.literal{return true,true}
    if n.generated!=nil && n.generated==other.generated{return true,true}
    // Do not infer non-aliasing across equal textual identifier occurrences,
    // literal or generated-result witnesses, or across those categories.
    return false,false
}

// Create exactly once for the cooperating source collection generation,
// and inject the same returned Ops into all of its maps, sets and foreign
// owners before union/duplicate concat. Separate Ops instances are not
// interchangeable, even when callbacks happen to be identical. This does
// not replace advancedMemberNameOps[string] or perform collection migration.
func NewMemberNameReferenceOps() (*scalachamp.Ops[MemberNameReference],bool) {
    return scalachamp.NewOps(
        func(n MemberNameReference)(uint32,bool){return n.Hash()},
        func(a,b MemberNameReference)(bool,bool){return a.Equal(b)},
        func(a,b MemberNameReference)(bool,bool){return a.Same(b)},
    )
}

func retainedMemberName(id *ast.PIdnDef) (MemberNameReference,bool) {
    if id==nil||!utf8.ValidString(id.Name){return MemberNameReference{},false}
    return MemberNameReference{text:id.Name,identifier:id},true
}

// BuiltInMemberTag.scala's closed method/mpredicate singleton cases each
// return the indicated literal from identifier. Match concrete source tag
// first, then read and verify its actual native Identifier. No arbitrary
// string is promoted into the literal identity domain by value.
func literalMemberName(tag st.BuiltInMemberTag) (MemberNameReference,bool) {
    // ReceiverBuiltinTagProduct admits only actual unexported native tag
    // classes, never the mutable exported singleton interface variables.
    className,expected,_,known:=st.ReceiverBuiltinTagProduct(tag)
    if !known{return MemberNameReference{},false}
    var index uint8
    switch className {
    case "BufferSizeMethodTag": index=1
    case "SendGivenPermMethodTag": index=2
    case "SendGotPermMethodTag": index=3
    case "RecvGivenPermMethodTag": index=4
    case "RecvGotPermMethodTag": index=5
    case "InitChannelMethodTag": index=6
    case "CreateDebtChannelMethodTag": index=7
    case "RedeemChannelMethodTag": index=8
    case "IsChannelMPredTag": index=9
    case "SendChannelMPredTag": index=10
    case "RecvChannelMPredTag": index=11
    case "ClosedMPredTag": index=12
    case "ClosureDebtMPredTag": index=13
    case "TokenMPredTag": index=14
    default:return MemberNameReference{},false
    }
    name:=tag.Identifier()
    if name!=expected{return MemberNameReference{},false}
    return MemberNameReference{text:name,literal:index},true
}

// ExtractMemberNameReference covers the concrete source extractMemberName
// arms that return a retained identifier field, a proven literal, or the
// actual discriminator GetName result. Other synthetic name producers
// remain unsupported, rather than assigned a fabricated identity.
func ExtractMemberNameReference(member st.TypeMember) (MemberNameReference,bool) {
    switch m:=member.(type) {
    case *st.MethodImpl:
        if m!=nil&&m.Decl!=nil{return retainedMemberName(m.Decl.Id)}
    case *st.MethodSpec:
        if m!=nil&&m.Spec!=nil{return retainedMemberName(m.Spec.Id)}
    case *st.MPredicateImpl:
        if m!=nil&&m.Decl!=nil{return retainedMemberName(m.Decl.Id)}
    case *st.MPredicateSpec:
        if m!=nil&&m.Decl!=nil{return retainedMemberName(m.Decl.Id)}
    case *st.Field:
        if m!=nil&&m.Decl!=nil{return retainedMemberName(m.Decl.Id)}
    case *st.Embbed:
        if m!=nil&&m.Decl!=nil{return retainedMemberName(m.Decl.Id)}
    case *st.AdtDestructor:
        if m!=nil&&m.Decl!=nil{return retainedMemberName(m.Decl.Id)}
    case *st.AdtDiscriminator:
        if m==nil||m.Decl==nil||m.Decl.Id==nil||!utf8.ValidString(m.Decl.Id.Name){return MemberNameReference{},false}
        // Source getName = s"is${decl.id.name}". Evaluate once, retain
        // its actual result, and never claim cross-invocation aliasing.
        name:=m.GetName()
        if !utf8.ValidString(name){return MemberNameReference{},false}
        return MemberNameReference{text:name,generated:&retainedGeneratedMemberName{text:name}},true
    case *st.AdtClause:
        if m!=nil&&m.Decl!=nil{return retainedMemberName(m.Decl.Id)}
    case *st.BuiltInMethod:
        if m!=nil{return literalMemberName(m.Tag())}
    case *st.BuiltInMPredicate:
        if m!=nil{return literalMemberName(m.Tag())}
    case *st.DomainFunction:
        if m!=nil&&m.Decl!=nil{return retainedMemberName(m.Decl.Id)}
    }
    return MemberNameReference{},false
}
