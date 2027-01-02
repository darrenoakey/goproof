// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/base/BuiltInMemberTag.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
//
// Scala models the tag hierarchy with sealed traits mixed into case objects. Go has no
// mixin composition, so every trait becomes a marker interface and each tag is a struct
// embedding the markers of the traits it extends. Pattern matches of the form
// `case _: BuiltInFunctionTag` become interface type assertions, which is what the
// Scala erasure does for those tests as well.
package base

import (
	ast "gobra-direct/ast/frontend"
	"gobra-direct/util"
)

// BuiltInMemberTag mirrors sealed trait BuiltInMemberTag.
type BuiltInMemberTag interface {
	// Identifier is the identifier of this member as it appears in the program text.
	Identifier() string
	// Name is the debug name for printing.
	Name() string
	// Ghost reports whether the entire member is ghost.
	Ghost() bool
	isBuiltInMemberTag()
}

type builtInMemberTagMarker struct{}

func (builtInMemberTagMarker) isBuiltInMemberTag() {}

// nonGhostTag supplies the default body `ghost = false` for tags that do not mix in
// GhostBuiltInMember.
type nonGhostTag struct{}

func (nonGhostTag) Ghost() bool { return false }

// ghostTag supplies Ghost() independently of membership in GhostBuiltInMember.
type ghostTag struct{}

func (ghostTag) Ghost() bool { return true }

// ActualBuiltInMember mirrors sealed trait ActualBuiltInMember extends BuiltInMemberTag.
type ActualBuiltInMember interface {
	BuiltInMemberTag
	isActualBuiltInMember()
}

type actualBuiltInMemberMarker struct{}

func (actualBuiltInMemberMarker) isActualBuiltInMember() {}
func (actualBuiltInMemberMarker) isBuiltInMemberTag()    {}

// GhostBuiltInMember mirrors sealed trait GhostBuiltInMember extends BuiltInMemberTag {
// ghost = true }.
type GhostBuiltInMember interface {
	BuiltInMemberTag
	isGhostBuiltInMember()
}

type ghostBuiltInMemberMarker struct{}

func (ghostBuiltInMemberMarker) isGhostBuiltInMember() {}

// BuiltInTypeTag mirrors sealed trait BuiltInTypeTag extends ActualBuiltInMember.
type BuiltInTypeTag interface {
	ActualBuiltInMember
	Typ() Type
	Node() ast.PType
	isBuiltInTypeTag()
}

type builtInTypeTagMarker struct{}

func (builtInTypeTagMarker) isBuiltInTypeTag()          {}
func (builtInTypeTagMarker) isActualBuiltInMember()     {}

// BuiltInPredicateTag mirrors sealed trait BuiltInPredicateTag extends GhostBuiltInMember.
type BuiltInPredicateTag interface {
	GhostBuiltInMember
	IsAbstract() bool
	isBuiltInPredicateTag()
}

type builtInPredicateTagMarker struct{}

func (builtInPredicateTagMarker) isBuiltInPredicateTag() {}

// BuiltInFunctionTag mirrors sealed trait BuiltInFunctionTag extends BuiltInMemberTag.
type BuiltInFunctionTag interface {
	BuiltInMemberTag
	IsPure() bool
	isBuiltInFunctionTag()
}

type builtInFunctionTagMarker struct{}

func (builtInFunctionTagMarker) isBuiltInFunctionTag() {}

// BuiltInFPredicateTag mirrors sealed trait BuiltInFPredicateTag extends BuiltInPredicateTag.
type BuiltInFPredicateTag interface {
	BuiltInPredicateTag
	isBuiltInFPredicateTag()
}

type builtInFPredicateTagMarker struct{}

func (builtInFPredicateTagMarker) isBuiltInFPredicateTag() {}

// BuiltInMethodTag mirrors sealed trait BuiltInMethodTag extends BuiltInMemberTag.
type BuiltInMethodTag interface {
	BuiltInMemberTag
	IsPure() bool
	isBuiltInMethodTag()
}

type builtInMethodTagMarker struct{}

func (builtInMethodTagMarker) isBuiltInMethodTag() {}

// BuiltInMPredicateTag mirrors sealed trait BuiltInMPredicateTag extends BuiltInPredicateTag.
type BuiltInMPredicateTag interface {
	BuiltInPredicateTag
	isBuiltInMPredicateTag()
}

type builtInMPredicateTagMarker struct{}

func (builtInMPredicateTagMarker) isBuiltInMPredicateTag() {}

// ChannelInvariantMethodTag mirrors sealed trait ChannelInvariantMethodTag extends
// BuiltInMethodTag with GhostBuiltInMember.
type ChannelInvariantMethodTag interface {
	BuiltInMethodTag
	GhostBuiltInMember
	isChannelInvariantMethodTag()
}

type channelInvariantMethodTagMarker struct{}

func (channelInvariantMethodTagMarker) isChannelInvariantMethodTag() {}

// SendPermMethodTag mirrors sealed trait SendPermMethodTag extends ChannelInvariantMethodTag.
type SendPermMethodTag interface {
	ChannelInvariantMethodTag
	isSendPermMethodTag()
}

type sendPermMethodTagMarker struct{}

func (sendPermMethodTagMarker) isSendPermMethodTag() {}

// RecvPermMethodTag mirrors sealed trait RecvPermMethodTag extends ChannelInvariantMethodTag.
type RecvPermMethodTag interface {
	ChannelInvariantMethodTag
	isRecvPermMethodTag()
}

type recvPermMethodTagMarker struct{}

func (recvPermMethodTagMarker) isRecvPermMethodTag() {}

// Every tag below is a Scala case object: a singleton. A concrete tag gets
// isBuiltInMemberTag from its embedded base member marker, not from a second
// marker at the same depth. Each struct embeds one explicit ghost body
// (nonGhostTag or ghostTag) and its category markers. Trait bodies such as
// typ, node, isPure and isAbstract are given per struct exactly as the Scala overrides
// state them.

type boolTypeTag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (boolTypeTag) Identifier() string { return "bool" }
func (boolTypeTag) Name() string { return "BoolType" }
func (boolTypeTag) Typ() Type { return BooleanT }
func (boolTypeTag) Node() ast.PType { return ast.Init(&ast.PBoolType{}) }

type stringTypeTag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (stringTypeTag) Identifier() string { return "string" }
func (stringTypeTag) Name() string { return "StringType" }
func (stringTypeTag) Typ() Type { return StringT }
func (stringTypeTag) Node() ast.PType { return ast.Init(&ast.PStringType{}) }

type permissionTypeTag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (permissionTypeTag) Identifier() string { return "perm" }
func (permissionTypeTag) Name() string { return "PermissionType" }
func (permissionTypeTag) Typ() Type { return PermissionT }
func (permissionTypeTag) Node() ast.PType { return ast.Init(&ast.PPermissionType{}) }

type integerTypeTag struct { builtInMemberTagMarker; builtInTypeTagMarker; ghostTag }

func (integerTypeTag) Identifier() string { return "integer" }
func (integerTypeTag) Name() string { return "IntegerType" }
func (integerTypeTag) Typ() Type { return NewIntT(util.UnboundedInteger) }
func (integerTypeTag) Node() ast.PType { return ast.Init(&ast.PIntegerGhostType{}) }

type runeTypeTag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (runeTypeTag) Identifier() string { return "rune" }
func (runeTypeTag) Name() string { return "Rune" }
func (runeTypeTag) Typ() Type { return NewIntT(util.Rune) }
func (runeTypeTag) Node() ast.PType { return ast.Init(&ast.PRune{}) }

type intTypeTag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (intTypeTag) Identifier() string { return "int" }
func (intTypeTag) Name() string { return "IntType" }
func (intTypeTag) Typ() Type { return NewIntT(util.DefaultInt) }
func (intTypeTag) Node() ast.PType { return ast.Init(&ast.PIntType{}) }

type int8TypeTag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (int8TypeTag) Identifier() string { return "int8" }
func (int8TypeTag) Name() string { return "Int8Type" }
func (int8TypeTag) Typ() Type { return NewIntT(util.SignedInteger8) }
func (int8TypeTag) Node() ast.PType { return ast.Init(&ast.PInt8Type{}) }

type int16TypeTag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (int16TypeTag) Identifier() string { return "int16" }
func (int16TypeTag) Name() string { return "Int16Type" }
func (int16TypeTag) Typ() Type { return NewIntT(util.SignedInteger16) }
func (int16TypeTag) Node() ast.PType { return ast.Init(&ast.PInt16Type{}) }

type int32TypeTag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (int32TypeTag) Identifier() string { return "int32" }
func (int32TypeTag) Name() string { return "Int32Type" }
func (int32TypeTag) Typ() Type { return NewIntT(util.SignedInteger32) }
func (int32TypeTag) Node() ast.PType { return ast.Init(&ast.PInt32Type{}) }

type int64TypeTag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (int64TypeTag) Identifier() string { return "int64" }
func (int64TypeTag) Name() string { return "Int64Type" }
func (int64TypeTag) Typ() Type { return NewIntT(util.SignedInteger64) }
func (int64TypeTag) Node() ast.PType { return ast.Init(&ast.PInt64Type{}) }

type byteTag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (byteTag) Identifier() string { return "byte" }
func (byteTag) Name() string { return "Byte" }
func (byteTag) Typ() Type { return NewIntT(util.Byte) }
func (byteTag) Node() ast.PType { return ast.Init(&ast.PByte{}) }

type uIntTypeTag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (uIntTypeTag) Identifier() string { return "uint" }
func (uIntTypeTag) Name() string { return "UIntType" }
func (uIntTypeTag) Typ() Type { return NewIntT(util.DefaultUInt) }
func (uIntTypeTag) Node() ast.PType { return ast.Init(&ast.PUIntType{}) }

type uInt8TypeTag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (uInt8TypeTag) Identifier() string { return "uint8" }
func (uInt8TypeTag) Name() string { return "UInt8Type" }
func (uInt8TypeTag) Typ() Type { return NewIntT(util.UnsignedInteger8) }
func (uInt8TypeTag) Node() ast.PType { return ast.Init(&ast.PUInt8Type{}) }

type uInt16TypeTag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (uInt16TypeTag) Identifier() string { return "uint16" }
func (uInt16TypeTag) Name() string { return "UInt16Type" }
func (uInt16TypeTag) Typ() Type { return NewIntT(util.UnsignedInteger16) }
func (uInt16TypeTag) Node() ast.PType { return ast.Init(&ast.PUInt16Type{}) }

type uInt32TypeTag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (uInt32TypeTag) Identifier() string { return "uint32" }
func (uInt32TypeTag) Name() string { return "UInt32Type" }
func (uInt32TypeTag) Typ() Type { return NewIntT(util.UnsignedInteger32) }
func (uInt32TypeTag) Node() ast.PType { return ast.Init(&ast.PUInt32Type{}) }

type uInt64TypeTag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (uInt64TypeTag) Identifier() string { return "uint64" }
func (uInt64TypeTag) Name() string { return "UInt64Type" }
func (uInt64TypeTag) Typ() Type { return NewIntT(util.UnsignedInteger64) }
func (uInt64TypeTag) Node() ast.PType { return ast.Init(&ast.PUInt64Type{}) }

type uIntPtrTag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (uIntPtrTag) Identifier() string { return "uintptr" }
func (uIntPtrTag) Name() string { return "UIntPtr" }
func (uIntPtrTag) Typ() Type { return NewIntT(util.UIntPtr) }
func (uIntPtrTag) Node() ast.PType { return ast.Init(&ast.PUIntPtr{}) }

type float32Tag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (float32Tag) Identifier() string { return "float32" }
func (float32Tag) Name() string { return "Float32" }
func (float32Tag) Typ() Type { return Float32T }
func (float32Tag) Node() ast.PType { return ast.Init(&ast.PFloat32{}) }

type float64Tag struct { builtInMemberTagMarker; builtInTypeTagMarker; nonGhostTag }

func (float64Tag) Identifier() string { return "float64" }
func (float64Tag) Name() string { return "Float64" }
func (float64Tag) Typ() Type { return Float64T }
func (float64Tag) Node() ast.PType { return ast.Init(&ast.PFloat64{}) }

type closeFunctionTag struct { builtInMemberTagMarker; builtInFunctionTagMarker; nonGhostTag }

func (closeFunctionTag) Identifier() string { return "close" }
func (closeFunctionTag) Name() string { return "CloseFunctionTag" }
func (closeFunctionTag) IsPure() bool { return false }

type appendFunctionTag struct { builtInMemberTagMarker; builtInFunctionTagMarker; nonGhostTag }

func (appendFunctionTag) Identifier() string { return "append" }
func (appendFunctionTag) Name() string { return "AppendFunctionTag" }
func (appendFunctionTag) IsPure() bool { return false }

type copyFunctionTag struct { builtInMemberTagMarker; builtInFunctionTagMarker; nonGhostTag }

func (copyFunctionTag) Identifier() string { return "copy" }
func (copyFunctionTag) Name() string { return "CopyFunctionTag" }
func (copyFunctionTag) IsPure() bool { return false }

// InvariantFunctionTag is ghost by value, not by mixing in GhostBuiltInMember.
type invariantFunctionTag struct { builtInMemberTagMarker; builtInFunctionTagMarker; ghostTag }

func (invariantFunctionTag) Identifier() string { return "Invariant" }
func (invariantFunctionTag) Name() string { return "InvariantTag" }
func (invariantFunctionTag) IsPure() bool { return true }

type predTrueFPredTag struct { builtInMemberTagMarker; builtInFPredicateTagMarker; builtInPredicateTagMarker; ghostBuiltInMemberMarker; ghostTag }

func (predTrueFPredTag) Identifier() string { return "PredTrue" }
func (predTrueFPredTag) Name() string { return "PredTrueFPredTag" }
func (predTrueFPredTag) IsAbstract() bool { return false }

type bufferSizeMethodTag struct { builtInMemberTagMarker; builtInMethodTagMarker; ghostBuiltInMemberMarker; ghostTag }

func (bufferSizeMethodTag) Identifier() string { return "BufferSize" }
func (bufferSizeMethodTag) Name() string { return "BufferSizeMethodTag" }
func (bufferSizeMethodTag) IsPure() bool { return true }

type sendGivenPermMethodTag struct { builtInMemberTagMarker; sendPermMethodTagMarker; channelInvariantMethodTagMarker; builtInMethodTagMarker; ghostBuiltInMemberMarker; ghostTag }

func (sendGivenPermMethodTag) Identifier() string { return "SendGivenPerm" }
func (sendGivenPermMethodTag) Name() string { return "SendGivenPermMethodTag" }
func (sendGivenPermMethodTag) IsPure() bool { return true }

type sendGotPermMethodTag struct { builtInMemberTagMarker; sendPermMethodTagMarker; channelInvariantMethodTagMarker; builtInMethodTagMarker; ghostBuiltInMemberMarker; ghostTag }

func (sendGotPermMethodTag) Identifier() string { return "SendGotPerm" }
func (sendGotPermMethodTag) Name() string { return "SendGotPermMethodTag" }
func (sendGotPermMethodTag) IsPure() bool { return true }

type recvGivenPermMethodTag struct { builtInMemberTagMarker; recvPermMethodTagMarker; channelInvariantMethodTagMarker; builtInMethodTagMarker; ghostBuiltInMemberMarker; ghostTag }

func (recvGivenPermMethodTag) Identifier() string { return "RecvGivenPerm" }
func (recvGivenPermMethodTag) Name() string { return "RecvGivenPermMethodTag" }
func (recvGivenPermMethodTag) IsPure() bool { return true }

type recvGotPermMethodTag struct { builtInMemberTagMarker; recvPermMethodTagMarker; channelInvariantMethodTagMarker; builtInMethodTagMarker; ghostBuiltInMemberMarker; ghostTag }

func (recvGotPermMethodTag) Identifier() string { return "RecvGotPerm" }
func (recvGotPermMethodTag) Name() string { return "RecvGotPermMethodTag" }
func (recvGotPermMethodTag) IsPure() bool { return true }

type initChannelMethodTag struct { builtInMemberTagMarker; builtInMethodTagMarker; ghostBuiltInMemberMarker; ghostTag }

func (initChannelMethodTag) Identifier() string { return "Init" }
func (initChannelMethodTag) Name() string { return "InitChannelMethodTag" }
func (initChannelMethodTag) IsPure() bool { return false }

type createDebtChannelMethodTag struct { builtInMemberTagMarker; builtInMethodTagMarker; ghostBuiltInMemberMarker; ghostTag }

func (createDebtChannelMethodTag) Identifier() string { return "CreateDebt" }
func (createDebtChannelMethodTag) Name() string { return "CreateDebtChannelMethodTag" }
func (createDebtChannelMethodTag) IsPure() bool { return false }

type redeemChannelMethodTag struct { builtInMemberTagMarker; builtInMethodTagMarker; ghostBuiltInMemberMarker; ghostTag }

func (redeemChannelMethodTag) Identifier() string { return "Redeem" }
func (redeemChannelMethodTag) Name() string { return "RedeemChannelMethodTag" }
func (redeemChannelMethodTag) IsPure() bool { return false }

type isChannelMPredTag struct { builtInMemberTagMarker; builtInMPredicateTagMarker; builtInPredicateTagMarker; ghostBuiltInMemberMarker; ghostTag }

func (isChannelMPredTag) Identifier() string { return "IsChannel" }
func (isChannelMPredTag) Name() string { return "IsChannelMPredTag" }
func (isChannelMPredTag) IsAbstract() bool { return true }

type sendChannelMPredTag struct { builtInMemberTagMarker; builtInMPredicateTagMarker; builtInPredicateTagMarker; ghostBuiltInMemberMarker; ghostTag }

func (sendChannelMPredTag) Identifier() string { return "SendChannel" }
func (sendChannelMPredTag) Name() string { return "SendChannelMPredTag" }
func (sendChannelMPredTag) IsAbstract() bool { return true }

type recvChannelMPredTag struct { builtInMemberTagMarker; builtInMPredicateTagMarker; builtInPredicateTagMarker; ghostBuiltInMemberMarker; ghostTag }

func (recvChannelMPredTag) Identifier() string { return "RecvChannel" }
func (recvChannelMPredTag) Name() string { return "RecvChannelMPredTag" }
func (recvChannelMPredTag) IsAbstract() bool { return true }

type closedMPredTag struct { builtInMemberTagMarker; builtInMPredicateTagMarker; builtInPredicateTagMarker; ghostBuiltInMemberMarker; ghostTag }

func (closedMPredTag) Identifier() string { return "Closed" }
func (closedMPredTag) Name() string { return "ClosedMPredTag" }
func (closedMPredTag) IsAbstract() bool { return true }

type closureDebtMPredTag struct { builtInMemberTagMarker; builtInMPredicateTagMarker; builtInPredicateTagMarker; ghostBuiltInMemberMarker; ghostTag }

func (closureDebtMPredTag) Identifier() string { return "ClosureDebt" }
func (closureDebtMPredTag) Name() string { return "ClosureDebtMPredTag" }
func (closureDebtMPredTag) IsAbstract() bool { return true }

type tokenMPredTag struct { builtInMemberTagMarker; builtInMPredicateTagMarker; builtInPredicateTagMarker; ghostBuiltInMemberMarker; ghostTag }

func (tokenMPredTag) Identifier() string { return "Token" }
func (tokenMPredTag) Name() string { return "TokenMPredTag" }
func (tokenMPredTag) IsAbstract() bool { return true }

// The singletons. Scala case objects are compared by reference; the exported variables
// hold the one instance of each tag, so `tag == base.BoolType` keeps reference semantics.
var (
	BoolType                   BuiltInTypeTag       = boolTypeTag{}
	StringType                 BuiltInTypeTag       = stringTypeTag{}
	PermissionType             BuiltInTypeTag       = permissionTypeTag{}
	IntegerType                BuiltInTypeTag       = integerTypeTag{}
	Rune                       BuiltInTypeTag       = runeTypeTag{}
	IntType                    BuiltInTypeTag       = intTypeTag{}
	Int8Type                   BuiltInTypeTag       = int8TypeTag{}
	Int16Type                  BuiltInTypeTag       = int16TypeTag{}
	Int32Type                  BuiltInTypeTag       = int32TypeTag{}
	Int64Type                  BuiltInTypeTag       = int64TypeTag{}
	Byte                       BuiltInTypeTag       = byteTag{}
	UIntType                   BuiltInTypeTag       = uIntTypeTag{}
	UInt8Type                  BuiltInTypeTag       = uInt8TypeTag{}
	UInt16Type                 BuiltInTypeTag       = uInt16TypeTag{}
	UInt32Type                 BuiltInTypeTag       = uInt32TypeTag{}
	UInt64Type                 BuiltInTypeTag       = uInt64TypeTag{}
	UIntPtr                    BuiltInTypeTag       = uIntPtrTag{}
	Float32                    BuiltInTypeTag       = float32Tag{}
	Float64                    BuiltInTypeTag       = float64Tag{}
	CloseFunctionTag           BuiltInFunctionTag   = closeFunctionTag{}
	AppendFunctionTag          BuiltInFunctionTag   = appendFunctionTag{}
	CopyFunctionTag            BuiltInFunctionTag   = copyFunctionTag{}
	InvariantFunctionTag       BuiltInFunctionTag   = invariantFunctionTag{}
	PredTrueFPredTag           BuiltInFPredicateTag = predTrueFPredTag{}
	BufferSizeMethodTag        BuiltInMethodTag     = bufferSizeMethodTag{}
	SendGivenPermMethodTag     SendPermMethodTag    = sendGivenPermMethodTag{}
	SendGotPermMethodTag       SendPermMethodTag    = sendGotPermMethodTag{}
	RecvGivenPermMethodTag     RecvPermMethodTag    = recvGivenPermMethodTag{}
	RecvGotPermMethodTag       RecvPermMethodTag    = recvGotPermMethodTag{}
	InitChannelMethodTag       BuiltInMethodTag     = initChannelMethodTag{}
	CreateDebtChannelMethodTag BuiltInMethodTag     = createDebtChannelMethodTag{}
	RedeemChannelMethodTag     BuiltInMethodTag     = redeemChannelMethodTag{}
	IsChannelMPredTag          BuiltInMPredicateTag = isChannelMPredTag{}
	SendChannelMPredTag        BuiltInMPredicateTag = sendChannelMPredTag{}
	RecvChannelMPredTag        BuiltInMPredicateTag = recvChannelMPredTag{}
	ClosedMPredTag             BuiltInMPredicateTag = closedMPredTag{}
	ClosureDebtMPredTag        BuiltInMPredicateTag = closureDebtMPredTag{}
	TokenMPredTag              BuiltInMPredicateTag = tokenMPredTag{}
)

// BuiltInMembers returns the tags of built-in members that should be considered during
// name resolution, in the Scala vector's order.
func BuiltInMembers() []BuiltInMemberTag {
	return []BuiltInMemberTag{
		// types
		BoolType,
		StringType,
		PermissionType,
		IntegerType,
		// signed integer types
		Rune,
		IntType,
		Int8Type,
		Int16Type,
		Int32Type,
		Int64Type,
		// unsigned integer types
		Byte,
		UIntType,
		UInt8Type,
		UInt16Type,
		UInt32Type,
		UInt64Type,
		UIntPtr,
		// float types
		Float32,
		Float64,
		// functions
		CloseFunctionTag,
		AppendFunctionTag,
		CopyFunctionTag,
		// fpredicates
		PredTrueFPredTag,
		InvariantFunctionTag,
		// methods
		BufferSizeMethodTag,
		SendGivenPermMethodTag,
		SendGotPermMethodTag,
		RecvGivenPermMethodTag,
		RecvGotPermMethodTag,
		InitChannelMethodTag,
		CreateDebtChannelMethodTag,
		RedeemChannelMethodTag,
		// mpredicates
		IsChannelMPredTag,
		SendChannelMPredTag,
		RecvChannelMPredTag,
		ClosedMPredTag,
		ClosureDebtMPredTag,
		TokenMPredTag,
	}
}
