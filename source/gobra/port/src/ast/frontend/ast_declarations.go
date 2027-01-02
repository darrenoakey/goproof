// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/ast/frontend/Ast.scala.
// Scala case-class fields and sealed type memberships; bodies and defaults are translated separately.
package frontend

import (
	"gobra-direct/util"
	"math/big"
)

type AstOption[V any] struct {
	Value   V
	Defined bool
}
// NewAstSome and NewAstNone identify source Option construction sites.
// The native value representation remains unchanged: reference identity
// and positioned occurrences require the shared source-owner migration.
func NewAstSome[V any](value V) AstOption[V] { return AstOption[V]{Value:value, Defined:true} }
func NewAstNone[V any]() AstOption[V] { return AstOption[V]{} }

type AstPair[L, R any] struct {
	First  L
	Second R
}
type AstEither[L, R any] struct {
	Left   L
	Right  R
	IsLeft bool
}

type PFunctionOrClosureDecl interface {
	PScope
	GetArgs() []PParameter
	GetResult() *PResult
	GetSpec() *PFunctionSpec
	GetBody() SourceAstOption[*SourceBodyPair]
	pFunctionOrClosureDecl()
}
type pFunctionOrClosureDeclMarker struct{}

func (pFunctionOrClosureDeclMarker) pFunctionOrClosureDecl() {}

type PFunctionOrMethodDecl interface {
	PActualMember
	PScope
	GetID() *PIdnDef
	pFunctionOrMethodDecl()
}
type pFunctionOrMethodDeclMarker struct{}

func (pFunctionOrMethodDeclMarker) pFunctionOrMethodDecl() {}

type PTypeDecl interface {
	PActualMember
	PActualStatement
	PGhostifiableStatement
	PGhostifiableMember
	PDeclaration
	GetLeft() *PIdnDef
	GetRight() PType
	pTypeDecl()
}
type pTypeDeclMarker struct{}

func (pTypeDeclMarker) pTypeDecl() {}

type PStatement interface {
	PNode
	pStatement()
}
type pStatementMarker struct{}

func (pStatementMarker) pStatement() {}

type PActualStatement interface {
	PStatement
	pActualStatement()
}
type pActualStatementMarker struct{}

func (pActualStatementMarker) pActualStatement() {}

type PGhostifiableStatement interface {
	PActualStatement
	PGhostifiable
	pGhostifiableStatement()
}
type pGhostifiableStatementMarker struct{}

func (pGhostifiableStatementMarker) pGhostifiableStatement() {}

type PSimpleStmt interface {
	PActualStatement
	pSimpleStmt()
}
type pSimpleStmtMarker struct{}

func (pSimpleStmtMarker) pSimpleStmt() {}

type PAssOp interface {
	PNode
	pAssOp()
}
type pAssOpMarker struct{}

func (pAssOpMarker) pAssOp() {}

type PExprSwitchClause interface {
	PNode
	pExprSwitchClause()
}
type pExprSwitchClauseMarker struct{}

func (pExprSwitchClauseMarker) pExprSwitchClause() {}

type PTypeSwitchClause interface {
	PNode
	pTypeSwitchClause()
}
type pTypeSwitchClauseMarker struct{}

func (pTypeSwitchClauseMarker) pTypeSwitchClause() {}

type PGeneralForStmt interface {
	PActualStatement
	pGeneralForStmt()
}
type pGeneralForStmtMarker struct{}

func (pGeneralForStmtMarker) pGeneralForStmt() {}

type PSelectClause interface {
	PNode
	pSelectClause()
}
type pSelectClauseMarker struct{}

func (pSelectClauseMarker) pSelectClause() {}

type PBuildIn interface {
	PActualExpression
	pBuildIn()
}
type pBuildInMarker struct{}

func (pBuildInMarker) pBuildIn() {}

type PLiteral interface {
	PActualExpression
	pLiteral()
}
type pLiteralMarker struct{}

func (pLiteralMarker) pLiteral() {}

type PBasicLiteral interface {
	PLiteral
	pBasicLiteral()
}
type pBasicLiteralMarker struct{}

func (pBasicLiteralMarker) pBasicLiteral() {}

type PShortCircuitMisc interface {
	PMisc
	pShortCircuitMisc()
}
type pShortCircuitMiscMarker struct{}

func (pShortCircuitMiscMarker) pShortCircuitMisc() {}

type PCompositeKey interface {
	PNode
	pCompositeKey()
}
type pCompositeKeyMarker struct{}

func (pCompositeKeyMarker) pCompositeKey() {}

type PCompositeVal interface {
	PCompositeKey
	PShortCircuitMisc
	PActualMisc
	pCompositeVal()
}
type pCompositeValMarker struct{}

func (pCompositeValMarker) pCompositeVal() {}

type PPredConstructorBase interface {
	PNode
	PGhostMisc
	GetID() *PIdnUse
	pPredConstructorBase()
}
type pPredConstructorBaseMarker struct{}

func (pPredConstructorBaseMarker) pPredConstructorBase() {}

type PLiteralType interface {
	PNode
	pLiteralType()
}
type pLiteralTypeMarker struct{}

func (pLiteralTypeMarker) pLiteralType() {}

type PTypeName interface {
	GetName() string
	PType
	GetIdentifier() PUseLikeId
	pTypeName()
}
type pTypeNameMarker struct{}

func (pTypeNameMarker) pTypeName() {}

type PUnqualifiedTypeName interface {
	PTypeName
	pUnqualifiedTypeName()
}
type pUnqualifiedTypeNameMarker struct{}

func (pUnqualifiedTypeNameMarker) pUnqualifiedTypeName() {}

type PActualPredeclaredType interface {
	PUnqualifiedTypeName
	PUseLikeId
	PActualType
	pActualPredeclaredType()
}
type pActualPredeclaredTypeMarker struct{}

func (pActualPredeclaredTypeMarker) pActualPredeclaredType() {}

type PGhostPredeclaredType interface {
	PUnqualifiedTypeName
	PUseLikeId
	PGhostType
	pGhostPredeclaredType()
}
type pGhostPredeclaredTypeMarker struct{}

func (pGhostPredeclaredTypeMarker) pGhostPredeclaredType() {}

type PIntegerType interface {
	PType
	pIntegerType()
}
type pIntegerTypeMarker struct{}

func (pIntegerTypeMarker) pIntegerType() {}

type PFloatType interface {
	PType
	pFloatType()
}
type pFloatTypeMarker struct{}

func (pFloatTypeMarker) pFloatType() {}

type PChannelType interface {
	PTypeLit
	GetElem() PType
	pChannelType()
}
type pChannelTypeMarker struct{}

func (pChannelTypeMarker) pChannelType() {}

type PStructClause interface {
	PNode
	pStructClause()
}
type pStructClauseMarker struct{}

func (pStructClauseMarker) pStructClause() {}

type PActualStructClause interface {
	PStructClause
	pActualStructClause()
}
type pActualStructClauseMarker struct{}

func (pActualStructClauseMarker) pActualStructClause() {}

type PMethodRecvType interface {
	PType
	GetTyp() *PNamedOperand
	pMethodRecvType()
}
type pMethodRecvTypeMarker struct{}

func (pMethodRecvTypeMarker) pMethodRecvType() {}

type PMethodReceivePointer interface {
	PMethodRecvType
	pMethodReceivePointer()
}
type pMethodReceivePointerMarker struct{}

func (pMethodReceivePointerMarker) pMethodReceivePointer() {}

type PInterfaceClause interface {
	PNode
	pInterfaceClause()
}
type pInterfaceClauseMarker struct{}

func (pInterfaceClauseMarker) pInterfaceClause() {}

type PIdnNode interface {
	GetName() string
	PNode
	pIdnNode()
}
type pIdnNodeMarker struct{}

func (pIdnNodeMarker) pIdnNode() {}

type PDefLikeId interface {
	PIdnNode
	pDefLikeId()
}
type pDefLikeIdMarker struct{}

func (pDefLikeIdMarker) pDefLikeId() {}

type PUseLikeId interface {
	PIdnNode
	pUseLikeId()
}
type pUseLikeIdMarker struct{}

func (pUseLikeIdMarker) pUseLikeId() {}

type PUnkLikeId interface {
	PIdnNode
	pUnkLikeId()
}
type pUnkLikeIdMarker struct{}

func (pUnkLikeIdMarker) pUnkLikeId() {}

type PLabelNode interface {
	GetName() string
	PNode
	pLabelNode()
}
type pLabelNodeMarker struct{}

func (pLabelNodeMarker) pLabelNode() {}

type PDefLikeLabel interface {
	PLabelNode
	pDefLikeLabel()
}

// PLabelNodeLhsLabel is `object PLabelNode { val lhsLabel: String = "#lhs" }` (Ast.scala:821-823).
const PLabelNodeLhsLabel = "#lhs"
type pDefLikeLabelMarker struct{}

func (pDefLikeLabelMarker) pDefLikeLabel() {}

type PUseLikeLabel interface {
	PLabelNode
	pUseLikeLabel()
}
type pUseLikeLabelMarker struct{}

func (pUseLikeLabelMarker) pUseLikeLabel() {}

type PPackageNode interface {
	GetName() string
	PNode
	pPackageNode()
}
type pPackageNodeMarker struct{}

func (pPackageNodeMarker) pPackageNode() {}

type PDefLikePkg interface {
	PPackageNode
	pDefLikePkg()
}
type pDefLikePkgMarker struct{}

func (pDefLikePkgMarker) pDefLikePkg() {}

type PUseLikePkg interface {
	PPackageNode
	pUseLikePkg()
}
type pUseLikePkgMarker struct{}

func (pUseLikePkgMarker) pUseLikePkg() {}

type PMisc interface {
	PNode
	pMisc()
}
type pMiscMarker struct{}

func (pMiscMarker) pMisc() {}

type PActualMisc interface {
	PMisc
	pActualMisc()
}
type pActualMiscMarker struct{}

func (pActualMiscMarker) pActualMisc() {}

type PParameter interface {
	GetType() PType
	PMisc
	pParameter()
}
type pParameterMarker struct{}

func (pParameterMarker) pParameter() {}

type PActualParameter interface {
	PParameter
	PActualMisc
	pActualParameter()
}
type pActualParameterMarker struct{}

func (pActualParameterMarker) pActualParameter() {}

type PReceiver interface {
	PNode
	PActualMisc
	GetTyp() PMethodRecvType
	pReceiver()
}
type pReceiverMarker struct{}

func (pReceiverMarker) pReceiver() {}

type PEmbeddedType interface {
	GetName() string
	PNode
	PActualMisc
	GetTyp() PUnqualifiedTypeName
	pEmbeddedType()
}
type pEmbeddedTypeMarker struct{}

func (pEmbeddedTypeMarker) pEmbeddedType() {}

type PGhostifier interface {
	PGhostNode
	GetActual() PNode
	pGhostifier()
}
type pGhostifierMarker struct{}

func (pGhostifierMarker) pGhostifier() {}

type PTerminationMeasure interface {
	PNode
	pTerminationMeasure()
}
type pTerminationMeasureMarker struct{}

func (pTerminationMeasureMarker) pTerminationMeasure() {}

type PSpecification interface {
	PGhostNode
	pSpecification()
}
type pSpecificationMarker struct{}

func (pSpecificationMarker) pSpecification() {}

type PFunctionSpecClause interface {
	PNode
	GetExp() PExpression
	pFunctionSpecClause()
}
type pFunctionSpecClauseMarker struct{}

func (pFunctionSpecClauseMarker) pFunctionSpecClause() {}

type PGhostMember interface {
	PMember
	PGhostNode
	pGhostMember()
}
type pGhostMemberMarker struct{}

func (pGhostMemberMarker) pGhostMember() {}

type PNameOrDot interface {
	PExpression
	pNameOrDot()
}
type pNameOrDotMarker struct{}

func (pNameOrDotMarker) pNameOrDot() {}

type PGhostStatement interface {
	PStatement
	PGhostNode
	pGhostStatement()
}
type pGhostStatementMarker struct{}

func (pGhostStatementMarker) pGhostStatement() {}

type PAssertBy interface {
	PGhostStatement
	GetExp() PExpression
	GetBlock() *PBlock
	pAssertBy()
}
type pAssertByMarker struct{}

func (pAssertByMarker) pAssertBy() {}

type PMatchExpClause interface {
	PGhostMisc
	PScope
	GetExp() PExpression
	pMatchExpClause()
}
type pMatchExpClauseMarker struct{}

func (pMatchExpClauseMarker) pMatchExpClause() {}

type PMatchPattern interface {
	PGhostMisc
	pMatchPattern()
}
type pMatchPatternMarker struct{}

func (pMatchPatternMarker) pMatchPattern() {}

type PPermission interface {
	PGhostExpression
	pPermission()
}
type pPermissionMarker struct{}

func (pPermissionMarker) pPermission() {}

type PGhostCollectionLiteral interface {
	GetTyp() PType
	GetExprs() []PExpression
	pGhostCollectionLiteral()
}
type pGhostCollectionLiteralMarker struct{}

func (pGhostCollectionLiteralMarker) pGhostCollectionLiteral() {}

type PSetExp interface {
	PUnorderedGhostCollectionExp
	pSetExp()
}
type pSetExpMarker struct{}

func (pSetExpMarker) pSetExp() {}

type PMultisetExp interface {
	PUnorderedGhostCollectionExp
	pMultisetExp()
}
type pMultisetExpMarker struct{}

func (pMultisetExpMarker) pMultisetExp() {}

type PGhostType interface {
	PType
	PGhostNode
	pGhostType()
}
type pGhostTypeMarker struct{}

func (pGhostTypeMarker) pGhostType() {}

type PGhostLiteralType interface {
	PGhostType
	PLiteralType
	pGhostLiteralType()
}
type pGhostLiteralTypeMarker struct{}

func (pGhostLiteralTypeMarker) pGhostLiteralType() {}

type PDomainClause interface {
	PNode
	pDomainClause()
}
type pDomainClauseMarker struct{}

func (pDomainClauseMarker) pDomainClause() {}

type PGhostMisc interface {
	PMisc
	PGhostNode
	pGhostMisc()
}
type pGhostMiscMarker struct{}

func (pGhostMiscMarker) pGhostMisc() {}

// Ast.scala:173.
type PConstDecl struct {
	pActualMemberMarker
	pActualStatementMarker
	pDeclarationMarker
	pGhostifiableMarker
	pGhostifiableMemberMarker
	pGhostifiableStatementMarker
	pMemberMarker
	pNodeMarker
	pStatementMarker
	Specs SourceConstSpecsVector
}

// Ast.scala:175.
type PConstSpec struct {
	pNodeMarker
	Typ   SourceAstOption[PType]
	Right SourceConstRightVector
	Left  SourceDefLikeIDsVector
}

// Ast.scala:177.
type PVarDecl struct {
	pActualMemberMarker
	pActualStatementMarker
	pDeclarationMarker
	pGhostifiableMarker
	pGhostifiableMemberMarker
	pGhostifiableStatementMarker
	pMemberMarker
	pNodeMarker
	pStatementMarker
	Typ         SourceAstOption[PType]
	Right       SourceVarDeclRightVector
	Left        SourceDefLikeIDsVector
	Addressable SourceAddressabilityVector
}

// Ast.scala:190.
type PFunctionDecl struct {
	pActualMemberMarker
	pCodeRootMarker
	pCodeRootWithResultMarker
	pCodeRootWithSpecMarker
	pFunctionOrClosureDeclMarker
	pFunctionOrMethodDeclMarker
	pGhostifiableMarker
	pGhostifiableMemberMarker
	pMemberMarker
	pNodeMarker
	pScopeMarker
	pWithBodyMarker
	Id     *PIdnDef
	Args   SourceParameterVector
	Result *PResult
	Spec   *PFunctionSpec
	Body   SourceAstOption[*SourceBodyPair]
}

// Ast.scala:198.
type PMethodDecl struct {
	pActualMemberMarker
	pCodeRootMarker
	pCodeRootWithResultMarker
	pCodeRootWithSpecMarker
	pDependentDefMarker
	pFunctionOrMethodDeclMarker
	pGhostifiableMarker
	pGhostifiableMemberMarker
	pMemberMarker
	pNodeMarker
	pScopeMarker
	pWithBodyMarker
	Id       *PIdnDef
	Receiver PReceiver
	Args     SourceParameterVector
	Result   *PResult
	Spec     *PFunctionSpec
	Body     SourceAstOption[*SourceBodyPair]
}

// Ast.scala:214.
type PTypeDef struct {
	pActualMemberMarker
	pActualStatementMarker
	pDeclarationMarker
	pGhostifiableMarker
	pGhostifiableMemberMarker
	pGhostifiableStatementMarker
	pMemberMarker
	pNodeMarker
	pStatementMarker
	pTypeDeclMarker
	Right PType
	Left  *PIdnDef
}

// Ast.scala:216.
type PTypeAlias struct {
	pActualMemberMarker
	pActualStatementMarker
	pDeclarationMarker
	pGhostifiableMarker
	pGhostifiableMemberMarker
	pGhostifiableStatementMarker
	pMemberMarker
	pNodeMarker
	pStatementMarker
	pTypeDeclMarker
	Right PType
	Left  *PIdnDef
}

// Ast.scala:229.
type PLabeledStmt struct {
	pActualStatementMarker
	pGhostifiableMarker
	pGhostifiableStatementMarker
	pNodeMarker
	pStatementMarker
	Label *PLabelDef
	Stmt  PStatement
}

// Ast.scala:234.
type PEmptyStmt struct {
	pActualStatementMarker
	pGhostifiableMarker
	pGhostifiableStatementMarker
	pNodeMarker
	pSimpleStmtMarker
	pStatementMarker
}

// Ast.scala:236.
type PExpressionStmt struct {
	pActualStatementMarker
	pGhostifiableMarker
	pGhostifiableStatementMarker
	pNodeMarker
	pSimpleStmtMarker
	pStatementMarker
	Exp PExpression
}

// Ast.scala:238.
type PSendStmt struct {
	pActualStatementMarker
	pNodeMarker
	pSimpleStmtMarker
	pStatementMarker
	Channel PExpression
	Msg     PExpression
}

// Ast.scala:240.
type PAssignment struct {
	pActualStatementMarker
	pGhostifiableMarker
	pGhostifiableStatementMarker
	pNodeMarker
	pSimpleStmtMarker
	pStatementMarker
	Right SourceAssignmentRightVector
	Left  SourceAssigneeVector
}

// Ast.scala:243.
type PAssignmentWithOp struct {
	pActualStatementMarker
	pGhostifiableMarker
	pGhostifiableStatementMarker
	pNodeMarker
	pSimpleStmtMarker
	pStatementMarker
	Right PExpression
	Op    PAssOp
	Left  PAssignee
}

// Ast.scala:247.
type PAddOp struct {
	pAssOpMarker
	pNodeMarker
}

// Ast.scala:249.
type PSubOp struct {
	pAssOpMarker
	pNodeMarker
}

// Ast.scala:251.
type PMulOp struct {
	pAssOpMarker
	pNodeMarker
}

// Ast.scala:253.
type PDivOp struct {
	pAssOpMarker
	pNodeMarker
}

// Ast.scala:255.
type PModOp struct {
	pAssOpMarker
	pNodeMarker
}

// Ast.scala:257.
type PBitAndOp struct {
	pAssOpMarker
	pNodeMarker
}

// Ast.scala:259.
type PBitOrOp struct {
	pAssOpMarker
	pNodeMarker
}

// Ast.scala:261.
type PBitXorOp struct {
	pAssOpMarker
	pNodeMarker
}

// Ast.scala:263.
type PBitClearOp struct {
	pAssOpMarker
	pNodeMarker
}

// Ast.scala:265.
type PShiftLeftOp struct {
	pAssOpMarker
	pNodeMarker
}

// Ast.scala:267.
type PShiftRightOp struct {
	pAssOpMarker
	pNodeMarker
}

// Ast.scala:269.
type PShortVarDecl struct {
	pActualStatementMarker
	pGhostifiableMarker
	pGhostifiableStatementMarker
	pNodeMarker
	pSimpleStmtMarker
	pStatementMarker
	Right       SourceMeasureTupleVector
	Left        SourceUnkLikeIdVector
	Addressable SourceAddressabilityVector
}

// Ast.scala:271.
type PIfStmt struct {
	pActualStatementMarker
	pGhostifiableMarker
	pGhostifiableStatementMarker
	pNodeMarker
	pScopeMarker
	pStatementMarker
	Ifs SourceIfClausesVector
	Els SourceAstOption[*PBlock]
}

// Ast.scala:273.
type PIfClause struct {
	pNodeMarker
	Pre       SourceAstOption[PSimpleStmt]
	Condition PExpression
	Body      *PBlock
}

// Ast.scala:275.
type PExprSwitchStmt struct {
	pActualStatementMarker
	pGhostifiableMarker
	pGhostifiableStatementMarker
	pNodeMarker
	pScopeMarker
	pStatementMarker
	Pre   SourceAstOption[PSimpleStmt]
	Exp   PExpression
	Cases SourceExprSwitchCasesVector
	Dflt  SourceSwitchDefaultBlocksVector
}

// Ast.scala:279.
type PExprSwitchDflt struct {
	pExprSwitchClauseMarker
	pNodeMarker
	Body *PBlock
}

// Ast.scala:281.
type PExprSwitchCase struct {
	pExprSwitchClauseMarker
	pNodeMarker
	Left SourceExprSwitchCaseLeftVector
	Body *PBlock
}

// Ast.scala:283.
type PTypeSwitchStmt struct {
	pActualStatementMarker
	pGhostifiableMarker
	pGhostifiableStatementMarker
	pNodeMarker
	pScopeMarker
	pStatementMarker
	Pre    SourceAstOption[PSimpleStmt]
	Exp    PExpression
	Binder SourceAstOption[*PIdnDef]
	Cases  SourceTypeSwitchCasesVector
	Dflt   SourceSwitchDefaultBlocksVector
}

// Ast.scala:287.
type PTypeSwitchDflt struct {
	pNodeMarker
	pTypeSwitchClauseMarker
	Body *PBlock
}

// Ast.scala:289.
type PTypeSwitchCase struct {
	pNodeMarker
	pTypeSwitchClauseMarker
	Left SourceTypeSwitchCaseLeftVector
	Body *PBlock
}

// Ast.scala:293.
type PForStmt struct {
	pActualStatementMarker
	pGeneralForStmtMarker
	pGhostifiableMarker
	pGhostifiableStatementMarker
	pNodeMarker
	pScopeMarker
	pStatementMarker
	Pre  SourceAstOption[PSimpleStmt]
	Cond PExpression
	Post SourceAstOption[PSimpleStmt]
	Spec *PLoopSpec
	Body *PBlock
}

// Ast.scala:295.
type PAssForRange struct {
	pActualStatementMarker
	pGeneralForStmtMarker
	pGhostifiableMarker
	pGhostifiableStatementMarker
	pNodeMarker
	pScopeMarker
	pStatementMarker
	Range *PRange
	Ass   SourceAssigneeVector
	Spec  *PLoopSpec
	Body  *PBlock
}

// Ast.scala:297.
type PShortForRange struct {
	pActualStatementMarker
	pGeneralForStmtMarker
	pGhostifiableMarker
	pGhostifiableStatementMarker
	pNodeMarker
	pScopeMarker
	pStatementMarker
	Range       *PRange
	Shorts      SourceUnkLikeIdVector
	Addressable SourceAddressabilityVector
	Spec        *PLoopSpec
	Body        *PBlock
}

// Ast.scala:299.
type PGoStmt struct {
	pActualStatementMarker
	pNodeMarker
	pStatementMarker
	Exp PExpression
}

// Ast.scala:302.
type PDeferStmt struct {
	pActualStatementMarker
	pGhostifiableMarker
	pGhostifiableStatementMarker
	pNodeMarker
	pStatementMarker
	Exp PDeferrable
}

// Ast.scala:304.
type PSelectStmt struct {
	pActualStatementMarker
	pNodeMarker
	pScopeMarker
	pStatementMarker
	Send SourceSelectSendVector
	Rec  SourceSelectRecvVector
	ARec SourceSelectAssRecvVector
	SRec SourceSelectShortRecvVector
	Dflt SourceSelectDfltVector
}

// Ast.scala:308.
type PSelectDflt struct {
	pNodeMarker
	pSelectClauseMarker
	Body *PBlock
}

// Ast.scala:310.
type PSelectSend struct {
	pNodeMarker
	pSelectClauseMarker
	Send *PSendStmt
	Body *PBlock
}

// Ast.scala:312.
type PSelectRecv struct {
	pNodeMarker
	pSelectClauseMarker
	Recv *PReceive
	Body *PBlock
}

// Ast.scala:314.
type PSelectAssRecv struct {
	pNodeMarker
	pSelectClauseMarker
	Recv *PReceive
	Ass  SourceAssigneeVector
	Body *PBlock
}

// Ast.scala:316.
type PSelectShortRecv struct {
	pNodeMarker
	pSelectClauseMarker
	Recv   *PReceive
	Shorts SourceIdnUnkVector
	Body   *PBlock
}

// Ast.scala:318.
type PReturn struct {
	pActualStatementMarker
	pNodeMarker
	pStatementMarker
	Exps SourceMeasureTupleVector
}

// Ast.scala:320.
type PBreak struct {
	pActualStatementMarker
	pNodeMarker
	pStatementMarker
	Label SourceAstOption[*PLabelUse]
}

// Ast.scala:322.
type PContinue struct {
	pActualStatementMarker
	pNodeMarker
	pStatementMarker
	Label SourceAstOption[*PLabelUse]
}

// Ast.scala:324.
type PGoto struct {
	pActualStatementMarker
	pNodeMarker
	pStatementMarker
	Label *PLabelUse
}

// Ast.scala:329.
type PBlock struct {
	pActualStatementMarker
	pGhostifiableMarker
	pGhostifiableStatementMarker
	pNodeMarker
	pScopeMarker
	pStatementMarker
	Stmts SourceStatementVector
}

// Ast.scala:338.
type PCritical struct {
	pActualStatementMarker
	pGhostifiableMarker
	pGhostifiableStatementMarker
	pNodeMarker
	pStatementMarker
	Expr  PExpression
	Stmts SourceStatementVector
}

// Ast.scala:340.
type PSeq struct {
	pActualStatementMarker
	pGhostifiableMarker
	pGhostifiableStatementMarker
	pNodeMarker
	pStatementMarker
	Stmts SourceStatementVector
}

// Ast.scala:349.
type POutline struct {
	pActualStatementMarker
	pNodeMarker
	pProofAnnotationMarker
	pStatementMarker
	Body PStatement
	Spec *PFunctionSpec
}

// Ast.scala:376.
type PBlankIdentifier struct {
	pActualExpressionMarker
	pAssigneeMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
}

// Ast.scala:378.
type PNamedOperand struct {
	pTypeNameDerived
	pActualExpressionMarker
	pActualTypeMarker
	pAssigneeMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionAndTypeMarker
	pExpressionOrTypeMarker
	pLiteralTypeMarker
	pNameOrDotMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	Id *PIdnUse
}

// Ast.scala:380.
type PIota struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
}

// Ast.scala:429.
type PBoolLit struct {
	pActualExpressionMarker
	pBasicLiteralMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pLiteralMarker
	pNodeMarker
	Lit bool
}

// Ast.scala:433.
type PIntLit struct {
	pActualExpressionMarker
	pBasicLiteralMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pLiteralMarker
	pNodeMarker
	pNumExpressionMarker
	Lit  *big.Int
	Base util.NumBase
}

// Ast.scala:436.
type PFloatLit struct {
	pActualExpressionMarker
	pBasicLiteralMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pLiteralMarker
	pNodeMarker
	pNumExpressionMarker
	Lit *big.Float

	// decimalText is the canonical decimal value including scale. It is
	// separate from the binary approximation used by existing consumers,
	// and is not a separate Scala case-class equality field.
	decimalText string
	// parsedToken retains source provenance, not an additional AST product field.
	parsedToken string
	// Parser construction alone can retain certified immutable source value
	// and native binary projection evidence; it is not a Product field.
	parsedWitness *parsedSourceFloatWitness
}

// NewPFloatLit retains the canonical BigDecimal spelling alongside the numeric value.
func NewPFloatLit(lit *big.Float, decimalText string) *PFloatLit {
	return &PFloatLit{Lit: lit, decimalText: decimalText}
}

// NewParsedPFloatLit retains the actual FLOAT_LIT token as well as the
// normalized display value. Hexadecimal tokens retain the JDK 21 selected
// decimal projection; the numeric carrier still uses native big.Float.
func NewParsedPFloatLit(lit *big.Float, decimalText, token string) *PFloatLit {
	return &PFloatLit{Lit: lit, decimalText: decimalText, parsedToken: token}
}

// ParsedFloatLiteralToken returns the original token, if the node still
// represents an unchanged parser-produced literal.
func (n *PFloatLit) ParsedFloatLiteralToken() (string, bool) {
	return n.parsedToken, n.parsedToken != ""
}

// CopyFloatLiteral preserves decimal value and parser provenance while dropping
// PNode caches. The rewriter supplies the copied node's self and position.
func (n *PFloatLit) CopyFloatLiteral() *PFloatLit {
	return &PFloatLit{Lit: n.Lit, decimalText: n.decimalText, parsedToken: n.parsedToken, parsedWitness: n.parsedWitness}
}

// Ast.scala:438.
type PNilLit struct {
	pActualExpressionMarker
	pBasicLiteralMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pLiteralMarker
	pNodeMarker
}

// Ast.scala:440.
type PStringLit struct {
	pActualExpressionMarker
	pBasicLiteralMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pLiteralMarker
	pNodeMarker
	Lit util.GoString
}

// Ast.scala:442.
type PCompositeLit struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pLiteralMarker
	pNodeMarker
	Typ PLiteralType
	Lit *PLiteralValue
}

// Ast.scala:453.
type PCompositeLitOrPredConstructor struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Typ PLiteralType
	Lit *PLiteralValue
}

// Ast.scala:457.
type PLiteralValue struct {
	pActualMiscMarker
	pMiscMarker
	pNodeMarker
	pShortCircuitMiscMarker
	Elems SourceLiteralElemsVector
}

// Ast.scala:459.
type PKeyedElement struct {
	pActualMiscMarker
	pMiscMarker
	pNodeMarker
	pShortCircuitMiscMarker
	Key SourceAstOption[PCompositeKey]
	Exp PCompositeVal
}

// Ast.scala:463.
type PIdentifierKey struct {
	pCompositeKeyMarker
	pNodeMarker
	Id *PIdnUse
}

// Ast.scala:467.
type PExpCompositeVal struct {
	pActualMiscMarker
	pCompositeKeyMarker
	pCompositeValMarker
	pMiscMarker
	pNodeMarker
	pShortCircuitMiscMarker
	Exp PExpression
}

// Ast.scala:469.
type PLitCompositeVal struct {
	pActualMiscMarker
	pCompositeKeyMarker
	pCompositeValMarker
	pMiscMarker
	pNodeMarker
	pShortCircuitMiscMarker
	Lit *PLiteralValue
}

// Source body vals, not Scala Product constructor fields.
type pFunctionLitDerived struct {
	args SourceParameterVector
	result *PResult
	spec *PFunctionSpec
	body SourceAstOption[*SourceBodyPair]
}

// Ast.scala:471.
type PFunctionLit struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pLiteralMarker
	pNodeMarker
	pFunctionLitDerived
	Id   SourceAstOption[*PIdnDef]
	Decl *PClosureDecl
}

// Ast.scala:478.
type PClosureDecl struct {
	pActualMiscMarker
	pCodeRootMarker
	pCodeRootWithResultMarker
	pCodeRootWithSpecMarker
	pFunctionOrClosureDeclMarker
	pMiscMarker
	pNodeMarker
	pScopeMarker
	pWithBodyMarker
	Args   SourceParameterVector
	Result *PResult
	Spec   *PFunctionSpec
	Body   SourceAstOption[*SourceBodyPair]
}

// Source body vals, not Scala Product constructor fields. The anonymous,
// unexported storage follows the other non-product node state exclusions.
type pClosureSpecDerived struct {
	paramKeys SourceBackendAnnotationValuesVector
	paramExprs SourceMeasureTupleVector
}

// Ast.scala:483.
type PClosureSpecInstance struct {
	pGhostMiscMarker
	pGhostNodeMarker
	pMiscMarker
	pNodeMarker
	pClosureSpecDerived
	Func   PNameOrDot
	Params SourceClosureSpecParamsVector
}

// Ast.scala:490.
type PClosureImplements struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Closure PExpression
	Spec    *PClosureSpecInstance
}

// Ast.scala:492.
type PClosureImplProof struct {
	pActualStatementMarker
	pNodeMarker
	pProofAnnotationMarker
	pScopeMarker
	pStatementMarker
	Impl  *PClosureImplements
	Block *PBlock
}

// Ast.scala:496.
type PInvoke struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Base   PExpressionOrType
	Args   SourceInvokeArgsVector
	Spec   SourceAstOption[*PClosureSpecInstance]
	Reveal bool
}

// Ast.scala:502.
type PDot struct {
	pTypeNameDerived
	pActualExpressionMarker
	pActualTypeMarker
	pAssigneeMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionAndTypeMarker
	pExpressionOrTypeMarker
	pLiteralTypeMarker
	pNameOrDotMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	Base PExpressionOrType
	Id   *PIdnUse
}

// Ast.scala:504.
type PIndexedExp struct {
	pActualExpressionMarker
	pAssigneeMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Base  PExpression
	Index PExpression
}

// Ast.scala:543.
type PSliceExp struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Base PExpression
	Low  SourceAstOption[PExpression]
	High SourceAstOption[PExpression]
	Cap  SourceAstOption[PExpression]
}

// Ast.scala:545.
type PUnpackSlice struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Elem PExpression
}

// Ast.scala:547.
type PTypeAssertion struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Base PExpression
	Typ  PType
}

// Ast.scala:606.
type PUnfolding struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pProofAnnotationMarker
	Pred *PPredicateAccess
	Op   PExpression
}

// Ast.scala:610.
type PAsserting struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pProofAnnotationMarker
	Ass PExpression
	Op  PExpression
}

// Ast.scala:614.
type PLet struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	pProofAnnotationMarker
	pScopeMarker
	Ass *PShortVarDecl
	Op  PExpression
}

// Ast.scala:627.
type PMake struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Typ  PType
	Args SourceMakeArgsVector
}

// Ast.scala:633.
type PNew struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Typ PType
}

// Ast.scala:638.
type PFPredBase struct {
	pGhostMiscMarker
	pGhostNodeMarker
	pMiscMarker
	pNodeMarker
	pPredConstructorBaseMarker
	Id *PIdnUse
}

// Source body vals, not Scala Product constructor fields.
type pDottedBaseDerived struct {
	id *PIdnUse
	recv PExpressionOrType
}

// Ast.scala:639.
type PDottedBase struct {
	pGhostMiscMarker
	pGhostNodeMarker
	pMiscMarker
	pNodeMarker
	pPredConstructorBaseMarker
	pDottedBaseDerived
	RecvWithId *PDot
}

// Ast.scala:643.
type PPredConstructor struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Id   PPredConstructorBase
	Args SourcePredArgsVector
}

// Ast.scala:690.
type PBoolType struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pIdnNodeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:691.
type PStringType struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pIdnNodeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:692.
type PPermissionType struct {
	pExpressionOrTypeMarker
	pGhostNodeMarker
	pGhostPredeclaredTypeMarker
	pGhostTypeMarker
	pIdnNodeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:693.
type PIntegerGhostType struct {
	pExpressionOrTypeMarker
	pGhostNodeMarker
	pGhostPredeclaredTypeMarker
	pGhostTypeMarker
	pIdnNodeMarker
	pIntegerTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:696.
type PIntType struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pIdnNodeMarker
	pIntegerTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:697.
type PInt8Type struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pIdnNodeMarker
	pIntegerTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:698.
type PInt16Type struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pIdnNodeMarker
	pIntegerTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:699.
type PInt32Type struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pIdnNodeMarker
	pIntegerTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:700.
type PInt64Type struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pIdnNodeMarker
	pIntegerTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:701.
type PRune struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pIdnNodeMarker
	pIntegerTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:703.
type PUIntType struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pIdnNodeMarker
	pIntegerTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:704.
type PUInt8Type struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pIdnNodeMarker
	pIntegerTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:705.
type PUInt16Type struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pIdnNodeMarker
	pIntegerTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:706.
type PUInt32Type struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pIdnNodeMarker
	pIntegerTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:707.
type PUInt64Type struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pIdnNodeMarker
	pIntegerTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:708.
type PByte struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pIdnNodeMarker
	pIntegerTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:709.
type PUIntPtr struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pIdnNodeMarker
	pIntegerTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:712.
type PFloat32 struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pFloatTypeMarker
	pIdnNodeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:713.
type PFloat64 struct {
	pActualPredeclaredTypeMarker
	pActualTypeMarker
	pExpressionOrTypeMarker
	pFloatTypeMarker
	pIdnNodeMarker
	pNodeMarker
	pTypeMarker
	pTypeNameMarker
	pUnqualifiedTypeNameMarker
	pUseLikeIdMarker
}

// Ast.scala:721.
type PArrayType struct {
	pActualTypeMarker
	pExpressionOrTypeMarker
	pLiteralTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeLitMarker
	Len  PExpression
	Elem PType
}

// Ast.scala:723.
type PImplicitSizeArrayType struct {
	pLiteralTypeMarker
	pNodeMarker
	Elem PType
}

// Ast.scala:725.
type PSliceType struct {
	pActualTypeMarker
	pExpressionOrTypeMarker
	pLiteralTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeLitMarker
	Elem PType
}

// Ast.scala:727.
type PVariadicType struct {
	pActualTypeMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeLitMarker
	Elem PType
}

// Ast.scala:729.
type PMapType struct {
	pActualTypeMarker
	pExpressionOrTypeMarker
	pLiteralTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeLitMarker
	Key  PType
	Elem PType
}

// Ast.scala:735.
type PBiChannelType struct {
	pActualTypeMarker
	pChannelTypeMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeLitMarker
	Elem PType
}

// Ast.scala:737.
type PSendChannelType struct {
	pActualTypeMarker
	pChannelTypeMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeLitMarker
	Elem PType
}

// Ast.scala:739.
type PRecvChannelType struct {
	pActualTypeMarker
	pChannelTypeMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeLitMarker
	Elem PType
}

// Ast.scala:743.
type PStructType struct {
	pStructTypeDerived
	pActualTypeMarker
	pExpressionOrTypeMarker
	pLiteralTypeMarker
	pNodeMarker
	pScopeMarker
	pTypeMarker
	pTypeLitMarker
	pUnorderedScopeMarker
	Clauses SourceStructClausesVector
}

// Ast.scala:761.
type PFieldDecls struct {
	pActualStructClauseMarker
	pNodeMarker
	pStructClauseMarker
	Fields SourceFieldDeclsVector
}

// Ast.scala:763.
type PFieldDecl struct {
	pDependentDefMarker
	pNodeMarker
	Id  *PIdnDef
	Typ PType
}

// Ast.scala:765.
type PEmbeddedDecl struct {
	pActualStructClauseMarker
	pDependentDefMarker
	pNodeMarker
	pStructClauseMarker
	Typ PEmbeddedType
	Id  *PIdnDef
}

// Ast.scala:773.
type PMethodReceiveName struct {
	pActualTypeMarker
	pExpressionOrTypeMarker
	pMethodRecvTypeMarker
	pNodeMarker
	pTypeMarker
	Typ *PNamedOperand
}

// Ast.scala:777.
type PMethodReceiveActualPointer struct {
	pActualTypeMarker
	pExpressionOrTypeMarker
	pMethodReceivePointerMarker
	pMethodRecvTypeMarker
	pNodeMarker
	pTypeMarker
	Typ *PNamedOperand
}

// Ast.scala:779.
type PMethodReceiveGhostPointer struct {
	pExpressionOrTypeMarker
	pGhostNodeMarker
	pGhostTypeMarker
	pMethodReceivePointerMarker
	pMethodRecvTypeMarker
	pNodeMarker
	pTypeMarker
	Typ *PNamedOperand
}

// Ast.scala:784.
type PFunctionType struct {
	pActualTypeMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pScopeMarker
	pTypeMarker
	pTypeLitMarker
	Args   SourceParameterVector
	Result *PResult
}

// Ast.scala:786.
type PInterfaceType struct {
	pActualTypeMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pScopeMarker
	pTypeMarker
	pTypeLitMarker
	pUnorderedScopeMarker
	Embedded  SourceInterfaceEmbeddedVector
	MethSpecs SourceInterfaceMethodSpecsVector
	PredSpecs SourceInterfacePredSpecsVector
}

// Ast.scala:794.
type PInterfaceName struct {
	pInterfaceClauseMarker
	pNodeMarker
	Typ PTypeName
}

// Ast.scala:798.
type PMethodSig struct {
	pCodeRootMarker
	pCodeRootWithResultMarker
	pCodeRootWithSpecMarker
	pDependentDefMarker
	pInterfaceClauseMarker
	pNodeMarker
	pScopeMarker
	Id      *PIdnDef
	Args    SourceParameterVector
	Result  *PResult
	Spec    *PFunctionSpec
	IsGhost bool
}

// Ast.scala:813.
type PIdnDef struct {
	pDefLikeIdMarker
	pIdnNodeMarker
	pNodeMarker
	Name string
}

// Ast.scala:814.
type PIdnUse struct {
	pIdnNodeMarker
	pNodeMarker
	pUseLikeIdMarker
	Name string
}

// Ast.scala:815.
type PIdnUnk struct {
	pIdnNodeMarker
	pNodeMarker
	pUnkLikeIdMarker
	Name string
}

// Ast.scala:828.
type PLabelDef struct {
	pDefLikeLabelMarker
	pLabelNodeMarker
	pNodeMarker
	Name string
}

// Ast.scala:829.
type PLabelUse struct {
	pLabelNodeMarker
	pNodeMarker
	pUseLikeLabelMarker
	Name string
}

// Ast.scala:838.
type PPkgDef struct {
	pDefLikePkgMarker
	pNodeMarker
	pPackageNodeMarker
	Name PPkg
}

// Ast.scala:839.
type PPkgUse struct {
	pNodeMarker
	pPackageNodeMarker
	pUseLikePkgMarker
	Name PPkg
}

// Ast.scala:842.
type PWildcard struct {
	pDefLikeIdMarker
	pIdnNodeMarker
	pNodeMarker
	pUnkLikeIdMarker
	pUseLikeIdMarker
}

// Ast.scala:855.
type PRange struct {
	pActualMiscMarker
	pMiscMarker
	pNodeMarker
	Exp        PExpression
	Enumerated PUnkLikeId
}

// Ast.scala:863.
type PNamedParameter struct {
	pActualMiscMarker
	pActualParameterMarker
	pMiscMarker
	pNodeMarker
	pParameterMarker
	Id  *PIdnDef
	Typ PType
}

// Ast.scala:865.
type PUnnamedParameter struct {
	pActualMiscMarker
	pActualParameterMarker
	pMiscMarker
	pNodeMarker
	pParameterMarker
	Typ PType
}

// Ast.scala:871.
type PNamedReceiver struct {
	pActualMiscMarker
	pMiscMarker
	pNodeMarker
	pReceiverMarker
	Id          *PIdnDef
	Typ         PMethodRecvType
	Addressable bool
}

// Ast.scala:873.
type PUnnamedReceiver struct {
	pActualMiscMarker
	pMiscMarker
	pNodeMarker
	pReceiverMarker
	Typ PMethodRecvType
}

// Ast.scala:876.
type PResult struct {
	pActualMiscMarker
	pMiscMarker
	pNodeMarker
	Outs SourceResultOutsVector
}

// Ast.scala:883.
type PEmbeddedName struct {
	pActualMiscMarker
	pEmbeddedTypeMarker
	pMiscMarker
	pNodeMarker
	Typ PUnqualifiedTypeName
}

// Ast.scala:885.
type PEmbeddedPointer struct {
	pActualMiscMarker
	pEmbeddedTypeMarker
	pMiscMarker
	pNodeMarker
	Typ PUnqualifiedTypeName
}

// Ast.scala:907.
type PWildcardMeasure struct {
	pNodeMarker
	pTerminationMeasureMarker
	Cond SourceAstOption[PExpression]
}

// Ast.scala:908.
type PTupleTerminationMeasure struct {
	pNodeMarker
	pTerminationMeasureMarker
	Tuple SourceMeasureTupleVector
	Cond  SourceAstOption[PExpression]
}

// Ast.scala:919.
type PRequires struct {
	pFunctionSpecClauseMarker
	pNodeMarker
	Exp PExpression
}

// Ast.scala:920.
type PPreserves struct {
	pFunctionSpecClauseMarker
	pNodeMarker
	Exp PExpression
}

// Ast.scala:921.
type PEnsures struct {
	pFunctionSpecClauseMarker
	pNodeMarker
	Exp PExpression
}

// Ast.scala:923.
type PFunctionSpec struct {
	pGhostNodeMarker
	pNodeMarker
	pSpecificationMarker
	Clauses             SourceFunctionSpecClausesVector
	TerminationMeasures SourceFunctionSpecMeasuresVector
	BackendAnnotations  SourceFunctionSpecAnnotationsVector
	IsPure              bool
	IsTrusted           bool
	IsOpaque            bool
	IsAtomic            bool
	OpensInvs           bool
	MayBeUsedInInit     bool
}

// Ast.scala:946.
type PBackendAnnotation struct {
	pGhostMiscMarker
	pGhostNodeMarker
	pMiscMarker
	pNodeMarker
	Key    string
	Values SourceBackendAnnotationValuesVector
}

// Ast.scala:948.
type PBodyParameterInfo struct {
	pNodeMarker
	ShareableParameters SourceShareableParametersVector
}

// Ast.scala:958.
type PLoopSpec struct {
	pGhostNodeMarker
	pNodeMarker
	pSpecificationMarker
	Invariants         SourceLoopInvariantsVector
	TerminationMeasure SourceAstOption[PTerminationMeasure]
}

// Ast.scala:970.
type PExplicitGhostMember struct {
	pGhostMemberMarker
	pGhostNodeMarker
	pGhostifierMarker
	pMemberMarker
	pNodeMarker
	Actual PGhostifiableMember
}

// Ast.scala:980.
type PClosureSpecDecl struct {
	pCodeRootMarker
	pCodeRootWithResultMarker
	pCodeRootWithSpecMarker
	pFunctionOrClosureDeclMarker
	pGhostMemberMarker
	pGhostNodeMarker
	pMemberMarker
	pNodeMarker
	pScopeMarker
	Id      *PIdnDef
	Args    SourceParameterVector
	Result  *PResult
	Spec    *PFunctionSpec
	IsGhost bool
}

// Ast.scala:990.
type PFPredicateDecl struct {
	pCodeRootMarker
	pGhostMemberMarker
	pGhostNodeMarker
	pMemberMarker
	pNodeMarker
	pScopeMarker
	Id   *PIdnDef
	Args SourceParameterVector
	Body SourceAstOption[PExpression]
}

// Ast.scala:996.
type PMPredicateDecl struct {
	pCodeRootMarker
	pDependentDefMarker
	pGhostMemberMarker
	pGhostNodeMarker
	pMemberMarker
	pNodeMarker
	pScopeMarker
	Id       *PIdnDef
	Receiver PReceiver
	Args     SourceParameterVector
	Body     SourceAstOption[PExpression]
}

// Ast.scala:1003.
type PMPredicateSig struct {
	pCodeRootMarker
	pDependentDefMarker
	pInterfaceClauseMarker
	pNodeMarker
	pScopeMarker
	Id   *PIdnDef
	Args SourceParameterVector
}

// Ast.scala:1005.
type PImplementationProof struct {
	pActualMemberMarker
	pMemberMarker
	pNodeMarker
	pProofAnnotationMarker
	SubT         PType
	SuperT       PType
	Alias        SourceImplementationProofAliasesVector
	MemberProofs SourceMethodImplementationProofsVector
}

// Ast.scala:1013.
type PMethodImplementationProof struct {
	pActualMiscMarker
	pCodeRootMarker
	pCodeRootWithResultMarker
	pMiscMarker
	pNodeMarker
	pProofAnnotationMarker
	pScopeMarker
	pWithBodyMarker
	Id       *PIdnUse
	Receiver PParameter
	Args     SourceParameterVector
	Result   *PResult
	IsPure   bool
	Body     SourceAstOption[*SourceBodyPair]
}

// Ast.scala:1024.
type PImplementationProofPredicateAlias struct {
	pGhostMiscMarker
	pGhostNodeMarker
	pMiscMarker
	pNodeMarker
	Left  *PIdnUse
	Right PNameOrDot
}

// Ast.scala:1034.
type PExplicitGhostStatement struct {
	pGhostNodeMarker
	pGhostStatementMarker
	pGhostifierMarker
	pNodeMarker
	pStatementMarker
	Actual PStatement
}

// Ast.scala:1036.
type PAssert struct {
	pGhostNodeMarker
	pGhostStatementMarker
	pNodeMarker
	pStatementMarker
	Exp PExpression
}

// Ast.scala:1043.
type PAssertByProof struct {
	pAssertByMarker
	pGhostNodeMarker
	pGhostStatementMarker
	pNodeMarker
	pStatementMarker
	Exp   PExpression
	Block *PBlock
}

// Ast.scala:1045.
type PAssertByContra struct {
	pAssertByMarker
	pGhostNodeMarker
	pGhostStatementMarker
	pNodeMarker
	pStatementMarker
	Exp   PExpression
	Block *PBlock
}

// Ast.scala:1047.
type PRefute struct {
	pGhostNodeMarker
	pGhostStatementMarker
	pNodeMarker
	pStatementMarker
	Exp PExpression
}

// Ast.scala:1049.
type PAssume struct {
	pGhostNodeMarker
	pGhostStatementMarker
	pNodeMarker
	pStatementMarker
	Exp PExpression
}

// Ast.scala:1051.
type PExhale struct {
	pGhostNodeMarker
	pGhostStatementMarker
	pNodeMarker
	pStatementMarker
	Exp PExpression
}

// Ast.scala:1053.
type PInhale struct {
	pGhostNodeMarker
	pGhostStatementMarker
	pNodeMarker
	pStatementMarker
	Exp PExpression
}

// Ast.scala:1055.
type PFold struct {
	pDeferrableMarker
	pGhostNodeMarker
	pGhostStatementMarker
	pNodeMarker
	pStatementMarker
	Exp *PPredicateAccess
}

// Ast.scala:1057.
type PUnfold struct {
	pDeferrableMarker
	pGhostNodeMarker
	pGhostStatementMarker
	pNodeMarker
	pStatementMarker
	Exp *PPredicateAccess
}

// Ast.scala:1059.
type POpenDupPkgInv struct {
	pDeferrableMarker
	pGhostNodeMarker
	pGhostStatementMarker
	pNodeMarker
	pStatementMarker
}

// Ast.scala:1061.
type PPackageWand struct {
	pGhostNodeMarker
	pGhostStatementMarker
	pNodeMarker
	pStatementMarker
	Wand        *PMagicWand
	ProofScript SourceAstOption[*PBlock]
}

// Ast.scala:1063.
type PApplyWand struct {
	pGhostNodeMarker
	pGhostStatementMarker
	pNodeMarker
	pStatementMarker
	Wand *PMagicWand
}

// Ast.scala:1065.
type PAssignSuchThat struct {
	pGhostNodeMarker
	pGhostStatementMarker
	pNodeMarker
	pStatementMarker
	Left *PIdnDef
	Typ  PType
	Cond PExpression
}

// Ast.scala:1067.
type PMatchStatement struct {
	pGhostNodeMarker
	pGhostStatementMarker
	pNodeMarker
	pStatementMarker
	Exp     PExpression
	Clauses SourceMatchStmtClausesVector
	Strict  bool
}

// Ast.scala:1069.
type PMatchStmtCase struct {
	pGhostMiscMarker
	pGhostNodeMarker
	pMiscMarker
	pNodeMarker
	pScopeMarker
	Pattern PMatchPattern
	Stmt    SourceStatementVector
	Default bool
}

// Source body vals, not Scala Product constructor fields.
type pMatchExpDerived struct {
	caseClauses SourceMatchExpCasesVector
	defaultClauses SourceMatchExpDefaultsVector
	hasDefault bool
}

// Ast.scala:1071.
type PMatchExp struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	pMatchExpDerived
	Exp     PExpression
	Clauses SourceMatchExpClausesVector
}

// Ast.scala:1081.
type PMatchExpCase struct {
	pGhostMiscMarker
	pGhostNodeMarker
	pMatchExpClauseMarker
	pMiscMarker
	pNodeMarker
	pScopeMarker
	Pattern PMatchPattern
	Exp     PExpression
}

// Ast.scala:1083.
type PMatchExpDefault struct {
	pGhostMiscMarker
	pGhostNodeMarker
	pMatchExpClauseMarker
	pMiscMarker
	pNodeMarker
	pScopeMarker
	Exp PExpression
}

// Ast.scala:1087.
type PMatchValue struct {
	pGhostMiscMarker
	pGhostNodeMarker
	pMatchPatternMarker
	pMiscMarker
	pNodeMarker
	Lit PExpression
}

// Ast.scala:1089.
type PMatchBindVar struct {
	pGhostMiscMarker
	pGhostNodeMarker
	pMatchPatternMarker
	pMiscMarker
	pNodeMarker
	Idn *PIdnDef
}

// Ast.scala:1091.
type PMatchAdt struct {
	pGhostMiscMarker
	pGhostNodeMarker
	pMatchPatternMarker
	pMiscMarker
	pNodeMarker
	Clause PType
	Fields SourceMatchPatternVector
}

// Ast.scala:1093.
type PMatchWildcard struct {
	pGhostMiscMarker
	pGhostNodeMarker
	pMatchPatternMarker
	pMiscMarker
	pNodeMarker
}

// Ast.scala:1111.
type PFullPerm struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	pPermissionMarker
}

// Ast.scala:1113.
type PImplicitFullPerm struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	pPermissionMarker
}

// Ast.scala:1114.
type PNoPerm struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	pPermissionMarker
}

// Ast.scala:1115.
type PWildcardPerm struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	pPermissionMarker
}

// Ast.scala:1117.
type POld struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Operand PExpression
}

// Ast.scala:1119.
type PLabeledOld struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Label   *PLabelUse
	Operand PExpression
}

// Ast.scala:1121.
type PBefore struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Operand PExpression
}

// Ast.scala:1123.
type PConditional struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Cond PExpression
	Thn  PExpression
	Els  PExpression
}

// Ast.scala:1128.
type PAccess struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Exp  PExpression
	Perm PExpression
}

// Ast.scala:1131.
type PPredicateAccess struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Pred *PInvoke
	Perm PExpression
}

// Ast.scala:1133.
type PForall struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	pScopeMarker
	Vars     SourceBoundVariablesVector
	Triggers SourceTriggerListVector
	Body     PExpression
}

// Ast.scala:1135.
type PExists struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	pScopeMarker
	Vars     SourceBoundVariablesVector
	Triggers SourceTriggerListVector
	Body     PExpression
}

// Ast.scala:1137.
type PTypeOf struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Exp PExpression
}

// Ast.scala:1139.
type PTypeExpr struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Typ PType
}

// Ast.scala:1141.
type PIsComparable struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Exp PExpressionOrType
}

// Ast.scala:1143.
type PLow struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Exp PExpression
}

// Ast.scala:1145.
type PLowContext struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
}

// Ast.scala:1147.
type PRel struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Exp PExpression
	Lit *PIntLit
}

// Ast.scala:1154.
type POptionNone struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	T PType
}

// Ast.scala:1157.
type POptionSome struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Exp PExpression
}

// Ast.scala:1160.
type POptionGet struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Exp PExpression
}

// Ast.scala:1215.
type PSequenceConversion struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostCollectionExpMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	pSequenceExpMarker
	Exp PExpression
}

// Ast.scala:1222.
type PGhostCollectionUpdate struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostCollectionExpMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Col     PExpression
	Clauses SourceGhostCollectionUpdateClausesVector
}

// Ast.scala:1232.
type PGhostCollectionUpdateClause struct {
	pNodeMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:1239.
type PRangeSequence struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostCollectionExpMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	pSequenceExpMarker
	Low  PExpression
	High PExpression
}

// Ast.scala:1289.
type PSetConversion struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostCollectionExpMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	pSetExpMarker
	pUnorderedGhostCollectionExpMarker
	Exp PExpression
}

// Ast.scala:1304.
type PMultisetConversion struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostCollectionExpMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pMultisetExpMarker
	pNodeMarker
	pUnorderedGhostCollectionExpMarker
	Exp PExpression
}

// Ast.scala:1309.
type PMathMapConversion struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostCollectionExpMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pMathMapExpMarker
	pNodeMarker
	pUnorderedGhostCollectionExpMarker
	Exp PExpression
}

// Ast.scala:1336.
type PSequenceType struct {
	pExpressionOrTypeMarker
	pGhostLiteralTypeMarker
	pGhostNodeMarker
	pGhostTypeMarker
	pLiteralTypeMarker
	pNodeMarker
	pTypeMarker
	Elem PType
}

// Ast.scala:1341.
type PSetType struct {
	pExpressionOrTypeMarker
	pGhostLiteralTypeMarker
	pGhostNodeMarker
	pGhostTypeMarker
	pLiteralTypeMarker
	pNodeMarker
	pTypeMarker
	Elem PType
}

// Ast.scala:1346.
type PMultisetType struct {
	pExpressionOrTypeMarker
	pGhostLiteralTypeMarker
	pGhostNodeMarker
	pGhostTypeMarker
	pLiteralTypeMarker
	pNodeMarker
	pTypeMarker
	Elem PType
}

// Ast.scala:1351.
type PMathematicalMapType struct {
	pExpressionOrTypeMarker
	pGhostLiteralTypeMarker
	pGhostNodeMarker
	pGhostTypeMarker
	pLiteralTypeMarker
	pNodeMarker
	pTypeMarker
	Keys   PType
	Values PType
}

// Ast.scala:1354.
type POptionType struct {
	pExpressionOrTypeMarker
	pGhostLiteralTypeMarker
	pGhostNodeMarker
	pGhostTypeMarker
	pLiteralTypeMarker
	pNodeMarker
	pTypeMarker
	Elem PType
}

// Ast.scala:1357.
type PGhostPointerType struct {
	pExpressionOrTypeMarker
	pGhostLiteralTypeMarker
	pGhostNodeMarker
	pGhostTypeMarker
	pLiteralTypeMarker
	pNodeMarker
	pTypeMarker
	Elem PType
}

// Ast.scala:1359.
type PExplicitGhostStructType struct {
	pExpressionOrTypeMarker
	pGhostLiteralTypeMarker
	pGhostNodeMarker
	pGhostTypeMarker
	pGhostifierMarker
	pLiteralTypeMarker
	pNodeMarker
	pTypeMarker
	Actual *PStructType
}

// Ast.scala:1362.
type PAdtType struct {
	pExpressionOrTypeMarker
	pGhostLiteralTypeMarker
	pGhostNodeMarker
	pGhostTypeMarker
	pLiteralTypeMarker
	pNodeMarker
	pScopeMarker
	pTypeMarker
	pUnorderedScopeMarker
	Clauses SourceAdtClausesVector
}

// Ast.scala:1364.
type PAdtClause struct {
	pGhostMiscMarker
	pGhostNodeMarker
	pMiscMarker
	pNodeMarker
	pScopeMarker
	pUnorderedScopeMarker
	Id   *PIdnDef
	Args SourceAdtFieldGroupsVector
}

// Ast.scala:1366.
type PGhostSliceType struct {
	pExpressionOrTypeMarker
	pGhostLiteralTypeMarker
	pGhostNodeMarker
	pGhostTypeMarker
	pLiteralTypeMarker
	pNodeMarker
	pTypeMarker
	Elem PType
}

// Ast.scala:1368.
type PDomainType struct {
	pExpressionOrTypeMarker
	pGhostLiteralTypeMarker
	pGhostNodeMarker
	pGhostTypeMarker
	pLiteralTypeMarker
	pNodeMarker
	pScopeMarker
	pTypeMarker
	pUnorderedScopeMarker
	Funcs  SourceDomainFunctionsVector
	Axioms SourceDomainAxiomsVector
}

// Ast.scala:1372.
type PDomainFunction struct {
	pCodeRootMarker
	pDomainClauseMarker
	pGhostMiscMarker
	pGhostNodeMarker
	pMiscMarker
	pNodeMarker
	pScopeMarker
	Id     *PIdnDef
	Args   SourceParameterVector
	Result *PResult
}

// Ast.scala:1377.
type PDomainAxiom struct {
	pCodeRootMarker
	pDomainClauseMarker
	pGhostMiscMarker
	pGhostNodeMarker
	pMiscMarker
	pNodeMarker
	pScopeMarker
	Exp PExpression
}

// Ast.scala:1379.
type PPredType struct {
	pExpressionOrTypeMarker
	pGhostLiteralTypeMarker
	pGhostNodeMarker
	pGhostTypeMarker
	pLiteralTypeMarker
	pNodeMarker
	pTypeMarker
	Args SourcePredTypeArgsVector
}

// Ast.scala:1388.
type PBoundVariable struct {
	pGhostMiscMarker
	pGhostNodeMarker
	pMiscMarker
	pNodeMarker
	Id  *PIdnDef
	Typ PType
}

// Ast.scala:1390.
type PTrigger struct {
	pGhostMiscMarker
	pGhostNodeMarker
	pMiscMarker
	pNodeMarker
	Exps SourceTriggerExpressionsVector
}

// Ast.scala:1392.
type PExplicitGhostParameter struct {
	pGhostMiscMarker
	pGhostNodeMarker
	pGhostifierMarker
	pMiscMarker
	pNodeMarker
	pParameterMarker
	Actual PActualParameter
}

// Ast.scala:1396.
type PExplicitGhostStructClause struct {
	pGhostNodeMarker
	pGhostifierMarker
	pNodeMarker
	pStructClauseMarker
	Actual PActualStructClause
}

// Ast.scala:1402.
type PPos[T any] struct {
	pNodeMarker
	Get T
}
