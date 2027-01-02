// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: src/main/scala/viper/gobra/ast/frontend/Ast.scala, operator declarations.
package frontend

type PExpressionOrType interface {
	PNode
	pExpressionOrType()
}
type pExpressionOrTypeMarker struct{}

func (pExpressionOrTypeMarker) pExpressionOrType() {}

type PDeferrable interface {
	PNode
	pDeferrable()
}
type pDeferrableMarker struct{}

func (pDeferrableMarker) pDeferrable() {}

type PExpression interface {
	PNode
	PExpressionOrType
	PDeferrable
	pExpression()
}
type pExpressionMarker struct{}

func (pExpressionMarker) pExpression() {}

type PActualExpression interface {
	PExpression
	pActualExpression()
}
type pActualExpressionMarker struct{}

func (pActualExpressionMarker) pActualExpression() {}

type PUnaryExp interface {
	PActualExpression
	GetOperand() PExpression
	pUnaryExp()
}
type pUnaryExpMarker struct{}

func (pUnaryExpMarker) pUnaryExp() {}

type PNumExpression interface {
	PExpression
	pNumExpression()
}
type pNumExpressionMarker struct{}

func (pNumExpressionMarker) pNumExpression() {}

type PBinaryExp interface {
	PActualExpression
	GetLeft() PExpressionOrType
	GetRight() PExpressionOrType
	pBinaryExp()
}
type pBinaryExpMarker struct{}

func (pBinaryExpMarker) pBinaryExp() {}

type PBinaryGhostExp interface {
	PGhostExpression
	GetLeft() PExpression
	GetRight() PExpression
	pBinaryGhostExp()
}
type pBinaryGhostExpMarker struct{}

func (pBinaryGhostExpMarker) pBinaryGhostExp() {}

type PGhostExpression interface {
	PExpression
	PGhostNode
	pGhostExpression()
}
type pGhostExpressionMarker struct{}

func (pGhostExpressionMarker) pGhostExpression() {}

type PGhostNode interface {
	PNode
	pGhostNode()
}
type pGhostNodeMarker struct{}

func (pGhostNodeMarker) pGhostNode() {}

type PType interface {
	PNode
	PExpressionOrType
	pType()
}
type pTypeMarker struct{}

func (pTypeMarker) pType() {}

type PActualType interface {
	PType
	pActualType()
}
type pActualTypeMarker struct{}

func (pActualTypeMarker) pActualType() {}

type PTypeLit interface {
	PActualType
	pTypeLit()
}
type pTypeLitMarker struct{}

func (pTypeLitMarker) pTypeLit() {}

type PExpressionAndType interface {
	PNode
	PExpression
	PType
	pExpressionAndType()
}
type pExpressionAndTypeMarker struct{}

func (pExpressionAndTypeMarker) pExpressionAndType() {}

type PAssignee interface {
	PActualExpression
	pAssignee()
}
type pAssigneeMarker struct{}

func (pAssigneeMarker) pAssignee() {}

type PGhostCollectionExp interface {
	PGhostExpression
	pGhostCollectionExp()
}
type pGhostCollectionExpMarker struct{}

func (pGhostCollectionExpMarker) pGhostCollectionExp() {}

type PSequenceExp interface {
	PGhostCollectionExp
	pSequenceExp()
}
type pSequenceExpMarker struct{}

func (pSequenceExpMarker) pSequenceExp() {}

type PUnorderedGhostCollectionExp interface {
	PGhostCollectionExp
	pUnorderedGhostCollectionExp()
}
type pUnorderedGhostCollectionExpMarker struct{}

func (pUnorderedGhostCollectionExpMarker) pUnorderedGhostCollectionExp() {}

type PMathMapExp interface {
	PUnorderedGhostCollectionExp
	pMathMapExp()
}
type pMathMapExpMarker struct{}

func (pMathMapExpMarker) pMathMapExp() {}

// Ast.scala:564.
type PEquals struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Left  PExpressionOrType
	Right PExpressionOrType
}

// Ast.scala:566.
type PUnequals struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Left  PExpressionOrType
	Right PExpressionOrType
}

// Ast.scala:568.
type PGhostEquals struct {
	pBinaryGhostExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:570.
type PGhostUnequals struct {
	pBinaryGhostExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:576.
type PLess struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:578.
type PAtMost struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:580.
type PGreater struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:582.
type PAtLeast struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:584.
type PAdd struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pNumExpressionMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:586.
type PSub struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pNumExpressionMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:596.
type PBitOr struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pNumExpressionMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:598.
type PBitXor struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pNumExpressionMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:1208.
type PSequenceAppend struct {
	pBinaryGhostExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostCollectionExpMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	pSequenceExpMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:1149.
type PMagicWand struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:588.
type PMul struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pNumExpressionMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:592.
type PDiv struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pNumExpressionMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:590.
type PMod struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pNumExpressionMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:602.
type PShiftLeft struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pNumExpressionMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:604.
type PShiftRight struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pNumExpressionMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:594.
type PBitAnd struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pNumExpressionMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:600.
type PBitClear struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pNumExpressionMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:1176.
type PElem struct {
	pBinaryGhostExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostCollectionExpMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:1185.
type PMultiplicity struct {
	pBinaryGhostExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostCollectionExpMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:1274.
type PSubset struct {
	pBinaryGhostExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostCollectionExpMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	pUnorderedGhostCollectionExpMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:1253.
type PUnion struct {
	pBinaryGhostExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostCollectionExpMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	pUnorderedGhostCollectionExpMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:1260.
type PIntersection struct {
	pBinaryGhostExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostCollectionExpMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	pUnorderedGhostCollectionExpMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:1267.
type PSetMinus struct {
	pBinaryGhostExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostCollectionExpMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	pUnorderedGhostCollectionExpMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:572.
type PAnd struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:574.
type POr struct {
	pActualExpressionMarker
	pBinaryExpMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:1125.
type PImplication struct {
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pGhostExpressionMarker
	pGhostNodeMarker
	pNodeMarker
	Left  PExpression
	Right PExpression
}

// Ast.scala:536.
type PCapacity struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pNumExpressionMarker
	Exp PExpression
}

// Ast.scala:524.
type PLength struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pNumExpressionMarker
	Exp PExpression
}

// Ast.scala:1314.
type PMapKeys struct {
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

// Ast.scala:1319.
type PMapValues struct {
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

// Ast.scala:555.
type PNegation struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pUnaryExpMarker
	Operand PExpression
}

// Ast.scala:557.
type PBitNegation struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pNumExpressionMarker
	pUnaryExpMarker
	Operand PExpression
}

// Ast.scala:553.
type PDeref struct {
	pActualExpressionMarker
	pActualTypeMarker
	pAssigneeMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionAndTypeMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pTypeMarker
	pTypeLitMarker
	Base PExpressionOrType
}

// Ast.scala:551.
type PReference struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pUnaryExpMarker
	Operand PExpression
}

// Ast.scala:549.
type PReceive struct {
	pActualExpressionMarker
	pDeferrableMarker
	pExpressionMarker
	pExpressionOrTypeMarker
	pNodeMarker
	pUnaryExpMarker
	Operand PExpression
}
