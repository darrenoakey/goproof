// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Silicon src/main/scala/extensions/TryBlockStmt.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// PTryKeywordT is the case object PTryKeyword extends PKw("try") with PKeywordStmt.
// It is the keyword used to define `try` statement.
type PTryKeywordT struct{ _ byte }

var PTryKeyword = &PTryKeywordT{}

func (*PTryKeywordT) Is_PReservedString() {}
func (*PTryKeywordT) Is_PKeyword()        {}
func (*PTryKeywordT) Is_PKeywordStmt()    {}
func (*PTryKeywordT) Is_PKw()             {}
func (*PTryKeywordT) Keyword() string     { return "try" }
func (*PTryKeywordT) Token() string       { return "try" }

func (*PTryKeywordT) Is_RRightSpace()                   {}
func (*PTryKeywordT) LeftPad() rt.Option[silver.RNode]  { return silver.RReformatPad_LeftPad() }
func (*PTryKeywordT) RightNest() bool                   { return false }
func (*PTryKeywordT) RightGroup() bool                  { return false }
func (*PTryKeywordT) RightPad() rt.Option[silver.RNode] { return silver.RRightSpace_RightPad() }
func (*PTryKeywordT) ProductPrefix() string             { return "PTryKeyword" }
func (*PTryKeywordT) ProductElements() []any            { return nil }

// PTryBlock is final case class PTryBlock(kw, body)(pos) extends PExtender with PStmt.
type PTryBlock struct {
	silver.PNodeBase
	kw   *silver.PReserved
	body silver.PStmt
}

func NewPTryBlock(kw *silver.PReserved, body silver.PStmt, pos rt.Tuple2[silver.Position, silver.Position]) *PTryBlock {
	x := &PTryBlock{kw: kw, body: body}
	x.InitPNode(x, pos)
	return x
}

func (*PTryBlock) Is_PExtender() {}
func (*PTryBlock) Is_PStmt()     {}

func (x *PTryBlock) Kw() *silver.PReserved { return x.kw }
func (x *PTryBlock) Body() silver.PStmt    { return x.body }
func (x *PTryBlock) Pos() rt.Tuple2[silver.Position, silver.Position] {
	return x.PNodeBase.Pos()
}

func (*PTryBlock) ProductPrefix() string    { return "PTryBlock" }
func (x *PTryBlock) ProductElements() []any { return []any{x.kw, x.body} }
func (*PTryBlock) ConstructFrom(args []any) any {
	return NewPTryBlock(rt.As[*silver.PReserved](args[0]), rt.As[silver.PStmt](args[1]), rt.As[rt.Tuple2[silver.Position, silver.Position]](args[2]))
}

func (x *PTryBlock) TranslateStmt(translator *silver.Translator) silver.Stmt {
	return NewTryBlock(translator.Stmt(x.body), translator.LiftPos(x), silver.NoInfo, silver.NoTrafos)
}

func (x *PTryBlock) Typecheck(typeChecker *silver.TypeChecker, nameAnalyser *silver.NameAnalyser) rt.Option[[]string] {
	typeChecker.Check5(x.body)
	return rt.None[[]string]()
}

// PTryBlock also has the remaining default members of PExtender.
func (x *PTryBlock) Typecheck2(t *silver.TypeChecker, n *silver.NameAnalyser, expected silver.PType) rt.Option[[]string] {
	return silver.PExtender_Typecheck2(x, t, n, expected)
}

func (x *PTryBlock) TranslateMemberSignature(t *silver.Translator) silver.Member {
	return silver.PExtender_TranslateMemberSignature(x, t)
}

func (x *PTryBlock) TranslateMember(t *silver.Translator) silver.Member {
	return silver.PExtender_TranslateMember(x, t)
}

func (x *PTryBlock) TranslateExp(t *silver.Translator) silver.Exp {
	return silver.PExtender_TranslateExp(x, t)
}

func (x *PTryBlock) TranslateType(t *silver.Translator) silver.Type {
	return silver.PExtender_TranslateType(x, t)
}

// TryBlock is final case class TryBlock(body)(pos, info, errT) extends ExtensionStmt.
type TryBlock struct {
	silver.StmtBase
	body silver.Stmt
	// The pos/info/errT of the second parameter list. They are kept here because
	// silver.StmtBase's fields are unexported and package silver exposes no constructor for
	// ExtensionStmt subclasses outside that package.
	pos  silver.Position
	info silver.Info
	errT silver.ErrorTrafo
}

func NewTryBlock(body silver.Stmt, pos silver.Position, info silver.Info, errT silver.ErrorTrafo) *TryBlock {
	x := &TryBlock{body: body, pos: pos, info: info, errT: errT}
	x.InitSelf(x)
	return x
}

// Pos, Info and ErrT override the promoted StmtBase accessors with this statement's own values.
func (x *TryBlock) Pos() silver.Position    { return x.pos }
func (x *TryBlock) Info() silver.Info       { return x.info }
func (x *TryBlock) ErrT() silver.ErrorTrafo { return x.errT }
func (x *TryBlock) GetMetadata() []any      { return []any{x.pos, x.info, x.errT} }

func (*TryBlock) Is_ExtensionStmt()   {}
func (x *TryBlock) Body() silver.Stmt { return x.body }

func (x *TryBlock) ExtensionSubnodes() []silver.Node {
	return []silver.Node{x.body}
}

func (x *TryBlock) PrettyPrint() silver.Cont {
	return silver.NewContOps(silver.FastPrettyPrinter.Text("try")).LtPlusGt(silver.FastPrettyPrinter.ShowBlock(x.body))
}

func (x *TryBlock) DeclarationsInParentScope() []silver.Declaration {
	return []silver.Declaration{}
}

func (*TryBlock) ProductPrefix() string    { return "TryBlock" }
func (x *TryBlock) ProductElements() []any { return []any{x.body} }
func (*TryBlock) ConstructFrom(args []any) any {
	return NewTryBlock(rt.As[silver.Stmt](args[0]), rt.As[silver.Position](args[1]), rt.As[silver.Info](args[2]), rt.As[silver.ErrorTrafo](args[3]))
}
