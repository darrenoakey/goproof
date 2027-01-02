// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/sif/SIFAstExtensions.scala
// SIFTerminatesExp is in the independently staged source fragment for this same original.

package silver

import "gobra-direct/viper/rt"

// SIFLowExp is Low(exp), i.e., exp is the same in both executions.
// Optionally, a comparator function can be given: This must be the name of a domain function that, with the given
// typVarMap (see DomainFuncApp), can be given two values of the type of exp and return a boolean.
// The intention is that low(exp) can be encoded as comparator(exp1, exp2) instead of exp1 == exp2, i.e.,
// the function can express a custom notion of equality.
type SIFLowExp struct {
	expBase
	exp Exp
	comparator rt.Option[string]
	typVarMap rt.Map[*TypeVar, Type]
	pure bool
}
func NewSIFLowExp(exp Exp, comparator rt.Option[string], typVarMap rt.Map[*TypeVar, Type], pos Position, info Info, errT ErrorTrafo) *SIFLowExp {
	x := &SIFLowExp{exp: exp,comparator: comparator,typVarMap: typVarMap}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	x.pure = exp.IsPure()
	return x
}
func (x *SIFLowExp) Exp() Exp { return x.exp }
func (x *SIFLowExp) Comparator() rt.Option[string] { return x.comparator }
func (x *SIFLowExp) TypVarMap() rt.Map[*TypeVar, Type] { return x.typVarMap }
func (*SIFLowExp) Is_ExtensionExp() {}
func (x *SIFLowExp) ExtensionSubnodes() []Node { return []Node{x.exp} }
func (x *SIFLowExp) Typ() Type { return Bool }
func (x *SIFLowExp) ExtensionIsPure() bool { return x.pure }
func (*SIFLowExp) ExtensionIsValidTrigger() bool { return false }
func (*SIFLowExp) ExtensionIsForbiddenInTrigger() bool { return true }
func (x *SIFLowExp) VerifyExtExp() VerificationResult {
	const message = "SIFLowExp: verifyExtExp has not been implemented."
	rt.Assert(false, func() string { return message })
	return NewFailure([]AbstractError{NewConsistencyError(message, x.Pos())})
}
func (x *SIFLowExp) PrettyPrint() Cont {
	pp := FastPrettyPrinter
	name := "low"
	if x.comparator.IsDefined() { name = "lowVal" }
	return ContCat(pp.Text(name), pp.Parens(pp.Show(x.exp)))
}
func (*SIFLowExp) ProductPrefix() string { return "SIFLowExp" }
func (x *SIFLowExp) ProductElements() []any { return []any{x.exp, x.comparator, x.typVarMap} }
func (*SIFLowExp) ConstructFrom(args []any) any { return NewSIFLowExp(rt.As[Exp](args[0]), rt.CastOption[string](args[1]), rt.As[rt.Map[*TypeVar, Type]](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[ErrorTrafo](args[5])) }

// SIFLowEventExp expresses that the current program point must be reached by both or no execution, i.e., whether it is reached
// is low.
type SIFLowEventExp struct {
	expBase
}
func NewSIFLowEventExp(pos Position, info Info, errT ErrorTrafo) *SIFLowEventExp {
	x := &SIFLowEventExp{}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	return x
}
func (*SIFLowEventExp) Is_ExtensionExp() {}
func (x *SIFLowEventExp) ExtensionSubnodes() []Node { return nil }
func (x *SIFLowEventExp) Typ() Type { return Bool }
func (x *SIFLowEventExp) ExtensionIsPure() bool { return true }
func (*SIFLowEventExp) ExtensionIsValidTrigger() bool { return false }
func (*SIFLowEventExp) ExtensionIsForbiddenInTrigger() bool { return true }
func (x *SIFLowEventExp) VerifyExtExp() VerificationResult {
	const message = "SIFLowEventExp: verifyExtExp has not been implemented."
	rt.Assert(false, func() string { return message })
	return NewFailure([]AbstractError{NewConsistencyError(message, x.Pos())})
}
func (x *SIFLowEventExp) PrettyPrint() Cont {
	return FastPrettyPrinter.Text("lowEvent")
}
func (*SIFLowEventExp) ProductPrefix() string { return "SIFLowEventExp" }
func (x *SIFLowEventExp) ProductElements() []any { return nil }
func (*SIFLowEventExp) ConstructFrom(args []any) any { return NewSIFLowEventExp(rt.As[Position](args[0]), rt.As[Info](args[1]), rt.As[ErrorTrafo](args[2])) }

// SIFRelExp refers to the value of exp in execution i (must be 0 or 1).
type SIFRelExp struct {
	expBase
	exp Exp
	i *IntLit
	pure bool
}
func NewSIFRelExp(exp Exp, i *IntLit, pos Position, info Info, errT ErrorTrafo) *SIFRelExp {
	x := &SIFRelExp{exp: exp,i: i}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	x.pure = exp.IsPure()
	return x
}
func (x *SIFRelExp) Exp() Exp { return x.exp }
func (x *SIFRelExp) I() *IntLit { return x.i }
func (*SIFRelExp) Is_ExtensionExp() {}
func (x *SIFRelExp) ExtensionSubnodes() []Node { return []Node{x.exp, x.i} }
func (x *SIFRelExp) Typ() Type { return x.exp.Typ() }
func (x *SIFRelExp) ExtensionIsPure() bool { return x.pure }
func (*SIFRelExp) ExtensionIsValidTrigger() bool { return false }
func (*SIFRelExp) ExtensionIsForbiddenInTrigger() bool { return true }
func (x *SIFRelExp) VerifyExtExp() VerificationResult {
	const message = "SIFRelExp: verifyExtExp has not been implemented."
	rt.Assert(false, func() string { return message })
	return NewFailure([]AbstractError{NewConsistencyError(message, x.Pos())})
}
func (x *SIFRelExp) PrettyPrint() Cont {
	pp := FastPrettyPrinter
	return ContCat(pp.Text("rel"), pp.Parens(ContPlus(ContCat(pp.Show(x.exp), pp.Text(",")), pp.Show(x.i))))
}
func (*SIFRelExp) ProductPrefix() string { return "SIFRelExp" }
func (x *SIFRelExp) ProductElements() []any { return []any{x.exp, x.i} }
func (*SIFRelExp) ConstructFrom(args []any) any { return NewSIFRelExp(rt.As[Exp](args[0]), rt.As[*IntLit](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4])) }

// SIFLowExitExp is to be used only in loop invariants. States that if and when the loop is exited via a break or return is low,
// i.e., either both executions break or return in the same iteration, or both do not break or return at all.
type SIFLowExitExp struct {
	expBase
}
func NewSIFLowExitExp(pos Position, info Info, errT ErrorTrafo) *SIFLowExitExp {
	x := &SIFLowExitExp{}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	return x
}
func (*SIFLowExitExp) Is_ExtensionExp() {}
func (x *SIFLowExitExp) ExtensionSubnodes() []Node { return nil }
func (x *SIFLowExitExp) Typ() Type { return Bool }
func (x *SIFLowExitExp) ExtensionIsPure() bool { return false }
func (*SIFLowExitExp) ExtensionIsValidTrigger() bool { return false }
func (*SIFLowExitExp) ExtensionIsForbiddenInTrigger() bool { return true }
func (x *SIFLowExitExp) VerifyExtExp() VerificationResult {
	const message = "SIFLowExitExp: verifyExtExp has not been implemented."
	rt.Assert(false, func() string { return message })
	return NewFailure([]AbstractError{NewConsistencyError(message, x.Pos())})
}
func (x *SIFLowExitExp) PrettyPrint() Cont {
	return FastPrettyPrinter.Text("lowExit")
}
func (*SIFLowExitExp) ProductPrefix() string { return "SIFLowExitExp" }
func (x *SIFLowExitExp) ProductElements() []any { return nil }
func (*SIFLowExitExp) ConstructFrom(args []any) any { return NewSIFLowExitExp(rt.As[Position](args[0]), rt.As[Info](args[1]), rt.As[ErrorTrafo](args[2])) }

///////////////////////////////////////////////////////////////////
// The following AST nodes are currently only used in specific   //
// frontends and don't have parsing support in the plugin.       //
///////////////////////////////////////////////////////////////////

type SIFReturnStmt struct {
	StmtBase
	exp rt.Option[Exp]
	resVar rt.Option[*LocalVar]
}
func NewSIFReturnStmt(exp rt.Option[Exp], resVar rt.Option[*LocalVar], pos Position, info Info, errT ErrorTrafo) *SIFReturnStmt {
	x := &SIFReturnStmt{StmtBase: StmtBase{pos: pos, info: info, errT: errT},exp: exp,resVar: resVar}
	x.InitSelf(x)
	return x
}
func (x *SIFReturnStmt) Exp() rt.Option[Exp] { return x.exp }
func (x *SIFReturnStmt) ResVar() rt.Option[*LocalVar] { return x.resVar }
func (*SIFReturnStmt) Is_ExtensionStmt() {}
func (x *SIFReturnStmt) ExtensionSubnodes() []Node {
	var out []Node
	if exp, ok := x.exp.Unpack(); ok { out = append(out, exp) }
	if resVar, ok := x.resVar.Unpack(); ok { out = append(out, resVar) }
	return out
}
func (*SIFReturnStmt) DeclarationsInParentScope() []Declaration { return nil }
func (x *SIFReturnStmt) PrettyPrint() Cont {
	pp := FastPrettyPrinter
	value := pp.Nil()
	if exp, ok := x.exp.Unpack(); ok { value = pp.Show(exp) }
	return ContPlus(pp.Text("return"), value)
}
func (*SIFReturnStmt) ProductPrefix() string { return "SIFReturnStmt" }
func (x *SIFReturnStmt) ProductElements() []any { return []any{x.exp, x.resVar} }
func (*SIFReturnStmt) ConstructFrom(args []any) any { return NewSIFReturnStmt(rt.CastOption[Exp](args[0]), rt.CastOption[*LocalVar](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4])) }

type SIFBreakStmt struct {
	StmtBase
}
func NewSIFBreakStmt(pos Position, info Info, errT ErrorTrafo) *SIFBreakStmt {
	x := &SIFBreakStmt{StmtBase: StmtBase{pos: pos, info: info, errT: errT}}
	x.InitSelf(x)
	return x
}
func (*SIFBreakStmt) Is_ExtensionStmt() {}
func (x *SIFBreakStmt) ExtensionSubnodes() []Node {
	return nil
}
func (*SIFBreakStmt) DeclarationsInParentScope() []Declaration { return nil }
func (x *SIFBreakStmt) PrettyPrint() Cont {
	return FastPrettyPrinter.Text("break")
}
func (*SIFBreakStmt) ProductPrefix() string { return "SIFBreakStmt" }
func (x *SIFBreakStmt) ProductElements() []any { return nil }
func (*SIFBreakStmt) ConstructFrom(args []any) any { return NewSIFBreakStmt(rt.As[Position](args[0]), rt.As[Info](args[1]), rt.As[ErrorTrafo](args[2])) }

type SIFContinueStmt struct {
	StmtBase
}
func NewSIFContinueStmt(pos Position, info Info, errT ErrorTrafo) *SIFContinueStmt {
	x := &SIFContinueStmt{StmtBase: StmtBase{pos: pos, info: info, errT: errT}}
	x.InitSelf(x)
	return x
}
func (*SIFContinueStmt) Is_ExtensionStmt() {}
func (x *SIFContinueStmt) ExtensionSubnodes() []Node {
	return nil
}
func (*SIFContinueStmt) DeclarationsInParentScope() []Declaration { return nil }
func (x *SIFContinueStmt) PrettyPrint() Cont {
	return FastPrettyPrinter.Text("continue")
}
func (*SIFContinueStmt) ProductPrefix() string { return "SIFContinueStmt" }
func (x *SIFContinueStmt) ProductElements() []any { return nil }
func (*SIFContinueStmt) ConstructFrom(args []any) any { return NewSIFContinueStmt(rt.As[Position](args[0]), rt.As[Info](args[1]), rt.As[ErrorTrafo](args[2])) }

type SIFRaiseStmt struct {
	StmtBase
	assignment rt.Option[*LocalVarAssign]
}
func NewSIFRaiseStmt(assignment rt.Option[*LocalVarAssign], pos Position, info Info, errT ErrorTrafo) *SIFRaiseStmt {
	x := &SIFRaiseStmt{StmtBase: StmtBase{pos: pos, info: info, errT: errT},assignment: assignment}
	x.InitSelf(x)
	return x
}
func (x *SIFRaiseStmt) Assignment() rt.Option[*LocalVarAssign] { return x.assignment }
func (*SIFRaiseStmt) Is_ExtensionStmt() {}
func (x *SIFRaiseStmt) ExtensionSubnodes() []Node {
	if assignment, ok := x.assignment.Unpack(); ok { return []Node{assignment} }
	return nil
}
func (*SIFRaiseStmt) DeclarationsInParentScope() []Declaration { return nil }
func (x *SIFRaiseStmt) PrettyPrint() Cont {
	pp := FastPrettyPrinter
	value := pp.Nil()
	if assignment, ok := x.assignment.Unpack(); ok { value = pp.Show(assignment) }
	return ContPlus(pp.Text("raise"), value)
}
func (*SIFRaiseStmt) ProductPrefix() string { return "SIFRaiseStmt" }
func (x *SIFRaiseStmt) ProductElements() []any { return []any{x.assignment} }
func (*SIFRaiseStmt) ConstructFrom(args []any) any { return NewSIFRaiseStmt(rt.CastOption[*LocalVarAssign](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3])) }

type SIFExceptionHandler struct {
	StmtBase
	errVar *LocalVar
	exception Exp
	body *Seqn
}
func NewSIFExceptionHandler(errVar *LocalVar, exception Exp, body *Seqn, pos Position, info Info, errT ErrorTrafo) *SIFExceptionHandler {
	x := &SIFExceptionHandler{StmtBase: StmtBase{pos: pos, info: info, errT: errT},errVar: errVar,exception: exception,body: body}
	x.InitSelf(x)
	return x
}
func (x *SIFExceptionHandler) ErrVar() *LocalVar { return x.errVar }
func (x *SIFExceptionHandler) Exception() Exp { return x.exception }
func (x *SIFExceptionHandler) Body() *Seqn { return x.body }
func (*SIFExceptionHandler) Is_ExtensionStmt() {}
func (x *SIFExceptionHandler) ExtensionSubnodes() []Node {
	return []Node{x.errVar, x.exception, x.body}
}
func (*SIFExceptionHandler) DeclarationsInParentScope() []Declaration { return nil }
func (x *SIFExceptionHandler) PrettyPrint() Cont {
	pp := FastPrettyPrinter
	return ContPlus(ContPlus(pp.Text("catch"), pp.Parens(pp.Show(x.exception))), pp.ShowBlock(x.body))
}
func (*SIFExceptionHandler) ProductPrefix() string { return "SIFExceptionHandler" }
func (x *SIFExceptionHandler) ProductElements() []any { return []any{x.errVar, x.exception, x.body} }
func (*SIFExceptionHandler) ConstructFrom(args []any) any { return NewSIFExceptionHandler(rt.As[*LocalVar](args[0]), rt.As[Exp](args[1]), rt.As[*Seqn](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[ErrorTrafo](args[5])) }

type SIFTryCatchStmt struct {
	StmtBase
	body *Seqn
	catchBlocks []*SIFExceptionHandler
	elseBlock rt.Option[*Seqn]
	finallyBlock rt.Option[*Seqn]
}
func NewSIFTryCatchStmt(body *Seqn, catchBlocks []*SIFExceptionHandler, elseBlock rt.Option[*Seqn], finallyBlock rt.Option[*Seqn], pos Position, info Info, errT ErrorTrafo) *SIFTryCatchStmt {
	x := &SIFTryCatchStmt{StmtBase: StmtBase{pos: pos, info: info, errT: errT},body: body,catchBlocks: append([]*SIFExceptionHandler(nil), catchBlocks...),elseBlock: elseBlock,finallyBlock: finallyBlock}
	x.InitSelf(x)
	return x
}
func (x *SIFTryCatchStmt) Body() *Seqn { return x.body }
func (x *SIFTryCatchStmt) CatchBlocks() []*SIFExceptionHandler { return append([]*SIFExceptionHandler(nil), x.catchBlocks...) }
func (x *SIFTryCatchStmt) ElseBlock() rt.Option[*Seqn] { return x.elseBlock }
func (x *SIFTryCatchStmt) FinallyBlock() rt.Option[*Seqn] { return x.finallyBlock }
func (*SIFTryCatchStmt) Is_ExtensionStmt() {}
func (x *SIFTryCatchStmt) ExtensionSubnodes() []Node {
	out := []Node{x.body}
	if b, ok := x.elseBlock.Unpack(); ok { out = append(out, b) }
	if b, ok := x.finallyBlock.Unpack(); ok { out = append(out, b) }
	for _, h := range x.catchBlocks { out = append(out, h.Subnodes()...) }
	return out
}
func (*SIFTryCatchStmt) DeclarationsInParentScope() []Declaration { return nil }
func (x *SIFTryCatchStmt) PrettyPrint() Cont {
	pp := FastPrettyPrinter
	catch := pp.Nil()
	for _, h := range x.catchBlocks { catch = ContPlus(catch, h.PrettyPrint()) }
	elseDoc := pp.Nil()
	if b, ok := x.elseBlock.Unpack(); ok { elseDoc = ContPlus(pp.Text("else"), pp.ShowBlock(b)) }
	finallyDoc := pp.Nil()
	if b, ok := x.finallyBlock.Unpack(); ok { finallyDoc = ContPlus(pp.Text("finally"), pp.ShowBlock(b)) }
	return ContPlus(ContPlus(ContCat(ContPlus(pp.Text("try"), pp.ShowBlock(x.body)), catch), elseDoc), finallyDoc)
}
func (*SIFTryCatchStmt) ProductPrefix() string { return "SIFTryCatchStmt" }
func (x *SIFTryCatchStmt) ProductElements() []any { return []any{x.body, append([]*SIFExceptionHandler(nil), x.catchBlocks...), x.elseBlock, x.finallyBlock} }
func (*SIFTryCatchStmt) ConstructFrom(args []any) any { return NewSIFTryCatchStmt(rt.As[*Seqn](args[0]), rt.CastSeq[*SIFExceptionHandler](args[1]), rt.CastOption[*Seqn](args[2]), rt.CastOption[*Seqn](args[3]), rt.As[Position](args[4]), rt.As[Info](args[5]), rt.As[ErrorTrafo](args[6])) }

type SIFDeclassifyStmt struct {
	StmtBase
	exp Exp
}
func NewSIFDeclassifyStmt(exp Exp, pos Position, info Info, errT ErrorTrafo) *SIFDeclassifyStmt {
	x := &SIFDeclassifyStmt{StmtBase: StmtBase{pos: pos, info: info, errT: errT},exp: exp}
	x.InitSelf(x)
	return x
}
func (x *SIFDeclassifyStmt) Exp() Exp { return x.exp }
func (*SIFDeclassifyStmt) Is_ExtensionStmt() {}
func (x *SIFDeclassifyStmt) ExtensionSubnodes() []Node {
	return []Node{x.exp}
}
func (*SIFDeclassifyStmt) DeclarationsInParentScope() []Declaration { return nil }
func (x *SIFDeclassifyStmt) PrettyPrint() Cont {
	return ContPlus(FastPrettyPrinter.Text("declassify"), FastPrettyPrinter.Show(x.exp))
}
func (*SIFDeclassifyStmt) ProductPrefix() string { return "SIFDeclassifyStmt" }
func (x *SIFDeclassifyStmt) ProductElements() []any { return []any{x.exp} }
func (*SIFDeclassifyStmt) ConstructFrom(args []any) any { return NewSIFDeclassifyStmt(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3])) }

type SIFInlinedCallStmt struct {
	StmtBase
	stmts *Seqn
}
func NewSIFInlinedCallStmt(stmts *Seqn, pos Position, info Info, errT ErrorTrafo) *SIFInlinedCallStmt {
	x := &SIFInlinedCallStmt{StmtBase: StmtBase{pos: pos, info: info, errT: errT},stmts: stmts}
	x.InitSelf(x)
	return x
}
func (x *SIFInlinedCallStmt) Stmts() *Seqn { return x.stmts }
func (*SIFInlinedCallStmt) Is_ExtensionStmt() {}
func (x *SIFInlinedCallStmt) ExtensionSubnodes() []Node {
	return []Node{x.stmts}
}
func (*SIFInlinedCallStmt) DeclarationsInParentScope() []Declaration { return nil }
func (x *SIFInlinedCallStmt) PrettyPrint() Cont {
	return ContCat(FastPrettyPrinter.Text("inlined call"), FastPrettyPrinter.Show(x.stmts))
}
func (*SIFInlinedCallStmt) ProductPrefix() string { return "SIFInlinedCallStmt" }
func (x *SIFInlinedCallStmt) ProductElements() []any { return []any{x.stmts} }
func (*SIFInlinedCallStmt) ConstructFrom(args []any) any { return NewSIFInlinedCallStmt(rt.As[*Seqn](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3])) }

type SIFAssertNoException struct {
	StmtBase
}
func NewSIFAssertNoException(pos Position, info Info, errT ErrorTrafo) *SIFAssertNoException {
	x := &SIFAssertNoException{StmtBase: StmtBase{pos: pos, info: info, errT: errT}}
	x.InitSelf(x)
	return x
}
func (*SIFAssertNoException) Is_ExtensionStmt() {}
func (x *SIFAssertNoException) ExtensionSubnodes() []Node {
	return nil
}
func (*SIFAssertNoException) DeclarationsInParentScope() []Declaration { return nil }
func (x *SIFAssertNoException) PrettyPrint() Cont {
	return FastPrettyPrinter.Text("assert no exception")
}
func (*SIFAssertNoException) ProductPrefix() string { return "SIFAssertNoException" }
func (x *SIFAssertNoException) ProductElements() []any { return nil }
func (*SIFAssertNoException) ConstructFrom(args []any) any { return NewSIFAssertNoException(rt.As[Position](args[0]), rt.As[Info](args[1]), rt.As[ErrorTrafo](args[2])) }

type SIFInfo struct {
	plainInfo
	comment []string
	continueUnaware bool
	obligationVar bool
}

func NewSIFInfo(comment []string, continueUnaware bool, obligationVar bool) *SIFInfo {
	return &SIFInfo{comment: append([]string(nil), comment...), continueUnaware: continueUnaware, obligationVar: obligationVar}
}
func (x *SIFInfo) Comment() []string { return append([]string(nil), x.comment...) }
func (x *SIFInfo) ContinueUnaware() bool { return x.continueUnaware }
func (x *SIFInfo) ObligationVar() bool { return x.obligationVar }
func (*SIFInfo) ProductPrefix() string { return "SIFInfo" }
func (x *SIFInfo) ProductElements() []any { return []any{x.Comment(), x.continueUnaware, x.obligationVar} }

type SIFDynCheckInfo struct {
	plainInfo
	comment []string
	dynCheck Exp
	onlyDynVersion bool
}

func NewSIFDynCheckInfo(comment []string, dynCheck Exp, onlyDynVersion bool) *SIFDynCheckInfo {
	return &SIFDynCheckInfo{comment: append([]string(nil), comment...), dynCheck: dynCheck, onlyDynVersion: onlyDynVersion}
}
func (x *SIFDynCheckInfo) Comment() []string { return append([]string(nil), x.comment...) }
func (x *SIFDynCheckInfo) DynCheck() Exp { return x.dynCheck }
func (x *SIFDynCheckInfo) OnlyDynVersion() bool { return x.onlyDynVersion }
func (*SIFDynCheckInfo) ProductPrefix() string { return "SIFDynCheckInfo" }
func (x *SIFDynCheckInfo) ProductElements() []any { return []any{x.Comment(), x.dynCheck, x.onlyDynVersion} }
