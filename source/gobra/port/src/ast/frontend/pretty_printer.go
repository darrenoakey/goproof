// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/ast/frontend/PrettyPrinter.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package frontend

import (
	"fmt"
	"math/big"
	"reflect"

	"gobra-direct/ast/printing"
	sb "gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
)

// PrettyPrinter is the interface already used by PNode.pretty in Ast.scala.
type PrettyPrinter = PNodeFormatter

// The names without Base are reserved for the two PNode printer instances.
// Go embedding has no virtual dispatch. These are the DefaultPrettyPrinter methods that
// ShortPrettyPrinter, InfoDebugPrettyPrinter, GhostLessPrinter and GoifyingPrinter override;
// every call to one of them in this file goes through self, so it reaches the override.
type prettyPrinterDispatch interface {
	ShowId(PIdnNode) sb.Doc
	ShowMember(PMember) sb.Doc
	ShowFunctionLit(*PFunctionLit) sb.Doc
	ShowStmt(PStatement) sb.Doc
	ShowExpr(PExpression) sb.Doc
	ShowType(PType) sb.Doc
	ShowSpec(PSpecification) sb.Doc
	ShowBodyParameterInfo(*PBodyParameterInfo) sb.Doc
}

type DefaultPrettyPrinterBase struct {
	printing.PrettyPrinterCombinators[sb.Doc]
	self prettyPrinterDispatch
}

const (
	frontendPrettyDefaultIndent = 2
	frontendPrettyDefaultWidth  = 80
)

func NewDefaultPrettyPrinterBase(self prettyPrinterDispatch) *DefaultPrettyPrinterBase {
	p := &DefaultPrettyPrinterBase{}
	if self == nil {
		self = p
	}
	p.self = self
	// Kiama supplies the Doc primitives, not Gobra's block/sequence/opt.
	p.PrettyPrinterCombinators = printing.PrettyPrinterCombinators[sb.Doc]{Self: p}
	return p
}

// NewOverridingPrettyPrinterBase is the superclass constructor for a printer that overrides
// some of the dispatched methods. Unlike NewDefaultPrettyPrinterBase, it requires self.
func NewOverridingPrettyPrinterBase(self prettyPrinterDispatch) *DefaultPrettyPrinterBase {
	if self == nil {
		panic("requirement failed: an overriding pretty printer must be given")
	}
	return NewDefaultPrettyPrinterBase(self)
}

func init() {
	DefaultPrettyPrinter = NewDefaultPrettyPrinterBase(nil)
	ShortPrettyPrinter = NewShortPrettyPrinterBase()
}

// Kiama's self-type operations required by PrettyPrinterCombinators.
func (p *DefaultPrettyPrinterBase) EmptyDoc() sb.Doc          { return sb.EmptyDoc() }
func (p *DefaultPrettyPrinterBase) Line() sb.Doc              { return sb.Line() }
func (p *DefaultPrettyPrinterBase) Concat(l, r sb.Doc) sb.Doc { return l.Concat(r) }
func (p *DefaultPrettyPrinterBase) Nest(d sb.Doc) sb.Doc      { return sb.Nest(d, frontendPrettyDefaultIndent) }
func (p *DefaultPrettyPrinterBase) Braces(d sb.Doc) sb.Doc    { return sb.Braces(d) }

func prettyOpt[T any](p *DefaultPrettyPrinterBase, x AstOption[T], f func(T) sb.Doc) sb.Doc {
	var value *T
	if x.Defined {
		value = &x.Value
	}
	return printing.PrettyPrinterCombinatorsOpt(p.PrettyPrinterCombinators, value, f)
}

func prettySourceNodeOpt[T PNode](p *DefaultPrettyPrinterBase, x SourceAstOption[T], f func(T) sb.Doc) sb.Doc {
	var value *T
	if x.IsDefined() { node:=x.Get(); value=&node }
	return printing.PrettyPrinterCombinatorsOpt(p.PrettyPrinterCombinators,value,f)
}

func prettyDocs[T any](nodes []T, show func(T) sb.Doc) []sb.Doc {
	docs := make([]sb.Doc, len(nodes))
	for i, n := range nodes {
		docs[i] = show(n)
	}
	return docs
}

func prettyMiscDocs[T PMisc](p *DefaultPrettyPrinterBase, nodes []T) []sb.Doc {
	return prettyDocs(nodes, func(n T) sb.Doc { return p.ShowMisc(n) })
}

func prettyIf(ok bool, show func() sb.Doc) sb.Doc {
	if ok {
		return show()
	}
	return sb.EmptyDoc()
}

func prettyMatchError(node any) sb.Doc { panic(fmt.Sprintf("unmatched frontend pretty-printer node: %T", node)) }

func (p *DefaultPrettyPrinterBase) Format(node PNode) string {
	return sb.Pretty(p.Show(node), frontendPrettyDefaultWidth).Layout
}

// Scala's PPos(_) matches every instantiation of the generic case class.
func (*PPos[T]) prettyPosition() {}

func (p *DefaultPrettyPrinterBase) Show(node PNode) sb.Doc {
	switch n := node.(type) {
	case *PPackage:
		return p.ShowPackage(n)
	case *PProgram:
		return p.ShowProgram(n)
	case *PPreamble:
		return p.ShowPreamble(n)
	case *PPackageClause:
		return p.ShowPackageClause(n)
	case PImport:
		return p.ShowImport(n)
	case PMember:
		return p.self.ShowMember(n)
	case PStatement:
		return p.self.ShowStmt(n)
	case PExpression:
		return p.self.ShowExpr(n)
	case PFunctionSpecClause:
		return p.ShowSpecClause(n)
	case PSpecification:
		return p.self.ShowSpec(n)
	case PType:
		return p.self.ShowType(n)
	case PIdnNode:
		return p.self.ShowId(n)
	case PLabelNode:
		return p.ShowLabel(n)
	case PPackageNode:
		return p.ShowPackageId(n)
	case *PFieldDecl:
		return p.ShowFieldDecl(n)
	case PMisc:
		return p.ShowMisc(n)
	case *PGhostCollectionUpdateClause:
		return p.ShowGhostCollectionUpdateClause(n)
	case PAssOp:
		return p.ShowAssOp(n)
	case PLiteralType:
		return p.ShowLiteralType(n)
	case PCompositeKey:
		return p.ShowCompositeKey(n)
	case *PIfClause:
		return p.ShowIfClause(n)
	case PExprSwitchClause:
		return p.ShowExprSwitchClause(n)
	case PTypeSwitchClause:
		return p.ShowTypeSwitchClause(n)
	case *PConstSpec:
		return p.ShowConstSpec(n)
	case PSelectClause:
		return p.ShowSelectClause(n)
	case PStructClause:
		return p.ShowStructClause(n)
	case PInterfaceClause:
		return p.ShowInterfaceClause(n)
	case *PBodyParameterInfo:
		return p.self.ShowBodyParameterInfo(n)
	case PTerminationMeasure:
		return p.ShowTerminationMeasure(n)
	case *PPkgInvariant:
		return p.showPkgInvariant(n)
	case *PFriendPkgDecl:
		return p.ShowFriend(n)
	case interface{ prettyPosition() }:
		return sb.EmptyDoc()
	}
	return prettyMatchError(node)
}

// Entire package, program and preamble.
func (p *DefaultPrettyPrinterBase) ShowPackage(n *PPackage) sb.Doc {
	return sb.Ssep(prettyDocs(n.Programs.Values(), p.ShowProgram), sb.Line()).Concat(sb.Line())
}

func (p *DefaultPrettyPrinterBase) ShowProgram(n *PProgram) sb.Doc {
	return p.showPreamble(n.PackageClause, n.PkgInvariants.Values(), n.Imports.Values(), n.Friends.Values()).
		Concat(sb.Ssep(prettyDocs(n.Declarations.Values(), p.self.ShowMember), sb.Line().Concat(sb.Line()))).Concat(sb.Line())
}

func (p *DefaultPrettyPrinterBase) ShowPreamble(n *PPreamble) sb.Doc {
	return p.showPreamble(n.PackageClause, n.PkgInvariants.Values(), n.Imports.Values(), n.Friends.Values())
}

func (p *DefaultPrettyPrinterBase) showPreamble(clause *PPackageClause, invs []*PPkgInvariant, imports []PImport, friends []*PFriendPkgDecl) sb.Doc {
	return sb.Vcat(prettyDocs(invs, p.showPkgInvariant)).Concat(sb.Line()).
		Concat(p.ShowPackageClause(clause)).Concat(sb.Line()).Concat(sb.Line()).
		Concat(sb.Ssep(prettyDocs(friends, p.ShowFriend), sb.Line())).Concat(sb.Line()).
		Concat(sb.Ssep(prettyDocs(imports, p.ShowImport), sb.Line())).Concat(sb.Line())
}

func (p *DefaultPrettyPrinterBase) showPkgInvariant(inv *PPkgInvariant) sb.Doc {
	dup := prettyIf(inv.Duplicable, func() sb.Doc { return sb.Text("dup") })
	return dup.Append(sb.Text("pkgInvariant")).Append(p.self.ShowExpr(inv.Inv))
}

func (p *DefaultPrettyPrinterBase) ShowPackageClause(node *PPackageClause) sb.Doc {
	return sb.Text("package").Append(p.ShowPackageId(node.ID))
}

func (p *DefaultPrettyPrinterBase) ShowPackageId(id PPackageNode) sb.Doc {
	return sb.Text(id.GetName())
}

func (p *DefaultPrettyPrinterBase) ShowImport(decl PImport) sb.Doc {
	showPres := func(pres []PExpression) sb.Doc {
		return sb.Vcat(prettyDocs(pres, func(e PExpression) sb.Doc {
			return sb.Text("importRequires").Concat(p.self.ShowExpr(e))
		}))
	}
	switch n := decl.(type) {
	case *PExplicitQualifiedImport:
		if _, wildcard := n.Qualifier.(*PWildcard); wildcard {
			return showPres(n.Pres.Values()).Concat(sb.Line()).Concat(sb.Text("import")).Append(sb.Text("_")).Append(sb.Text(n.Path))
		}
		return showPres(n.Pres.Values()).Concat(sb.Line()).Concat(sb.Text("import")).Append(p.self.ShowId(n.Qualifier)).Append(sb.Text(n.Path))
	case *PImplicitQualifiedImport:
		return showPres(n.Pres.Values()).Concat(sb.Line()).Concat(sb.Text("import")).Append(sb.Text(n.Path))
	case *PUnqualifiedImport:
		return showPres(n.Pres.Values()).Concat(sb.Line()).Concat(sb.Text("import")).Append(sb.Dot()).Append(sb.Text(n.Path))
	}
	return prettyMatchError(decl)
}

func (p *DefaultPrettyPrinterBase) ShowFriend(decl *PFriendPkgDecl) sb.Doc {
	return sb.Text("friendPkg").Append(sb.Text(decl.Path)).Append(p.self.ShowExpr(decl.Assertion))
}

func (p *DefaultPrettyPrinterBase) ShowMember(mem PMember) sb.Doc {
	switch n := mem.(type) {
	case *PConstDecl:
		return p.ShowConstDecl(n)
	case *PVarDecl:
		return p.ShowVarDecl(n)
	case PTypeDecl:
		return p.ShowTypeDecl(n)
	case *PFunctionDecl:
		return p.self.ShowSpec(n.Spec).Concat(sb.Text("func")).Append(p.self.ShowId(n.Id)).
			Concat(sb.Parens(ShowParameterList(p, n.Args.Values()))).Concat(p.ShowResult(n.Result)).
			Concat(prettySourceBodyOpt(p, n.Body, p.showOptionalBody))
	case *PMethodDecl:
		return p.self.ShowSpec(n.Spec).Concat(sb.Text("func")).Append(p.ShowReceiver(n.Receiver)).Append(p.self.ShowId(n.Id)).
			Concat(sb.Parens(ShowParameterList(p, n.Args.Values()))).Concat(p.ShowResult(n.Result)).
			Concat(prettySourceBodyOpt(p, n.Body, p.showOptionalBody))
	case *PImplementationProof:
		return p.self.ShowType(n.SubT).Append(sb.Text("implements")).Append(p.self.ShowType(n.SuperT)).
			Concat(prettyIf(n.Alias.Len() != 0 || n.MemberProofs.Len() != 0, func() sb.Doc {
				return p.Block(sb.Ssep(prettyMiscDocs(p, n.Alias.Values()), sb.Line()).Concat(sb.Line()).
					Concat(sb.Ssep(prettyMiscDocs(p, n.MemberProofs.Values()), sb.Line())))
			}))
	case *PExplicitGhostMember:
		return sb.Text("ghost").Append(p.self.ShowMember(n.Actual))
	case *PFPredicateDecl:
		return sb.Text("pred").Append(p.self.ShowId(n.Id)).Concat(sb.Parens(ShowParameterList(p, n.Args.Values()))).
			Concat(prettySourceNodeOpt(p, n.Body, func(b PExpression) sb.Doc { return sb.Space().Concat(p.Block(p.self.ShowExpr(b))) }))
	case *PMPredicateDecl:
		return sb.Text("pred").Append(p.ShowReceiver(n.Receiver)).Append(p.self.ShowId(n.Id)).
			Concat(sb.Parens(ShowParameterList(p, n.Args.Values()))).
			Concat(prettySourceNodeOpt(p, n.Body, func(b PExpression) sb.Doc { return sb.Space().Concat(p.Block(p.self.ShowExpr(b))) }))
	case *PClosureSpecDecl:
		return p.ShowClosureSpecDecl(n)
	}
	return prettyMatchError(mem)
}

func (p *DefaultPrettyPrinterBase) ShowClosureSpecDecl(decl *PClosureSpecDecl) sb.Doc {
	ghost := prettyIf(decl.IsGhost, func() sb.Doc { return sb.Text("ghost").Concat(sb.Line()) })
	return ghost.Concat(p.self.ShowSpec(decl.Spec)).Concat(sb.Text("spec")).Append(p.self.ShowId(decl.Id)).
		Concat(sb.Parens(ShowParameterList(p, decl.Args.Values()))).Concat(p.ShowResult(decl.Result))
}

func (p *DefaultPrettyPrinterBase) ShowPure() sb.Doc    { return sb.Text("pure").Concat(sb.Line()) }
func (p *DefaultPrettyPrinterBase) ShowOpaque() sb.Doc  { return sb.Text("opaque").Concat(sb.Line()) }
func (p *DefaultPrettyPrinterBase) ShowOpensInvs() sb.Doc { return sb.Text("opensInvariants").Concat(sb.Line()) }
func (p *DefaultPrettyPrinterBase) ShowAtomic() sb.Doc  { return sb.Text("atomic").Concat(sb.Line()) }
func (p *DefaultPrettyPrinterBase) ShowTrusted() sb.Doc { return sb.Text("trusted").Concat(sb.Line()) }
func (p *DefaultPrettyPrinterBase) ShowMayInit() sb.Doc { return sb.Text("mayInit").Concat(sb.Line()) }
func (p *DefaultPrettyPrinterBase) ShowPre(e PExpression) sb.Doc { return sb.Text("requires").Append(p.self.ShowExpr(e)) }
func (p *DefaultPrettyPrinterBase) ShowPreserves(e PExpression) sb.Doc {
	return sb.Text("preserves").Append(p.self.ShowExpr(e))
}
func (p *DefaultPrettyPrinterBase) ShowPost(e PExpression) sb.Doc { return sb.Text("ensures").Append(p.self.ShowExpr(e)) }

func (p *DefaultPrettyPrinterBase) ShowSpecClause(clause PFunctionSpecClause) sb.Doc {
	switch n := clause.(type) {
	case *PRequires:
		return p.ShowPre(n.Exp)
	case *PPreserves:
		return p.ShowPreserves(n.Exp)
	case *PEnsures:
		return p.ShowPost(n.Exp)
	}
	return prettyMatchError(clause)
}

func (p *DefaultPrettyPrinterBase) ShowInv(e PExpression) sb.Doc { return sb.Text("invariant").Append(p.self.ShowExpr(e)) }

func (p *DefaultPrettyPrinterBase) ShowTerminationMeasure(measure PTerminationMeasure) sb.Doc {
	showCond := func(cond SourceAstOption[PExpression]) sb.Doc {
		return prettySourceNodeOpt(p, cond, func(e PExpression) sb.Doc { return sb.Text("if").Append(p.self.ShowExpr(e)) })
	}
	measureDoc := func(m PTerminationMeasure) sb.Doc {
		switch n := m.(type) {
		case *PTupleTerminationMeasure:
			return ShowExprList(p, n.Tuple.Values()).Append(showCond(n.Cond))
		case *PWildcardMeasure:
			return sb.Text("_").Append(showCond(n.Cond))
		}
		return prettyMatchError(m)
	}
	return sb.Text("decreases").Append(measureDoc(measure))
}

func (p *DefaultPrettyPrinterBase) ShowSpec(spec PSpecification) sb.Doc {
	switch n := spec.(type) {
	case *PFunctionSpec:
		return prettyIf(n.IsPure, p.ShowPure).Concat(prettyIf(n.IsOpaque, p.ShowOpaque)).
			Concat(prettyIf(n.OpensInvs, p.ShowOpensInvs)).Concat(prettyIf(n.IsTrusted, p.ShowTrusted)).
			Concat(prettyIf(n.MayBeUsedInInit, p.ShowMayInit)).Concat(prettyIf(n.IsAtomic, p.ShowAtomic)).
			Concat(sb.Hcat(prettyDocs(n.Clauses.Values(), func(c PFunctionSpecClause) sb.Doc { return p.ShowSpecClause(c).Concat(sb.Line()) }))).
			Concat(sb.Hcat(prettyDocs(n.TerminationMeasures.Values(), func(m PTerminationMeasure) sb.Doc { return p.ShowTerminationMeasure(m).Concat(sb.Line()) }))).
			Concat(p.ShowBackendAnnotations(n.BackendAnnotations.Values())).Concat(sb.Line())
	case *PLoopSpec:
		return sb.Hcat(prettyDocs(n.Invariants.Values(), func(e PExpression) sb.Doc { return p.ShowInv(e).Concat(sb.Line()) })).
			Concat(prettySourceNodeOpt(p, n.TerminationMeasure, p.ShowTerminationMeasure)).Concat(sb.Line())
	}
	return prettyMatchError(spec)
}

func (p *DefaultPrettyPrinterBase) ShowBodyParameterInfoWithBlock(info *PBodyParameterInfo, block *PBlock) sb.Doc {
	return p.Block(p.self.ShowBodyParameterInfo(info).Concat(ShowStmtList(p, block.Stmts.Values())))
}

func (p *DefaultPrettyPrinterBase) ShowBodyParameterInfo(info *PBodyParameterInfo) sb.Doc {
	if info.ShareableParameters.Len() != 0 {
		return sb.Text(util.ShareParameterKeyword).Append(ShowIdList(p, info.ShareableParameters.Values())).Concat(sb.Line())
	}
	return sb.EmptyDoc()
}

// The Scala list methods permit subtypes of their element bounds. These are
// package functions because Go methods cannot declare their own type parameters.
func ShowNestedStmtList[T PStatement](p *DefaultPrettyPrinterBase, list []T) sb.Doc {
	return p.Sequence(sb.Ssep(prettyDocs(list, func(n T) sb.Doc { return p.self.ShowStmt(n) }), sb.Line()))
}

func ShowStmtList[T PStatement](p *DefaultPrettyPrinterBase, list []T) sb.Doc {
	return sb.Ssep(prettyDocs(list, func(n T) sb.Doc { return p.self.ShowStmt(n) }), sb.Line())
}

func ShowParameterList[T PParameter](p *DefaultPrettyPrinterBase, list []T) sb.Doc {
	return ShowList(list, func(n T) sb.Doc { return p.ShowParameter(n) })
}

func ShowExprList[T PExpression](p *DefaultPrettyPrinterBase, list []T) sb.Doc {
	return ShowList(list, func(n T) sb.Doc { return p.self.ShowExpr(n) })
}

func ShowTypeList[T PType](p *DefaultPrettyPrinterBase, list []T) sb.Doc {
	return ShowList(list, func(n T) sb.Doc { return p.self.ShowType(n) })
}

func ShowIdList[T PIdnNode](p *DefaultPrettyPrinterBase, list []T) sb.Doc {
	return ShowList(list, func(n T) sb.Doc { return p.self.ShowId(n) })
}

func ShowList[T any](list []T, f func(T) sb.Doc) sb.Doc {
	return sb.Ssep(prettyDocs(list, f), sb.Comma().Concat(sb.Space()))
}

func (p *DefaultPrettyPrinterBase) showOptionalBody(b *SourceBodyPair) sb.Doc {
	return sb.Space().Concat(p.ShowBodyParameterInfoWithBlock(b.First(), b.Second()))
}

func prettySourceBodyOpt(p *DefaultPrettyPrinterBase,x SourceAstOption[*SourceBodyPair],f func(*SourceBodyPair) sb.Doc) sb.Doc {
	var value **SourceBodyPair
	if x.IsDefined() { pair:=x.Get(); value=&pair }
	return printing.PrettyPrinterCombinatorsOpt(p.PrettyPrinterCombinators,value,f)
}

func (p *DefaultPrettyPrinterBase) ShowFunctionLit(lit *PFunctionLit) sb.Doc {
	n := lit.Decl
	return p.self.ShowSpec(n.Spec).Concat(sb.Text("func")).
		Concat(prettySourceNodeOpt(p, lit.Id, func(id *PIdnDef) sb.Doc { return sb.EmptyDoc().Append(p.self.ShowId(id)) })).
		Concat(sb.Parens(ShowParameterList(p, n.Args.Values()))).Concat(p.ShowResult(n.Result)).
		Concat(prettySourceBodyOpt(p, n.Body, p.showOptionalBody))
}

func prettyAddressables[T PIdnNode](p *DefaultPrettyPrinterBase, ids []T, addressable []bool) sb.Doc {
	docs := make([]sb.Doc, min(len(ids), len(addressable)))
	for i := range docs {
		docs[i] = p.ShowAddressable(addressable[i], ids[i])
	}
	return ShowList(docs, func(d sb.Doc) sb.Doc { return d })
}

func (p *DefaultPrettyPrinterBase) ShowVarDecl(decl *PVarDecl) sb.Doc {
	rhs := sb.Text("")
	if decl.Right.Len() != 0 {
		rhs = sb.Space().Concat(sb.Text("=")).Append(ShowExprList(p, decl.Right.Values()))
	}
	return sb.Text("var").Append(prettyAddressables(p, decl.Left.Values(), decl.Addressable.Values())).
		Concat(prettySourceNodeOpt(p, decl.Typ, func(t PType) sb.Doc { return sb.Space().Concat(p.self.ShowType(t)) })).Concat(rhs)
}

func (p *DefaultPrettyPrinterBase) ShowConstDecl(decl *PConstDecl) sb.Doc {
	lines := sb.EmptyDoc()
	for _, spec := range decl.Specs.Values() {
		lines = lines.LineAppend(p.ShowConstSpec(spec))
	}
	return sb.Text("const").Append(sb.Parens(p.Nest(lines).Concat(sb.Line())))
}

func (p *DefaultPrettyPrinterBase) ShowConstSpec(spec *PConstSpec) sb.Doc {
	return ShowIdList(p, spec.Left.Values()).
		Concat(prettySourceNodeOpt(p, spec.Typ, func(t PType) sb.Doc { return sb.Space().Concat(p.self.ShowType(t)) })).
		Append(sb.Text("=")).Append(ShowExprList(p, spec.Right.Values()))
}

func (p *DefaultPrettyPrinterBase) ShowTypeDecl(decl PTypeDecl) sb.Doc {
	switch n := decl.(type) {
	case *PTypeDef:
		return sb.Text("type").Append(p.self.ShowId(n.Left)).Append(p.self.ShowType(n.Right))
	case *PTypeAlias:
		return sb.Text("type").Append(p.self.ShowId(n.Left)).Append(sb.Text("=")).Append(p.self.ShowType(n.Right))
	}
	return prettyMatchError(decl)
}

func (p *DefaultPrettyPrinterBase) ShowParameter(para PParameter) sb.Doc {
	switch n := para.(type) {
	case *PExplicitGhostParameter:
		return sb.Text("ghost").Append(p.ShowParameter(n.Actual))
	case *PUnnamedParameter:
		return p.self.ShowType(n.Typ)
	case *PNamedParameter:
		return p.self.ShowId(n.Id).Append(p.self.ShowType(n.Typ))
	}
	return prettyMatchError(para)
}

func (p *DefaultPrettyPrinterBase) ShowReceiver(rec PReceiver) sb.Doc {
	switch n := rec.(type) {
	case *PNamedReceiver:
		return sb.Parens(p.ShowAddressable(n.Addressable, n.Id).Append(p.self.ShowType(n.Typ)))
	case *PUnnamedReceiver:
		return sb.Parens(p.self.ShowType(n.Typ))
	}
	return prettyMatchError(rec)
}

func (p *DefaultPrettyPrinterBase) ShowResult(res *PResult) sb.Doc {
	return sb.Space().Concat(sb.Parens(ShowParameterList(p, res.Outs.Values())))
}

func (p *DefaultPrettyPrinterBase) ShowAddressable(addressable bool, id PIdnNode) sb.Doc {
	prefix := ""
	if addressable {
		prefix = util.AddressabilityModifier
	}
	return sb.Text(prefix).Concat(p.self.ShowId(id))
}

// Statements.
func (p *DefaultPrettyPrinterBase) ShowStmt(stmt PStatement) sb.Doc {
	switch n := stmt.(type) {
	case *PConstDecl:
		return p.ShowConstDecl(n)
	case *PVarDecl:
		return p.ShowVarDecl(n)
	case PTypeDecl:
		return p.ShowTypeDecl(n)
	case *PShortVarDecl:
		return prettyAddressables(p, n.Left.Values(), n.Addressable.Values()).Append(sb.Text(":=")).Append(ShowExprList(p, n.Right.Values()))
	case *PLabeledStmt:
		return sb.Text(n.Label.Name).Concat(sb.Text(":")).Append(p.self.ShowStmt(n.Stmt))
	case *PEmptyStmt:
		return sb.EmptyDoc()
	case *PExpressionStmt:
		return p.self.ShowExpr(n.Exp)
	case *PSendStmt:
		return p.self.ShowExpr(n.Channel).Append(sb.Text("<-")).Append(p.self.ShowExpr(n.Msg))
	case *PAssignment:
		return ShowExprList(p, n.Left.Values()).Append(sb.Text("=")).Append(ShowExprList(p, n.Right.Values()))
	case *PAssignmentWithOp:
		return p.self.ShowExpr(n.Left).Append(p.ShowAssOp(n.Op)).Concat(sb.Text("=")).Append(p.self.ShowExpr(n.Right))
	case *PIfStmt:
		return sb.Ssep(prettyDocs(n.Ifs.Values(), p.ShowIfClause), sb.Space().Concat(sb.Text("else")).Concat(sb.Space())).
			Concat(prettySourceNodeOpt(p, n.Els, func(b *PBlock) sb.Doc {
				return sb.Space().Concat(sb.Text("else")).Append(p.self.ShowStmt(b)).Concat(sb.Line())
			}))
	case *PExprSwitchStmt:
		prefix := sb.Text("switch").Concat(p.ShowPreStmt(n.Pre))
		cases := sb.Ssep(prettyDocs(n.Cases.Values(), func(c *PExprSwitchCase) sb.Doc {
			return p.ShowExprSwitchClause(c)
		}), sb.Line())
		dflt := sb.Ssep(prettyDocs(n.Dflt.Values(), func(b *PBlock) sb.Doc {
			return sb.Text("default").Concat(sb.Text(":")).Concat(ShowNestedStmtList(p, b.Stmts.Values()))
		}), sb.Line())
		return prefix.Append(p.Block(cases.Concat(dflt)))
	case *PTypeSwitchStmt:
		prefix := sb.Text("switch").Concat(p.ShowPreStmt(n.Pre)).
			Concat(prettySourceNodeOpt(p, n.Binder, func(id *PIdnDef) sb.Doc {
				return sb.Space().Concat(p.self.ShowId(id)).Append(sb.Text(":="))
			})).
			Append(p.self.ShowExpr(n.Exp)).Concat(sb.Text(".(type)"))
		cases := sb.Ssep(prettyDocs(n.Cases.Values(), func(c *PTypeSwitchCase) sb.Doc {
			return p.ShowTypeSwitchClause(c)
		}), sb.Line())
		withCases := prefix.Append(p.Block(cases))
		dflt := sb.Ssep(prettyDocs(n.Dflt.Values(), func(b *PBlock) sb.Doc {
			return sb.Text("default").Concat(sb.Text(":")).Concat(ShowNestedStmtList(p, b.Stmts.Values()))
		}), sb.Line())
		return withCases.Concat(dflt)
	case *PForStmt:
		spec := p.self.ShowSpec(n.Spec)
		if !n.Pre.IsDefined() && !n.Post.IsDefined() {
			if b, ok := n.Cond.(*PBoolLit); ok && b.Lit {
				return spec.Concat(sb.Text("for").Append(p.self.ShowStmt(n.Body)))
			}
			return spec.Concat(sb.Text("for").Append(p.self.ShowExpr(n.Cond)).Append(p.self.ShowStmt(n.Body)))
		}
		showSimple := func(s PSimpleStmt) sb.Doc { return p.self.ShowStmt(s) }
		return spec.Concat(sb.Text("for").Append(prettySourceNodeOpt(p, n.Pre, showSimple)).Concat(sb.Text(";")).
			Append(p.self.ShowExpr(n.Cond)).Concat(sb.Text(";")).Append(prettySourceNodeOpt(p, n.Post, showSimple)).Append(p.self.ShowStmt(n.Body)))
	case *PAssForRange:
		return p.self.ShowSpec(n.Spec).Concat(sb.Text("for")).Append(ShowExprList(p, n.Ass.Values())).Append(sb.Text("=")).
			Append(p.ShowRange(n.Range)).Append(p.Block(p.self.ShowStmt(n.Body)))
	case *PShortForRange:
		return p.self.ShowSpec(n.Spec).Concat(sb.Text("for")).Append(prettyAddressables(p, n.Shorts.Values(), n.Addressable.Values())).Append(sb.Text(":=")).
			Append(p.ShowRange(n.Range)).Append(p.Block(p.self.ShowStmt(n.Body)))
	case *PGoStmt:
		return sb.Text("go").Append(p.self.ShowExpr(n.Exp))
	case *PSelectStmt:
		return sb.Text("select").Append(p.Block(prettySelectClauses(p, n.Send.Values()).Concat(prettySelectClauses(p, n.Rec.Values())).
			Concat(prettySelectClauses(p, n.ARec.Values())).Concat(prettySelectClauses(p, n.SRec.Values())).Concat(prettySelectClauses(p, n.Dflt.Values()))))
	case *PReturn:
		return sb.Text("return").Append(ShowExprList(p, n.Exps.Values()))
	case *PBreak:
		return sb.Text("break").Concat(prettySourceNodeOpt(p, n.Label, func(l *PLabelUse) sb.Doc { return sb.Space().Concat(p.ShowLabel(l)) }))
	case *PContinue:
		return sb.Text("continue").Concat(prettySourceNodeOpt(p, n.Label, func(l *PLabelUse) sb.Doc { return sb.Space().Concat(p.ShowLabel(l)) }))
	case *PGoto:
		return sb.Text("goto").Append(p.ShowLabel(n.Label))
	case *PDeferStmt:
		switch e := n.Exp.(type) {
		case PExpression:
			return sb.Text("defer").Append(p.self.ShowExpr(e))
		case PStatement:
			return sb.Text("defer").Append(p.self.ShowStmt(e))
		}
	case *PBlock:
		return p.Block(ShowStmtList(p, n.Stmts.Values()))
	case *PSeq:
		return ShowStmtList(p, n.Stmts.Values())
	case *POutline:
		return p.self.ShowSpec(n.Spec).Concat(sb.Text("outline")).
			Concat(sb.Parens(p.Nest(sb.Line().Concat(p.self.ShowStmt(n.Body))).Concat(sb.Line())))
	case *PCritical:
		return sb.Text("critical").Concat(p.self.ShowExpr(n.Expr)).
			Concat(sb.Parens(p.Nest(sb.Line().Concat(ShowStmtList(p, n.Stmts.Values()))).Concat(sb.Line())))
	case *PClosureImplProof:
		return sb.Text("proof").Append(p.self.ShowExpr(n.Impl)).Concat(p.Block(ShowStmtList(p, n.Block.Stmts.Values())))
	case *PExplicitGhostStatement:
		return sb.Text("ghost").Append(p.self.ShowStmt(n.Actual))
	case *PAssert:
		return sb.Text("assert").Append(p.self.ShowExpr(n.Exp))
	case *PAssertByProof:
		return sb.Text("assert").Append(p.self.ShowExpr(n.Exp)).Append(sb.Text("by")).Append(p.self.ShowStmt(n.Block))
	case *PAssertByContra:
		return sb.Text("assert").Append(p.self.ShowExpr(n.Exp)).Append(sb.Text("by")).Append(sb.Text("contra")).Append(p.self.ShowStmt(n.Block))
	case *PRefute:
		return sb.Text("refute").Append(p.self.ShowExpr(n.Exp))
	case *PAssume:
		return sb.Text("assume").Append(p.self.ShowExpr(n.Exp))
	case *PExhale:
		return sb.Text("exhale").Append(p.self.ShowExpr(n.Exp))
	case *PInhale:
		return sb.Text("inhale").Append(p.self.ShowExpr(n.Exp))
	case *PUnfold:
		return sb.Text("unfold").Append(p.self.ShowExpr(n.Exp))
	case *PFold:
		return sb.Text("fold").Append(p.self.ShowExpr(n.Exp))
	case *PPackageWand:
		return sb.Text("package").Append(p.self.ShowExpr(n.Wand)).
			Append(prettySourceNodeOpt(p, n.ProofScript, func(b *PBlock) sb.Doc { return p.self.ShowStmt(b) }))
	case *PApplyWand:
		return sb.Text("apply").Append(p.self.ShowExpr(n.Wand))
	case *POpenDupPkgInv:
		return sb.Text("openDupPkgInv")
	case *PAssignSuchThat:
		return sb.Text("var").Append(p.self.ShowId(n.Left)).Append(p.self.ShowType(n.Typ)).Append(sb.Text(":|")).Append(p.self.ShowExpr(n.Cond))
	case *PMatchStatement:
		return sb.Text("match").Append(p.self.ShowExpr(n.Exp)).Append(p.Block(sb.Ssep(prettyDocs(n.Clauses.Values(), p.ShowMatchClauseStatement), sb.Line())))
	}
	return prettyMatchError(stmt)
}

func (p *DefaultPrettyPrinterBase) ShowPreStmt(n SourceAstOption[PSimpleStmt]) sb.Doc {
	return prettySourceNodeOpt(p, n, func(s PSimpleStmt) sb.Doc { return sb.Space().Concat(p.self.ShowStmt(s)).Concat(sb.Text(";")) })
}

func (p *DefaultPrettyPrinterBase) ShowAssOp(n PAssOp) sb.Doc {
	switch n.(type) {
	case *PAddOp:
		return sb.Text("+")
	case *PSubOp:
		return sb.Text("-")
	case *PMulOp:
		return sb.Text("*")
	case *PDivOp:
		return sb.Text("/")
	case *PModOp:
		return sb.Text("%")
	case *PBitAndOp:
		return sb.Text("&")
	case *PBitOrOp:
		return sb.Text("|")
	case *PBitXorOp:
		return sb.Text("^")
	case *PBitClearOp:
		return sb.Text("&^")
	case *PShiftLeftOp:
		return sb.Text("<<")
	case *PShiftRightOp:
		return sb.Text(">>")
	}
	return prettyMatchError(n)
}

func (p *DefaultPrettyPrinterBase) ShowIfClause(n *PIfClause) sb.Doc {
	return sb.Text("if").Concat(p.ShowPreStmt(n.Pre)).Append(p.self.ShowExpr(n.Condition)).Append(p.self.ShowStmt(n.Body))
}

func (p *DefaultPrettyPrinterBase) ShowExprSwitchClause(n PExprSwitchClause) sb.Doc {
	switch c := n.(type) {
	case *PExprSwitchDflt:
		return sb.Text("default").Concat(sb.Text(":")).Concat(ShowNestedStmtList(p, c.Body.Stmts.Values()))
	case *PExprSwitchCase:
		return sb.Text("case").Append(ShowExprList(p, c.Left.Values())).Concat(sb.Text(":")).Concat(ShowNestedStmtList(p, c.Body.Stmts.Values()))
	}
	return prettyMatchError(n)
}

func (p *DefaultPrettyPrinterBase) ShowTypeSwitchClause(n PTypeSwitchClause) sb.Doc {
	switch c := n.(type) {
	case *PTypeSwitchDflt:
		return sb.Text("default").Concat(sb.Text(":")).Concat(ShowNestedStmtList(p, c.Body.Stmts.Values()))
	case *PTypeSwitchCase:
		return sb.Text("case").Append(ShowList(c.Left.Values(), p.ShowExprOrType)).Concat(sb.Text(":")).Concat(p.Sequence(ShowStmtList(p, c.Body.Stmts.Values())))
	}
	return prettyMatchError(n)
}

func prettySelectClauses[T PSelectClause](p *DefaultPrettyPrinterBase, list []T) sb.Doc {
	return sb.Ssep(prettyDocs(list, func(n T) sb.Doc { return p.ShowSelectClause(n) }), sb.Line())
}

func (p *DefaultPrettyPrinterBase) ShowSelectClause(n PSelectClause) sb.Doc {
	switch c := n.(type) {
	case *PSelectDflt:
		return sb.Text("default").Concat(sb.Text(":")).Concat(ShowNestedStmtList(p, c.Body.Stmts.Values()))
	case *PSelectSend:
		return sb.Text("case").Append(p.self.ShowStmt(c.Send)).Concat(sb.Text(":")).Concat(ShowNestedStmtList(p, c.Body.Stmts.Values()))
	case *PSelectRecv:
		return sb.Text("case").Append(p.self.ShowExpr(c.Recv)).Concat(sb.Text(":")).Concat(ShowNestedStmtList(p, c.Body.Stmts.Values()))
	case *PSelectAssRecv:
		return sb.Text("case").Append(ShowExprList(p, c.Ass.Values())).Append(sb.Text("=")).Append(p.self.ShowExpr(c.Recv)).
			Concat(sb.Text(":")).Concat(ShowNestedStmtList(p, c.Body.Stmts.Values()))
	case *PSelectShortRecv:
		return sb.Text("case").Append(ShowIdList(p, c.Shorts.Values())).Append(sb.Text("=")).Append(p.self.ShowExpr(c.Recv)).
			Concat(sb.Text(":")).Concat(ShowNestedStmtList(p, c.Body.Stmts.Values()))
	}
	return prettyMatchError(n)
}

func (p *DefaultPrettyPrinterBase) ShowRange(n *PRange) sb.Doc {
	if _, wildcard := n.Enumerated.(*PWildcard); wildcard {
		return sb.Text("range").Append(p.self.ShowExpr(n.Exp))
	}
	return sb.Text("range").Append(p.self.ShowExpr(n.Exp)).Append(sb.Text("with")).Append(p.self.ShowId(n.Enumerated))
}

func (p *DefaultPrettyPrinterBase) ShowMatchClauseStatement(n *PMatchStmtCase) sb.Doc {
	return sb.Text("case").Append(p.ShowMatchPattern(n.Pattern)).Concat(sb.Text(":")).Append(p.Nest(sb.Line().Concat(ShowStmtList(p, n.Stmt.Values()))))
}

func (p *DefaultPrettyPrinterBase) ShowMatchPattern(exp PMatchPattern) sb.Doc {
	switch n := exp.(type) {
	case *PMatchWildcard:
		return sb.Text("_")
	case *PMatchBindVar:
		return p.self.ShowId(n.Idn)
	case *PMatchAdt:
		return p.self.ShowType(n.Clause).Concat(sb.Text("{")).Concat(sb.Ssep(prettyDocs(n.Fields.Values(), p.ShowMatchPattern), sb.Text(", "))).Concat(sb.Text("}"))
	case *PMatchValue:
		return sb.Text("`").Concat(p.self.ShowExpr(n.Lit)).Concat(sb.Text("`"))
	}
	return prettyMatchError(exp)
}

func (p *DefaultPrettyPrinterBase) ShowMatchExpClause(c PMatchExpClause) sb.Doc {
	switch n := c.(type) {
	case *PMatchExpDefault:
		return sb.Text("default:")
	case *PMatchExpCase:
		return sb.Text("case").Append(p.ShowMatchPattern(n.Pattern)).Concat(sb.Text(":"))
	}
	return prettyMatchError(c)
}

// Expressions.
func (p *DefaultPrettyPrinterBase) ShowExprOrType(expr PExpressionOrType) sb.Doc {
	switch n := expr.(type) {
	case *PReference:
		return sb.Parens(p.self.ShowExpr(n))
	case PExpression:
		return p.self.ShowExpr(n)
	case PType:
		return p.self.ShowType(n)
	}
	return prettyMatchError(expr)
}

func (p *DefaultPrettyPrinterBase) ShowMultSubExpr(expr PExpression) sb.Doc {
	switch expr.(type) {
	case *PAdd, *PSub:
		return sb.Parens(p.self.ShowExpr(expr))
	default:
		return p.self.ShowExpr(expr)
	}
}

func (p *DefaultPrettyPrinterBase) ShowSubtractionSubExpr(expr PExpression) sb.Doc {
	if _, ok := expr.(*PAdd); ok {
		return sb.Parens(p.self.ShowExpr(expr))
	}
	return p.self.ShowExpr(expr)
}

func (p *DefaultPrettyPrinterBase) ShowDivSubExpr(expr PExpression) sb.Doc {
	switch expr.(type) {
	case *PAdd, *PSub, *PMul:
		return sb.Parens(p.self.ShowExpr(expr))
	default:
		return p.self.ShowExpr(expr)
	}
}

// Precedence is the Scala enumeration order (including p1P5).
type Precedence int

const (
	precedenceP1 Precedence = iota + 1
	precedenceP1P5
	precedenceP2
	precedenceP3
	precedenceP4
	precedenceP5
	precedenceP6
	precedenceP7
)

func (p *DefaultPrettyPrinterBase) GetPrecedence(expr PExpressionOrType) Precedence {
	switch expr.(type) {
	case *PConditional:
		return precedenceP1
	case *PImplication:
		return precedenceP1P5
	case *POr:
		return precedenceP2
	case *PAnd:
		return precedenceP3
	case *PEquals, *PUnequals, *PLess, *PAtMost, *PGreater, *PAtLeast:
		return precedenceP4
	case *PAdd, *PSub:
		return precedenceP5
	case *PMul, *PDiv, *PMod:
		return precedenceP6
	default:
		return precedenceP7
	}
}

func (p *DefaultPrettyPrinterBase) ShowSubExpr(expr, subExpr PExpression) sb.Doc {
	if p.GetPrecedence(subExpr) < p.GetPrecedence(expr) {
		return sb.Parens(p.self.ShowExpr(subExpr))
	}
	return p.self.ShowExpr(subExpr)
}

func (p *DefaultPrettyPrinterBase) ShowSubExprOrType(expr, subExpr PExpressionOrType) sb.Doc {
	if p.GetPrecedence(subExpr) < p.GetPrecedence(expr) {
		return sb.Parens(p.ShowExprOrType(subExpr))
	}
	return p.ShowExprOrType(subExpr)
}

func (p *DefaultPrettyPrinterBase) ShowExpr(expr PExpression) sb.Doc {
	infix := func(l PExpression, op string, r PExpression) sb.Doc {
		return p.self.ShowExpr(l).Append(sb.Text(op)).Append(p.self.ShowExpr(r))
	}
	subInfix := func(l PExpression, op string, r PExpression) sb.Doc {
		return p.ShowSubExpr(expr, l).Append(sb.Text(op)).Append(p.ShowSubExpr(expr, r))
	}
	subOrTypeInfix := func(l PExpressionOrType, op string, r PExpressionOrType) sb.Doc {
		return p.ShowSubExprOrType(expr, l).Append(sb.Text(op)).Append(p.ShowSubExprOrType(expr, r))
	}
	switch n := expr.(type) {
	// Actual expressions.
	case *PReceive:
		return sb.Text("<-").Concat(p.self.ShowExpr(n.Operand))
	case *PReference:
		return sb.Text("&").Concat(p.self.ShowExpr(n.Operand))
	case *PDeref:
		return sb.Text("*").Concat(p.ShowExprOrType(n.Base))
	case *PDot:
		return p.ShowExprOrType(n.Base).Concat(sb.Dot()).Concat(p.self.ShowId(n.Id))
	case *PNegation:
		return sb.Text("!").Concat(p.self.ShowExpr(n.Operand))
	case *PNamedOperand:
		return p.self.ShowId(n.Id)
	case *PBoolLit:
		if n.Lit {
			return sb.Text("true")
		}
		return sb.Text("false")
	case *PIntLit:
		var prefix string
		switch n.Base {
		case util.Binary:
			prefix = "0b"
		case util.Octal:
			prefix = "0o"
		case util.Decimal:
			prefix = ""
		case util.Hexadecimal:
			prefix = "0x"
		default:
			return prettyMatchError(n.Base)
		}
		return sb.Text(prefix + n.Lit.Text(n.Base.Base()))
	case *PFloatLit:
		if n.decimalText != "" {
			return sb.Text(n.decimalText)
		}
		// Programmatically created literals without exact decimal provenance.
		return sb.Text(n.Lit.Text('g', -1))
	case *PNilLit:
		return sb.Text("nil")
	case *PStringLit:
		return sb.Text(n.Lit.Quoted())
	case *PCompositeLit:
		return p.ShowLiteralType(n.Typ).Append(p.ShowLiteralValue(n.Lit))
	case *PCompositeLitOrPredConstructor:
		return p.ShowLiteralType(n.Typ).Concat(p.ShowLiteralValue(n.Lit))
	case *PFunctionLit:
		return p.self.ShowFunctionLit(n)
	case *PInvoke:
		reveal := prettyIf(n.Reveal, func() sb.Doc { return sb.Text("reveal") })
		return reveal.Append(p.ShowExprOrType(n.Base)).Concat(sb.Parens(ShowExprList(p, n.Args.Values()))).
			Concat(prettySourceNodeOpt(p, n.Spec, func(s *PClosureSpecInstance) sb.Doc {
				return sb.EmptyDoc().Append(sb.Text("as")).Append(p.ShowMisc(s))
			}))
	case *PIndexedExp:
		return p.self.ShowExpr(n.Base).Concat(sb.Brackets(p.self.ShowExpr(n.Index)))
	case *PSliceExp:
		low := prettySourceNodeOpt(p, n.Low, p.self.ShowExpr)
		high := sb.Text(":").Concat(prettySourceNodeOpt(p, n.High, p.self.ShowExpr))
		c := prettySourceNodeOpt(p, n.Cap, func(e PExpression) sb.Doc { return sb.Text(":").Concat(p.self.ShowExpr(e)) })
		return p.self.ShowExpr(n.Base).Concat(sb.Brackets(low.Concat(high).Concat(c)))
	case *PUnpackSlice:
		return p.self.ShowExpr(n.Elem).Concat(sb.Text("..."))
	case *PTypeAssertion:
		return p.self.ShowExpr(n.Base).Concat(sb.Dot()).Concat(sb.Parens(p.self.ShowType(n.Typ)))
	case *PEquals:
		return subOrTypeInfix(n.Left, "==", n.Right)
	case *PUnequals:
		return subOrTypeInfix(n.Left, "!=", n.Right)
	case *PAnd:
		return subInfix(n.Left, "&&", n.Right)
	case *POr:
		return subInfix(n.Left, "||", n.Right)
	case *PLess:
		return subInfix(n.Left, "<", n.Right)
	case *PAtMost:
		return subInfix(n.Left, "<=", n.Right)
	case *PGreater:
		return subInfix(n.Left, ">", n.Right)
	case *PAtLeast:
		return subInfix(n.Left, ">=", n.Right)
	case *PAdd:
		return subInfix(n.Left, "+", n.Right)
	case *PSub:
		return subInfix(n.Left, "-", n.Right)
	case *PMul:
		return subInfix(n.Left, "*", n.Right)
	case *PMod:
		return subInfix(n.Left, "%", n.Right)
	case *PDiv:
		return subInfix(n.Left, "/", n.Right)
	case *PUnfolding:
		return sb.Text("unfolding").Append(p.self.ShowExpr(n.Pred)).Append(sb.Text("in")).Append(p.self.ShowExpr(n.Op))
	case *PAsserting:
		return sb.Text("asserting").Append(p.self.ShowExpr(n.Ass)).Append(sb.Text("in")).Append(p.self.ShowExpr(n.Op))
	case *PLength:
		return sb.Text("len").Concat(sb.Parens(p.self.ShowExpr(n.Exp)))
	case *PCapacity:
		return sb.Text("cap").Concat(sb.Parens(p.self.ShowExpr(n.Exp)))
	case *PMake:
		args := make([]PExpressionOrType, 1, 1+n.Args.Len())
		args[0] = n.Typ
		for _, a := range n.Args.Values() {
			args = append(args, a)
		}
		return sb.Text("make").Concat(sb.Parens(ShowList(args, func(a PExpressionOrType) sb.Doc {
			switch x := a.(type) {
			case PExpression:
				return p.self.ShowExpr(x)
			case PType:
				return p.self.ShowType(x)
			}
			return prettyMatchError(a)
		})))
	case *PNew:
		return sb.Text("new").Concat(sb.Parens(p.self.ShowType(n.Typ)))
	case *PBlankIdentifier:
		return sb.Text("_")
	case *PPredConstructor:
		// Predicate constructor instances already use {} delimiters.
		return p.Show(n.Id).Concat(sb.Braces(ShowList(n.Args.Values(), func(a SourceAstOption[PExpression]) sb.Doc {
			if a.IsDefined() {
				return p.self.ShowExpr(a.Get())
			}
			return sb.Text("_")
		})))
	case *PBitAnd:
		return infix(n.Left, "&", n.Right)
	case *PBitOr:
		return infix(n.Left, "|", n.Right)
	case *PBitXor:
		return infix(n.Left, "^", n.Right)
	case *PBitClear:
		return infix(n.Left, "&^", n.Right)
	case *PShiftLeft:
		return infix(n.Left, "<<", n.Right)
	case *PShiftRight:
		return infix(n.Left, ">>", n.Right)
	case *PBitNegation:
		return sb.Text("^").Concat(p.self.ShowExpr(n.Operand))
	case *PIota:
		return sb.Text("iota")
	// Ghost expressions.
	case *PGhostEquals:
		return infix(n.Left, "===", n.Right)
	case *PGhostUnequals:
		return infix(n.Left, "!==", n.Right)
	case *POld:
		return sb.Text("old").Concat(sb.Parens(p.self.ShowExpr(n.Operand)))
	case *PLet:
		return sb.Text("let").Append(p.self.ShowStmt(n.Ass)).Append(sb.Text("in")).Append(p.self.ShowExpr(n.Op))
	case *PLabeledOld:
		return sb.Text("old").Concat(sb.Brackets(sb.Text(n.Label.Name))).Concat(sb.Parens(p.self.ShowExpr(n.Operand)))
	case *PBefore:
		return sb.Text("before").Concat(sb.Parens(p.self.ShowExpr(n.Operand)))
	case *PConditional:
		return p.ShowSubExpr(expr, n.Cond).Concat(sb.Text("?")).Concat(p.ShowSubExpr(expr, n.Thn)).
			Concat(sb.Text(":")).Concat(p.ShowSubExpr(expr, n.Els))
	case *PForall:
		return sb.Text("forall").Append(ShowList(n.Vars.Values(), func(v *PBoundVariable) sb.Doc { return p.ShowMisc(v) })).
			Append(sb.Text("::")).Append(ShowList(n.Triggers.Values(), func(t *PTrigger) sb.Doc { return p.ShowMisc(t) })).Append(p.self.ShowExpr(n.Body))
	case *PExists:
		return sb.Text("exists").Append(ShowList(n.Vars.Values(), func(v *PBoundVariable) sb.Doc { return p.ShowMisc(v) })).
			Append(sb.Text("::")).Append(ShowList(n.Triggers.Values(), func(t *PTrigger) sb.Doc { return p.ShowMisc(t) })).Append(p.self.ShowExpr(n.Body))
	case *PImplication:
		return subInfix(n.Left, "==>", n.Right)
	case *PAccess:
		if _, full := n.Perm.(*PImplicitFullPerm); full {
			return sb.Text("acc").Concat(sb.Parens(p.self.ShowExpr(n.Exp)))
		}
		return sb.Text("acc").Concat(sb.Parens(p.self.ShowExpr(n.Exp).Concat(sb.Comma()).Append(p.self.ShowExpr(n.Perm))))
	case *PPredicateAccess:
		_, full := n.Perm.(*PImplicitFullPerm)
		switch e := PExpression(n.Pred).(type) {
		case *PInvoke:
			if full {
				return p.self.ShowExpr(e)
			}
		case PExpression:
			if full {
				return sb.Text("acc").Concat(sb.Parens(p.self.ShowExpr(e)))
			}
		}
		return sb.Text("acc").Concat(sb.Parens(p.self.ShowExpr(n.Pred).Concat(sb.Comma()).Append(p.self.ShowExpr(n.Perm))))
	case *PMagicWand:
		return subInfix(n.Left, "--*", n.Right)
	case *PClosureImplements:
		return p.self.ShowExpr(n.Closure).Append(sb.Text("implements")).Append(p.ShowMisc(n.Spec))
	case *PTypeOf:
		return sb.Text("typeOf").Concat(sb.Parens(p.self.ShowExpr(n.Exp)))
	case *PTypeExpr:
		return sb.Text("type").Concat(sb.Brackets(p.self.ShowType(n.Typ)))
	case *PIsComparable:
		return sb.Text("isComparable").Concat(sb.Parens(p.ShowExprOrType(n.Exp)))
	case *PLow:
		return sb.Text("low").Concat(sb.Parens(p.self.ShowExpr(n.Exp)))
	case *PLowContext:
		return sb.Text("low_context")
	case *PRel:
		return sb.Text("rel").Concat(sb.Parens(p.self.ShowExpr(n.Exp).Concat(sb.Comma()).Append(p.self.ShowExpr(n.Lit))))
	case *POptionNone:
		return sb.Text("none").Concat(sb.Brackets(p.self.ShowType(n.T)))
	case *POptionSome:
		return sb.Text("some").Concat(sb.Parens(p.self.ShowExpr(n.Exp)))
	case *POptionGet:
		return sb.Text("get").Concat(sb.Parens(p.self.ShowExpr(n.Exp)))
	case *PMatchExp:
		return sb.Text("match").Append(p.self.ShowExpr(n.Exp)).Append(p.Block(sb.Ssep(prettyDocs(n.Clauses.Values(), func(c PMatchExpClause) sb.Doc {
			var e PExpression
			switch clause := c.(type) {
			case *PMatchExpDefault:
				e = clause.Exp
			case *PMatchExpCase:
				e = clause.Exp
			default:
				return prettyMatchError(c)
			}
			return p.ShowMatchExpClause(c).Append(p.self.ShowExpr(e))
		}), sb.Line())))
	// Ghost collection and permission expressions.
	case *PElem:
		return subInfix(n.Left, "elem", n.Right)
	case *PMultiplicity:
		return subInfix(n.Left, "#", n.Right)
	case *PGhostCollectionUpdate:
		return p.self.ShowExpr(n.Col).Concat(prettyIf(n.Clauses.Len() != 0, func() sb.Doc {
			return sb.Brackets(ShowList(n.Clauses.Values(), p.ShowGhostColUpdateClause))
		}))
	case *PSequenceConversion:
		return sb.Text("seq").Concat(sb.Parens(p.self.ShowExpr(n.Exp)))
	case *PRangeSequence:
		return sb.Text("seq").Concat(sb.Brackets(p.self.ShowExpr(n.Low).Append(sb.Text("..")).Append(p.self.ShowExpr(n.High))))
	case *PSequenceAppend:
		return subInfix(n.Left, "++", n.Right)
	case *PUnion:
		return subInfix(n.Left, "union", n.Right)
	case *PIntersection:
		return subInfix(n.Left, "intersection", n.Right)
	case *PSetMinus:
		return subInfix(n.Left, "setminus", n.Right)
	case *PSubset:
		return subInfix(n.Left, "subset", n.Right)
	case *PSetConversion:
		return sb.Text("set").Concat(sb.Parens(p.self.ShowExpr(n.Exp)))
	case *PMultisetConversion:
		return sb.Text("mset").Concat(sb.Parens(p.self.ShowExpr(n.Exp)))
	case *PMapKeys:
		return sb.Text("domain").Concat(sb.Parens(p.self.ShowExpr(n.Exp)))
	case *PMapValues:
		return sb.Text("range").Concat(sb.Parens(p.self.ShowExpr(n.Exp)))
	case *PMathMapConversion:
		return sb.Text("dict").Concat(sb.Parens(p.self.ShowExpr(n.Exp)))
	case *PFullPerm, *PImplicitFullPerm:
		return sb.Text("write")
	case *PNoPerm:
		return sb.Text("none")
	case *PWildcardPerm:
		return sb.Text("_")
	}
	return prettyMatchError(expr)
}

func (p *DefaultPrettyPrinterBase) ShowGhostColUpdateClause(clause *PGhostCollectionUpdateClause) sb.Doc {
	return p.self.ShowExpr(clause.Left).Append(sb.Text("=")).Append(p.self.ShowExpr(clause.Right))
}

func (p *DefaultPrettyPrinterBase) ShowLiteralType(typ PLiteralType) sb.Doc {
	switch n := typ.(type) {
	case PType:
		return p.self.ShowType(n)
	case *PImplicitSizeArrayType:
		return sb.Text("[...]").Concat(p.self.ShowType(n.Elem))
	}
	return prettyMatchError(typ)
}

func (p *DefaultPrettyPrinterBase) ShowCompositeKey(n PCompositeKey) sb.Doc {
	switch c := n.(type) {
	case *PIdentifierKey:
		return p.self.ShowId(c.Id)
	case PCompositeVal:
		return p.ShowCompositeVal(c)
	}
	return prettyMatchError(n)
}

func (p *DefaultPrettyPrinterBase) ShowCompositeVal(n PCompositeVal) sb.Doc {
	switch c := n.(type) {
	case *PExpCompositeVal:
		return p.self.ShowExpr(c.Exp)
	case *PLitCompositeVal:
		return p.ShowLiteralValue(c.Lit)
	}
	return prettyMatchError(n)
}

func (p *DefaultPrettyPrinterBase) ShowLiteralValue(lit *PLiteralValue) sb.Doc {
	return sb.Braces(sb.Ssep(prettyDocs(lit.Elems.Values(), p.ShowKeyedElement), sb.Comma()).Concat(sb.Space()))
}

func (p *DefaultPrettyPrinterBase) ShowKeyedElement(n *PKeyedElement) sb.Doc {
	return prettySourceNodeOpt(p, n.Key, func(k PCompositeKey) sb.Doc { return p.ShowCompositeKey(k).Concat(sb.Text(":")) }).Append(p.ShowCompositeVal(n.Exp))
}

// Types.
func (p *DefaultPrettyPrinterBase) ShowType(typ PType) sb.Doc {
	switch t := typ.(type) {
	case PActualType:
		return p.ShowActualType(t)
	case PGhostType:
		return p.ShowGhostType(t)
	}
	return prettyMatchError(typ)
}

func (p *DefaultPrettyPrinterBase) ShowActualType(typ PActualType) sb.Doc {
	switch t := typ.(type) {
	case *PNamedOperand:
		return p.self.ShowId(t.Id)
	case *PBoolType:
		return sb.Text("bool")
	case *PStringType:
		return sb.Text("string")
	case *PIntType:
		return sb.Text("int")
	case *PInt8Type:
		return sb.Text("int8")
	case *PInt16Type:
		return sb.Text("int16")
	case *PInt32Type:
		return sb.Text("int32")
	case *PRune:
		return sb.Text("rune")
	case *PInt64Type:
		return sb.Text("int64")
	case *PUIntType:
		return sb.Text("uint")
	case *PUInt8Type:
		return sb.Text("uint8")
	case *PByte:
		return sb.Text("byte")
	case *PUInt16Type:
		return sb.Text("uint16")
	case *PUInt32Type:
		return sb.Text("uint32")
	case *PUInt64Type:
		return sb.Text("uint64")
	case *PUIntPtr:
		return sb.Text("uintptr")
	case *PFloat32:
		return sb.Text("float32")
	case *PFloat64:
		return sb.Text("float64")
	case *PArrayType:
		return sb.Brackets(p.self.ShowExpr(t.Len)).Concat(p.self.ShowType(t.Elem))
	case *PSliceType:
		return sb.Brackets(sb.EmptyDoc()).Concat(p.self.ShowType(t.Elem))
	case *PVariadicType:
		return sb.Text("...").Concat(p.self.ShowType(t.Elem))
	case *PMapType:
		return sb.Text("map").Concat(sb.Brackets(p.self.ShowType(t.Key))).Concat(p.self.ShowType(t.Elem))
	case *PDeref:
		return sb.Text("*").Concat(p.ShowExprOrType(t.Base))
	case *PDot:
		return p.ShowExprOrType(t.Base).Concat(sb.Dot()).Concat(p.self.ShowId(t.Id))
	case *PBiChannelType:
		return sb.Text("chan").Append(p.self.ShowType(t.Elem))
	case *PSendChannelType:
		return sb.Text("chan").Concat(sb.Text("<-")).Append(p.self.ShowType(t.Elem))
	case *PRecvChannelType:
		return sb.Text("<-").Concat(sb.Text("chan")).Append(p.self.ShowType(t.Elem))
	case *PStructType:
		return sb.Text("struct").Append(p.Block(sb.Ssep(prettyDocs(t.Clauses.Values(), p.ShowStructClause), sb.Line())))
	case *PFunctionType:
		return sb.Text("func").Concat(sb.Parens(ShowParameterList(p, t.Args.Values()))).Concat(p.ShowResult(t.Result))
	case *PInterfaceType:
		embedded := prettyDocs(t.Embedded.Values(), func(c *PInterfaceName) sb.Doc { return p.ShowInterfaceClause(c) })
		methods := prettyDocs(t.MethSpecs.Values(), func(c *PMethodSig) sb.Doc { return p.ShowInterfaceClause(c) })
		preds := prettyDocs(t.PredSpecs.Values(), func(c *PMPredicateSig) sb.Doc { return p.ShowInterfaceClause(c) })
		return sb.Text("interface").Append(p.Block(sb.Ssep(embedded, sb.Line()).
			Concat(sb.Ssep(methods, sb.Line())).Concat(sb.Ssep(preds, sb.Line()))))
	case *PMethodReceiveName:
		return p.self.ShowType(t.Typ)
	case *PMethodReceiveActualPointer:
		return sb.Text("*").Concat(p.self.ShowType(t.Typ))
	}
	return prettyMatchError(typ)
}

func (p *DefaultPrettyPrinterBase) ShowGhostType(typ PGhostType) sb.Doc {
	switch t := typ.(type) {
	case *PPermissionType:
		return sb.Text("perm")
	case *PIntegerGhostType:
		return sb.Text("integer")
	case *PSequenceType:
		return sb.Text("seq").Concat(sb.Brackets(p.self.ShowType(t.Elem)))
	case *PSetType:
		return sb.Text("set").Concat(sb.Brackets(p.self.ShowType(t.Elem)))
	case *PMultisetType:
		return sb.Text("mset").Concat(sb.Brackets(p.self.ShowType(t.Elem)))
	case *PMathematicalMapType:
		return sb.Text("dict").Concat(sb.Brackets(p.self.ShowType(t.Keys))).Concat(p.self.ShowType(t.Values))
	case *POptionType:
		return sb.Text("option").Concat(sb.Brackets(p.self.ShowType(t.Elem)))
	case *PGhostPointerType:
		return sb.Text("gpointer").Concat(sb.Brackets(p.self.ShowType(t.Elem)))
	case *PExplicitGhostStructType:
		return sb.Text("ghost").Append(p.self.ShowType(t.Actual))
	case *PGhostSliceType:
		return sb.Text("ghost").Append(sb.Brackets(sb.EmptyDoc())).Concat(p.self.ShowType(t.Elem))
	case *PDomainType:
		return sb.Text("domain").Append(p.Block(sb.Ssep(append(prettyMiscDocs(p, t.Funcs.Values()), prettyMiscDocs(p, t.Axioms.Values())...), sb.Line())))
	case *PAdtType:
		return sb.Text("adt").Concat(p.Block(sb.Ssep(prettyMiscDocs(p, t.Clauses.Values()), sb.Line())))
	case *PMethodReceiveGhostPointer:
		return sb.Text("gpointer").Concat(sb.Brackets(p.self.ShowType(t.Typ)))
	case *PPredType:
		return sb.Text("pred").Concat(sb.Parens(ShowTypeList(p, t.Args.Values())))
	}
	return prettyMatchError(typ)
}

// Scala case classes compare constructor values. Do not compare the AST's
// embedded markers: they contain self references and formatting caches.
func prettyCaseClassEqual(a, b reflect.Value) bool {
	if !a.IsValid() || !b.IsValid() {
		return a.IsValid() == b.IsValid()
	}
	if a.Type() != b.Type() {
		return false
	}
	switch a.Kind() {
	case reflect.Pointer, reflect.Interface:
		if a.IsNil() || b.IsNil() {
			return a.IsNil() == b.IsNil()
		}
		switch x := a.Interface().(type) {
        case *SourceBodyPair:
            y,ok:=b.Interface().(*SourceBodyPair)
            if !ok { return false }
            if x==y { return true }
            return prettyCaseClassEqual(reflect.ValueOf(x.First()),reflect.ValueOf(y.First())) &&
                prettyCaseClassEqual(reflect.ValueOf(x.Second()),reflect.ValueOf(y.Second()))
        case *big.Int:
			return x.Cmp(b.Interface().(*big.Int)) == 0
		case *big.Float:
			return x.Cmp(b.Interface().(*big.Float)) == 0
		}
		if _,ok:=b.Interface().(*SourceBodyPair);ok { return false }
		return prettyCaseClassEqual(a.Elem(), b.Elem())
	case reflect.Struct:
		if a.Type()==reflect.TypeFor[SourceClosureSpecParamsVector]() {
            left,_:=SourceClosureSpecParamsVectorElements(a.Interface())
            right,_:=SourceClosureSpecParamsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceResultOutsVector]() {
            left,_:=SourceResultOutsVectorElements(a.Interface())
            right,_:=SourceResultOutsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
		if a.Type()==reflect.TypeFor[SourceStatementVector]() {
            left,_:=SourceStatementVectorElements(a.Interface())
            right,_:=SourceStatementVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceLoopInvariantsVector]() {
            left,_:=SourceLoopInvariantsVectorElements(a.Interface())
            right,_:=SourceLoopInvariantsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceFunctionSpecClausesVector]() {
            left,_:=SourceFunctionSpecClausesVectorElements(a.Interface())
            right,_:=SourceFunctionSpecClausesVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceFunctionSpecMeasuresVector]() {
            left,_:=SourceFunctionSpecMeasuresVectorElements(a.Interface())
            right,_:=SourceFunctionSpecMeasuresVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceFunctionSpecAnnotationsVector]() {
            left,_:=SourceFunctionSpecAnnotationsVectorElements(a.Interface())
            right,_:=SourceFunctionSpecAnnotationsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceTypeSwitchCaseLeftVector]() {
            left,_:=SourceTypeSwitchCaseLeftVectorElements(a.Interface())
            right,_:=SourceTypeSwitchCaseLeftVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceAdtClausesVector]() {
            left,_:=SourceAdtClausesVectorElements(a.Interface())
            right,_:=SourceAdtClausesVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceStructEmbeddedVector]() {
            left,_:=SourceStructEmbeddedVectorElements(a.Interface())
            right,_:=SourceStructEmbeddedVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceFieldDeclsVector]() {
            left,_:=SourceFieldDeclsVectorElements(a.Interface())
            right,_:=SourceFieldDeclsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceAdtFieldGroupsVector]() {
            left,_:=SourceAdtFieldGroupsVectorElements(a.Interface())
            right,_:=SourceAdtFieldGroupsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceStructClausesVector]() {
            left,_:=SourceStructClausesVectorElements(a.Interface())
            right,_:=SourceStructClausesVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourcePkgInvariantsVector]() {
            left,_:=SourcePkgInvariantsVectorElements(a.Interface())
            right,_:=SourcePkgInvariantsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceFriendPkgDeclsVector]() {
            left,_:=SourceFriendPkgDeclsVectorElements(a.Interface())
            right,_:=SourceFriendPkgDeclsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceProgramDeclarationsVector]() {
            left,_:=SourceProgramDeclarationsVectorElements(a.Interface())
            right,_:=SourceProgramDeclarationsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceProgramImportsVector]() {
            left,_:=SourceProgramImportsVectorElements(a.Interface())
            right,_:=SourceProgramImportsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourcePackageProgramsVector]() {
            left,_:=SourcePackageProgramsVectorElements(a.Interface())
            right,_:=SourcePackageProgramsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceBackendAnnotationValuesVector]() {
            left,_:=SourceBackendAnnotationValuesVectorElements(a.Interface())
            right,_:=SourceBackendAnnotationValuesVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceAddressabilityVector]() {
            left,_:=SourceAddressabilityVectorElements(a.Interface())
            right,_:=SourceAddressabilityVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceAssigneeVector]() {
            left,_:=SourceAssigneeVectorElements(a.Interface())
            right,_:=SourceAssigneeVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceUnkLikeIdVector]() {
            left,_:=SourceUnkLikeIdVectorElements(a.Interface())
            right,_:=SourceUnkLikeIdVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceIdnUnkVector]() {
            left,_:=SourceIdnUnkVectorElements(a.Interface())
            right,_:=SourceIdnUnkVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceMeasureTupleVector]() {
            left,_:=SourceMeasureTupleVectorElements(a.Interface())
            right,_:=SourceMeasureTupleVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourcePredArgsVector]() {
            left,_:=SourcePredArgsVectorElements(a.Interface())
            right,_:=SourcePredArgsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceBoundVariablesVector]() {
            left,_:=SourceBoundVariablesVectorElements(a.Interface())
            right,_:=SourceBoundVariablesVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceMatchStmtClausesVector]() {
            left,_:=SourceMatchStmtClausesVectorElements(a.Interface())
            right,_:=SourceMatchStmtClausesVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceDomainFunctionsVector]() {
            left,_:=SourceDomainFunctionsVectorElements(a.Interface())
            right,_:=SourceDomainFunctionsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceDomainAxiomsVector]() {
            left,_:=SourceDomainAxiomsVectorElements(a.Interface())
            right,_:=SourceDomainAxiomsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceInterfaceEmbeddedVector]() {
            left,_:=SourceInterfaceEmbeddedVectorElements(a.Interface())
            right,_:=SourceInterfaceEmbeddedVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceInterfaceMethodSpecsVector]() {
            left,_:=SourceInterfaceMethodSpecsVectorElements(a.Interface())
            right,_:=SourceInterfaceMethodSpecsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceInterfacePredSpecsVector]() {
            left,_:=SourceInterfacePredSpecsVectorElements(a.Interface())
            right,_:=SourceInterfacePredSpecsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourcePredTypeArgsVector]() {
            left,_:=SourcePredTypeArgsVectorElements(a.Interface())
            right,_:=SourcePredTypeArgsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceMatchExpClausesVector]() {
            left,_:=SourceMatchExpClausesVectorElements(a.Interface())
            right,_:=SourceMatchExpClausesVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceMatchExpDefaultsVector]() {
            left,_:=SourceMatchExpDefaultsVectorElements(a.Interface())
            right,_:=SourceMatchExpDefaultsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceMatchExpCasesVector]() {
            left,_:=SourceMatchExpCasesVectorElements(a.Interface())
            right,_:=SourceMatchExpCasesVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceIfClausesVector]() {
            left,_:=SourceIfClausesVectorElements(a.Interface())
            right,_:=SourceIfClausesVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceDefLikeIDsVector]() {
            left,_:=SourceDefLikeIDsVectorElements(a.Interface())
            right,_:=SourceDefLikeIDsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceSelectDfltVector]() {
            left,_:=SourceSelectDfltVectorElements(a.Interface())
            right,_:=SourceSelectDfltVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceSelectShortRecvVector]() {
            left,_:=SourceSelectShortRecvVectorElements(a.Interface())
            right,_:=SourceSelectShortRecvVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceSelectAssRecvVector]() {
            left,_:=SourceSelectAssRecvVectorElements(a.Interface())
            right,_:=SourceSelectAssRecvVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceSelectRecvVector]() {
            left,_:=SourceSelectRecvVectorElements(a.Interface())
            right,_:=SourceSelectRecvVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceSelectSendVector]() {
            left,_:=SourceSelectSendVectorElements(a.Interface())
            right,_:=SourceSelectSendVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceSwitchDefaultBlocksVector]() {
            left,_:=SourceSwitchDefaultBlocksVectorElements(a.Interface())
            right,_:=SourceSwitchDefaultBlocksVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceTypeSwitchCasesVector]() {
            left,_:=SourceTypeSwitchCasesVectorElements(a.Interface())
            right,_:=SourceTypeSwitchCasesVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceExprSwitchCasesVector]() {
            left,_:=SourceExprSwitchCasesVectorElements(a.Interface())
            right,_:=SourceExprSwitchCasesVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceMethodImplementationProofsVector]() {
            left,_:=SourceMethodImplementationProofsVectorElements(a.Interface())
            right,_:=SourceMethodImplementationProofsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceImplementationProofAliasesVector]() {
            left,_:=SourceImplementationProofAliasesVectorElements(a.Interface())
            right,_:=SourceImplementationProofAliasesVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceConstSpecsVector]() {
            left,_:=SourceConstSpecsVectorElements(a.Interface())
            right,_:=SourceConstSpecsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceGhostCollectionUpdateClausesVector]() {
            left,_:=SourceGhostCollectionUpdateClausesVectorElements(a.Interface())
            right,_:=SourceGhostCollectionUpdateClausesVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceMatchPatternVector]() {
            left,_:=SourceMatchPatternVectorElements(a.Interface())
            right,_:=SourceMatchPatternVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceTriggerListVector]() {
            left,_:=SourceTriggerListVectorElements(a.Interface())
            right,_:=SourceTriggerListVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceTriggerExpressionsVector]() {
            left,_:=SourceTriggerExpressionsVectorElements(a.Interface())
            right,_:=SourceTriggerExpressionsVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceShareableParametersVector]() {
            left,_:=SourceShareableParametersVectorElements(a.Interface())
            right,_:=SourceShareableParametersVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceImportPresVector]() {
            left,_:=SourceImportPresVectorElements(a.Interface())
            right,_:=SourceImportPresVectorElements(b.Interface())
            return prettyCaseClassEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceAstOption[*PLabelUse]]() || a.Type()==reflect.TypeFor[SourceAstOption[PCompositeKey]]() || a.Type()==reflect.TypeFor[SourceAstOption[*PIdnDef]]() || a.Type()==reflect.TypeFor[SourceAstOption[*PClosureSpecInstance]]() || a.Type()==reflect.TypeFor[SourceAstOption[PType]]() || a.Type()==reflect.TypeFor[SourceAstOption[PTerminationMeasure]]() || a.Type()==reflect.TypeFor[SourceAstOption[PExpression]]() || a.Type()==reflect.TypeFor[SourceAstOption[*SourceBodyPair]]() || a.Type()==reflect.TypeFor[SourceAstOption[PSimpleStmt]]() || a.Type()==reflect.TypeFor[SourceAstOption[*PBlock]]() || a.Type()==reflect.TypeFor[SourceAstOption[PStatement]]() {
			left,_:=SourceAstNodeOptionProduct(a.Interface())
			right,_:=SourceAstNodeOptionProduct(b.Interface())
			if len(left)!=len(right){return false}
			if len(left)==0{return true}
			return prettyCaseClassEqual(reflect.ValueOf(left[0]),reflect.ValueOf(right[0]))
		}
		if a.Type().PkgPath() == "gobra-direct/ast/frontend" {
			if defined := a.FieldByName("Defined"); defined.IsValid() && !defined.Bool() {
				return !b.FieldByName("Defined").Bool()
			}
			for i := 0; i < a.NumField(); i++ {
				if a.Type().Field(i).IsExported() && !prettyCaseClassEqual(a.Field(i), b.Field(i)) {
					return false
				}
			}
			return true
		}
	case reflect.Slice, reflect.Array:
		if a.Len() != b.Len() {
			return false
		}
		for i := 0; i < a.Len(); i++ {
			if !prettyCaseClassEqual(a.Index(i), b.Index(i)) {
				return false
			}
		}
		return true
	}
	return reflect.DeepEqual(a.Interface(), b.Interface())
}

func (p *DefaultPrettyPrinterBase) ShowStructClause(c PStructClause) sb.Doc {
	switch n := c.(type) {
	case *PFieldDecls:
		rt.Require(n.Fields.Len() != 0, nil)
		t := n.Fields.At(0).Typ
		for _, field := range n.Fields.Values()[1:] {
			rt.Require(prettyCaseClassEqual(reflect.ValueOf(field.Typ), reflect.ValueOf(t)), nil)
		}
		return ShowIdList(p, prettyFieldIds(n.Fields.Values())).Append(p.self.ShowType(t))
	case *PEmbeddedDecl:
		return p.ShowEmbeddedType(n.Typ)
	case *PExplicitGhostStructClause:
		return p.ShowStructClause(n.Actual)
	}
	return prettyMatchError(c)
}

func prettyFieldIds(fields []*PFieldDecl) []*PIdnDef {
	ids := make([]*PIdnDef, len(fields))
	for i, f := range fields {
		ids[i] = f.Id
	}
	return ids
}

func (p *DefaultPrettyPrinterBase) ShowFieldDecl(f *PFieldDecl) sb.Doc {
	return p.self.ShowId(f.Id).Append(p.self.ShowType(f.Typ))
}

func (p *DefaultPrettyPrinterBase) ShowEmbeddedType(t PEmbeddedType) sb.Doc {
	switch n := t.(type) {
	case *PEmbeddedName:
		return p.self.ShowType(n.Typ)
	case *PEmbeddedPointer:
		return sb.Text("*").Concat(p.self.ShowType(n.Typ))
	}
	return prettyMatchError(t)
}

func (p *DefaultPrettyPrinterBase) ShowInterfaceClause(n PInterfaceClause) sb.Doc {
	switch c := n.(type) {
	case *PInterfaceName:
		return p.self.ShowType(c.Typ)
	case *PMethodSig:
		ghost := prettyIf(c.IsGhost, func() sb.Doc { return sb.Text("ghost").Concat(sb.Line()) })
		return ghost.Concat(p.self.ShowSpec(c.Spec)).Concat(p.self.ShowId(c.Id)).Concat(sb.Parens(ShowParameterList(p, c.Args.Values()))).Concat(p.ShowResult(c.Result))
	case *PMPredicateSig:
		return sb.Text("pred").Append(p.self.ShowId(c.Id)).Concat(sb.Parens(ShowParameterList(p, c.Args.Values())))
	}
	return prettyMatchError(n)
}

// Identifiers, labels, and backend annotations.
func (p *DefaultPrettyPrinterBase) ShowId(id PIdnNode) sb.Doc    { return sb.Text(id.GetName()) }
func (p *DefaultPrettyPrinterBase) ShowLabel(id PLabelNode) sb.Doc { return sb.Text(id.GetName()) }

func (p *DefaultPrettyPrinterBase) ShowBackendAnnotation(annotation *PBackendAnnotation) sb.Doc {
	return sb.Text(annotation.Key).Concat(sb.Parens(ShowList(annotation.Values.Values(), sb.Text)))
}

func (p *DefaultPrettyPrinterBase) ShowBackendAnnotations(annotations []*PBackendAnnotation) sb.Doc {
	if len(annotations) == 0 {
		return sb.EmptyDoc()
	}
	return sb.Text("#backend").Concat(sb.Brackets(ShowList(annotations, p.ShowBackendAnnotation)))
}

// Miscellaneous nodes.
func (p *DefaultPrettyPrinterBase) ShowMisc(id PMisc) sb.Doc {
	switch n := id.(type) {
	// Actual miscellaneous nodes.
	case *PRange:
		return p.ShowRange(n)
	case PReceiver:
		return p.ShowReceiver(n)
	case *PResult:
		return p.ShowResult(n)
	case PEmbeddedType:
		return p.ShowEmbeddedType(n)
	case PActualParameter:
		return p.ShowParameter(n)
	case *PLiteralValue:
		return p.ShowLiteralValue(n)
	case *PKeyedElement:
		return p.ShowKeyedElement(n)
	case PCompositeVal:
		return p.ShowCompositeVal(n)
	case *PClosureDecl:
		return p.self.ShowFunctionLit(NewPFunctionLit(NewSourceAstNone[*PIdnDef](), n))
	case *PMethodImplementationProof:
		pure := prettyIf(n.IsPure, func() sb.Doc { return sb.Text("pure ") })
		return pure.Concat(sb.Parens(p.ShowParameter(n.Receiver))).Append(p.self.ShowId(n.Id)).
			Concat(sb.Parens(ShowParameterList(p, n.Args.Values()))).Concat(p.ShowResult(n.Result)).
			Concat(prettySourceBodyOpt(p, n.Body, p.showOptionalBody))
	// Ghost miscellaneous nodes.
	case *PClosureSpecInstance:
		return p.ShowExprOrType(n.Func).Concat(sb.Braces(sb.Ssep(prettyMiscDocs(p, n.Params.Values()), sb.Comma().Concat(sb.Space()))))
	case *PFPredBase:
		return p.self.ShowId(n.Id)
	case *PDottedBase:
		return p.ShowExprOrType(n.RecvWithId)
	case *PBoundVariable:
		return p.self.ShowId(n.Id).Concat(sb.Text(":")).Append(p.self.ShowType(n.Typ))
	case *PTrigger:
		return sb.Text("{").Concat(ShowExprList(p, n.Exps.Values())).Concat(sb.Text("}"))
	case *PExplicitGhostParameter:
		return p.ShowParameter(n.Actual)
	case *PDomainFunction:
		return sb.Text("func").Append(p.self.ShowId(n.Id)).Concat(sb.Parens(ShowParameterList(p, n.Args.Values()))).Concat(p.ShowResult(n.Result))
	case *PDomainAxiom:
		return sb.Text("axiom").Append(p.Block(p.self.ShowExpr(n.Exp)))
	case *PImplementationProofPredicateAlias:
		return sb.Text("pred").Append(p.self.ShowId(n.Left)).Append(sb.Text(":=")).Append(p.ShowExprOrType(n.Right))
	case *PAdtClause:
		return p.self.ShowId(n.Id).Append(p.Block(sb.Ssep(prettyDocs(n.Args.Values(), func(decl *PFieldDecls) sb.Doc {
			return ShowIdList(p, prettyFieldIds(decl.Fields.Values())).Append(p.self.ShowType(decl.Fields.At(0).Typ))
		}), sb.Line())))
	case *PMatchStmtCase:
		return p.ShowMatchClauseStatement(n)
	case PMatchPattern:
		return p.ShowMatchPattern(n)
	case *PMatchExpDefault:
		return p.ShowMatchExpClause(n)
	case *PMatchExpCase:
		return p.ShowMatchExpClause(n)
	case *PBackendAnnotation:
		return p.ShowBackendAnnotation(n)
	}
	return prettyMatchError(id)
}

func (p *DefaultPrettyPrinterBase) ShowGhostCollectionUpdateClause(clause *PGhostCollectionUpdateClause) sb.Doc {
	return p.self.ShowExpr(clause.Left).Append(sb.Text("=")).Append(p.self.ShowExpr(clause.Right))
}

// ShortPrettyPrinterBase is ShortPrettyPrinter; its indent and width are the
// same as the default printer's, and its overrides omit the corresponding bodies.
type ShortPrettyPrinterBase struct{ *DefaultPrettyPrinterBase }

func NewShortPrettyPrinterBase() *ShortPrettyPrinterBase {
	p := &ShortPrettyPrinterBase{}
	p.DefaultPrettyPrinterBase = NewDefaultPrettyPrinterBase(p)
	return p
}

func (p *ShortPrettyPrinterBase) ShowMember(mem PMember) sb.Doc {
	switch n := mem.(type) {
	case *PConstDecl:
		return p.ShowConstDecl(n)
	case *PVarDecl:
		return p.ShowVarDecl(n)
	case PTypeDecl:
		return p.ShowTypeDecl(n)
	case *PFunctionDecl:
		return p.self.ShowSpec(n.Spec).Concat(sb.Text("func")).Append(p.self.ShowId(n.Id)).
			Concat(sb.Parens(ShowParameterList(p.DefaultPrettyPrinterBase, n.Args.Values()))).Concat(p.ShowResult(n.Result))
	case *PMethodDecl:
		return p.self.ShowSpec(n.Spec).Concat(sb.Text("func")).Append(p.ShowReceiver(n.Receiver)).Append(p.self.ShowId(n.Id)).
			Concat(sb.Parens(ShowParameterList(p.DefaultPrettyPrinterBase, n.Args.Values()))).Concat(p.ShowResult(n.Result))
	case *PImplementationProof:
		return p.self.ShowType(n.SubT).Append(sb.Text("implements")).Append(p.self.ShowType(n.SuperT))
	case *PExplicitGhostMember:
		return sb.Text("ghost").Append(p.self.ShowMember(n.Actual))
	case *PFPredicateDecl:
		return sb.Text("pred").Append(p.self.ShowId(n.Id)).Concat(sb.Parens(ShowParameterList(p.DefaultPrettyPrinterBase, n.Args.Values())))
	case *PMPredicateDecl:
		return sb.Text("pred").Append(p.ShowReceiver(n.Receiver)).Append(p.self.ShowId(n.Id)).
			Concat(sb.Parens(ShowParameterList(p.DefaultPrettyPrinterBase, n.Args.Values())))
	case *PClosureSpecDecl:
		return p.ShowClosureSpecDecl(n)
	}
	return prettyMatchError(mem)
}

func (p *ShortPrettyPrinterBase) ShowFunctionLit(lit *PFunctionLit) sb.Doc {
	n := lit.Decl
	return p.self.ShowSpec(n.Spec).Concat(sb.Text("func")).Append(prettySourceNodeOpt(p.DefaultPrettyPrinterBase, lit.Id, func(id *PIdnDef) sb.Doc {
		return p.self.ShowId(id)
	})).Concat(sb.Parens(ShowParameterList(p.DefaultPrettyPrinterBase, n.Args.Values()))).Concat(p.ShowResult(n.Result))
}
