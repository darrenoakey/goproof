// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/ast/frontend/Ast.scala.
// This translation currently covers the first package, member, and declaration blocks.
package frontend

import (
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/viper/rt"
	"sync"
)

// PNode mirrors sealed trait PNode: pretty, formatted, formattedShort, toString.
type PNode interface {
	Pretty(prettyPrinter PNodeFormatter) string
	Formatted() string
	FormattedShort() string
	String() string
	pNode()
	AttributeNode() *sourcebase.AttributeNode
}

// pNodeMarker supplies the PNode trait body to every node struct, as Scala's sealed
// trait does by inheritance. The trait's methods format `this`, so the marker holds a
// self reference to the enclosing node wired by Init; a node constructed without Init
// has no self and formatting it is a port programming error that fails loudly.
type pNodeMarker struct {
	self      PNode
	attributeNodeOnce sync.Once
	attributeNode *sourcebase.AttributeNode
	formatMu  sync.Mutex
	formatted  string
	formattedDone bool
	short      string
	shortDone  bool
}

// memo evaluates f once under the marker's lock and caches the result in cell.
func (p *pNodeMarker) memo(cell *string, done *bool, f func() string) string {
	p.formatMu.Lock()
	defer p.formatMu.Unlock()
	if *done {
		return *cell
	}
	*cell = f()
	*done = true
	return *cell
}

func (*pNodeMarker) pNode() {}

// AttributeNode returns the one monitor shared by all of this node's attributes.
// A freshly constructed node gets a separate cell; Init never changes its cell.
func (p *pNodeMarker) AttributeNode() *sourcebase.AttributeNode {
	p.attributeNodeOnce.Do(func() { p.attributeNode = &sourcebase.AttributeNode{} })
	return p.attributeNode
}

// Init wires a freshly constructed node so that its PNode methods format that node.
// It mirrors Scala's construction, where the trait methods are bound to the instance
// automatically: n.self = n. Usage: n := Init(&PBoolType{}).
func Init[T PNode](n T) T {
	setNodeSelf(n, n)
	return n
}

// setNodeSelf sets the self reference of n's embedded marker via the interface every
// node marker implements.
func setNodeSelf(n PNode, self PNode) {
	if s, ok := any(n).(interface{ setSelf(PNode) }); ok {
		s.setSelf(self)
	}
}

func (p *pNodeMarker) setSelf(self PNode) { p.self = self }

// node returns the self reference, or panics if the node was constructed without Init.
func (p *pNodeMarker) node() PNode {
	if p.self == nil {
		panic("ast/frontend: PNode constructed without Init; PNode methods need a self reference")
	}
	return p.self
}

// Pretty mirrors `def pretty(prettyPrinter = PNode.defaultPrettyPrinter) = prettyPrinter.format(this)`.
func (p *pNodeMarker) Pretty(prettyPrinter PNodeFormatter) string {
	if prettyPrinter == nil {
		prettyPrinter = DefaultPrettyPrinter
	}
	if prettyPrinter == nil {
		panic("ast/frontend: no pretty printer bound; PrettyPrinter.scala is not translated yet")
	}
	return prettyPrinter.Format(p.node())
}

// Formatted mirrors `lazy val formatted = pretty()`, memoized like the lazy val.
func (p *pNodeMarker) Formatted() string {
	return p.memo(&p.formatted, &p.formattedDone, func() string { return p.Pretty(DefaultPrettyPrinter) })
}

// FormattedShort mirrors `lazy val formattedShort = pretty(PNode.shortPrettyPrinter)`.
func (p *pNodeMarker) FormattedShort() string {
	return p.memo(&p.short, &p.shortDone, func() string { return p.Pretty(ShortPrettyPrinter) })
}

// String mirrors `override def toString = formatted`.
func (p *pNodeMarker) String() string { return p.Formatted() }

// DefaultPrettyPrinter and ShortPrettyPrinter are PNode.defaultPrettyPrinter and
// PNode.shortPrettyPrinter. Scala constructs them from PrettyPrinter.scala
// (DefaultPrettyPrinter, ShortPrettyPrinter); the values are bound when that source is
// translated. Using formatting before they are bound is a programming error in the port,
// not a silent fallback.
var (
	DefaultPrettyPrinter PNodeFormatter
	ShortPrettyPrinter   PNodeFormatter
)

type PPkg = string
type PackageInfo = sourcebase.PackageInfo
type Positions = sourcebase.Positions

type PNodeFormatter interface{ Format(PNode) string }

type PNodeFormatting struct {
	node           PNode
	defaultPrinter PNodeFormatter
	shortPrinter   PNodeFormatter
	defaultOnce    sync.Once
	shortOnce      sync.Once
	formatted      string
	formattedShort string
}

func NewPNodeFormatting(node PNode, defaultPrinter, shortPrinter PNodeFormatter) *PNodeFormatting {
	return &PNodeFormatting{node: node, defaultPrinter: defaultPrinter, shortPrinter: shortPrinter}
}

func (f *PNodeFormatting) Pretty(prettyPrinter PNodeFormatter) string {
	return prettyPrinter.Format(f.node)
}
func (f *PNodeFormatting) Formatted() string {
	f.defaultOnce.Do(func() { f.formatted = f.Pretty(f.defaultPrinter) })
	return f.formatted
}
func (f *PNodeFormatting) FormattedShort() string {
	f.shortOnce.Do(func() { f.formattedShort = f.Pretty(f.shortPrinter) })
	return f.formattedShort
}
func (f *PNodeFormatting) String() string { return f.Formatted() }

type PScope interface {
	PNode
	pScope()
}
type pScopeMarker struct{}

func (pScopeMarker) pScope() {}

type PUnorderedScope interface {
	PScope
	pUnorderedScope()
}
type pUnorderedScopeMarker struct{ pScopeMarker }

func (pUnorderedScopeMarker) pUnorderedScope() {}

type PPackage struct {
	pNodeMarker
	pUnorderedScopeMarker
	pCodeRootMarker
	PackageClause    *PPackageClause
	Programs         SourcePackageProgramsVector
	Positions        *PositionManager
	Info             *PackageInfo
	pPackageDerived
}

// Ast.scala:50–51. These lazy vals are not case-class constructor fields.
// Each per-package lazy initializer retains its actual flatMap Vector;
// subsequent reads return the same cell rather than another collection.
type pPackageDerived struct {
    imports      rt.Lazy[SourceProgramImportsVector]
    declarations rt.Lazy[SourceProgramDeclarationsVector]
}

func (p *PPackage) Imports() SourceProgramImportsVector {
    return p.imports.Get(func() SourceProgramImportsVector {
        var out []PImport
        for _,program:=range p.Programs.Values() {
            out=append(out,program.Imports.Values()...)
        }
        return NewSourceProgramImportsVectorFromBuilderResult(out)
    })
}
func (p *PPackage) Declarations() SourceProgramDeclarationsVector {
    return p.declarations.Get(func() SourceProgramDeclarationsVector {
        var out []PMember
        for _,program:=range p.Programs.Values() {
            out=append(out,program.Declarations.Values()...)
        }
        return NewSourceProgramDeclarationsVectorFromBuilderResult(out)
    })
}

type PProgram struct {
	pNodeMarker
	pUnorderedScopeMarker
	PackageClause *PPackageClause
	PkgInvariants SourcePkgInvariantsVector
	Imports       SourceProgramImportsVector
	Friends       SourceFriendPkgDeclsVector
	Declarations  SourceProgramDeclarationsVector
}

type PPreamble struct {
	pNodeMarker
	pUnorderedScopeMarker
	PackageClause *PPackageClause
	PkgInvariants SourcePkgInvariantsVector
	Imports       SourceProgramImportsVector
	Friends       SourceFriendPkgDeclsVector
	Positions     *PositionManager
}

type PPkgInvariant struct {
	pNodeMarker
	Inv        PExpression
	Duplicable bool
}

type PPackageClause struct {
	pNodeMarker
	ID *PPkgDef
}

type PImport interface {
	PNode
	ImportPath() string
	ImportPres() SourceImportPresVector
}

type PQualifiedImport interface {
	PImport
	pQualifiedImport()
}

type pQualifiedImportMarker struct{}

func (pQualifiedImportMarker) pQualifiedImport() {}

type PExplicitQualifiedImport struct {
	pNodeMarker
	pQualifiedImportMarker
	Qualifier PDefLikeId
	Path      string
	Pres      SourceImportPresVector
}

func (p *PExplicitQualifiedImport) ImportPath() string { return p.Path }
func (p *PExplicitQualifiedImport) ImportPres() SourceImportPresVector {
	return p.Pres
}

// IllegalArgumentException is the native carrier for the failed Reconstruct arity/type case.
type IllegalArgumentException = rt.IllegalArgumentException

type PImplicitQualifiedImport struct {
	pNodeMarker
	pQualifiedImportMarker
	Path string
	Pres SourceImportPresVector
}

func (p *PImplicitQualifiedImport) ImportPath() string { return p.Path }
func (p *PImplicitQualifiedImport) ImportPres() SourceImportPresVector {
	return p.Pres
}
func (p *PImplicitQualifiedImport) Arity() int         { return 1 }
func (p *PImplicitQualifiedImport) Deconstruct() []any { return []any{p.Path} }
func (p *PImplicitQualifiedImport) Reconstruct(components []any) any {
	if len(components) == 1 {
		if path, ok := components[0].(string); ok {
			return Init(&PImplicitQualifiedImport{Path: path, Pres: p.Pres})
		}
	}
	// Scala: `case _ => new IllegalArgumentException` returns the exception; it does not throw it.
	return rt.NewIllegalArgumentException("")
}

type PUnqualifiedImport struct {
	pNodeMarker
	Path string
	Pres SourceImportPresVector
}

func (p *PUnqualifiedImport) ImportPath() string        { return p.Path }
func (p *PUnqualifiedImport) ImportPres() SourceImportPresVector { return p.Pres }

type PFriendPkgDecl struct {
	pNodeMarker
	Path      string
	Assertion PExpression
}

type PGhostifiable interface {
	PNode
	pGhostifiable()
}
type PMember interface {
	PNode
	pMember()
}
type PDeclaration interface {
	PMember
	PStatement
}
type PWithBody interface {
	PNode
	GetBody() SourceAstOption[*SourceBodyPair]
	pWithBody()
}
type PActualMember interface {
	PMember
	pActualMember()
}
type PGhostifiableMember interface {
	PActualMember
	PGhostifiable
}
type PProofAnnotation interface {
	PNode
	NonGhostChildren() []PNode
}

// PDependentDef is a nominal trait in src/main/scala/viper/gobra/ast/frontend/Ast.scala. The marker method keeps
// *PFunctionDecl, which has an id but does not extend PDependentDef, from satisfying it.
type PDependentDef interface {
	PNode
	GetID() *PIdnDef
	pDependentDef()
}
type PCodeRoot interface {
	PNode
	pCodeRoot()
}

// PCodeRootWithScope is the Scala intersection type `PCodeRoot with PScope`, the return
// type of TypeInfo.codeRoot and ExternalTypeInfo.codeRoot.
type PCodeRootWithScope interface {
	PCodeRoot
	PScope
}
type pCodeRootMarker struct{}

func (pCodeRootMarker) pCodeRoot() {}

type PCodeRootWithResult interface {
	PCodeRoot
	GetArgs() []PParameter
	GetResult() *PResult
}
type PCodeRootWithSpec interface {
	PCodeRootWithResult
	GetSpec() *PFunctionSpec
}

type pGhostifiableMarker struct{}

func (pGhostifiableMarker) pGhostifiable() {}

type pMemberMarker struct{}

func (pMemberMarker) pMember() {}

type pDeclarationMarker struct{}
type pWithBodyMarker struct{}

func (pWithBodyMarker) pWithBody() {}

type pActualMemberMarker struct{}

func (pActualMemberMarker) pActualMember() {}

type pGhostifiableMemberMarker struct{}
type pProofAnnotationMarker struct{}
type pDependentDefMarker struct{}

func (pDependentDefMarker) pDependentDef() {}

type pCodeRootWithResultMarker struct{}
type pCodeRootWithSpecMarker struct{}
