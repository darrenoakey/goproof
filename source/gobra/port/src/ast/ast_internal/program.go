// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/ast/internal/Program.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
//
// The internal (translator-facing) AST. Scala mixes sealed traits into case classes; here
// every trait is an interface with a marker method isX(), and a case class is a struct
// embedding the marker of EVERY trait in its extends/with clause, so type assertions on
// any supertype succeed like a Scala pattern. The second parameter list `(val info:
// Source.Parser.Info)` becomes the exported field Info. `require` clauses become
// constructor panics with the same condition. Parameterized parents BinaryExpr("op") and
// PrettyType("lit") become a marker plus an Operator/Pretty field; PrettyType(<expr>) with
// a computed expression gets its Pretty() body in types.go.
package internal

import (
	"math/big"
	"slices"
	"unicode/utf16"

	"gobra-direct/frontend/info/base"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/util"
)

// Node mirrors `trait Node extends Rewritable with Product` (Node.scala); its methods are
// translated in node.go.
type Node interface {
	GetInfo() reporting.ParserInfo
	// String mirrors `override def toString: String = formatted`.
	String() string
	isNode()
}

type nodeMarker struct{}

func (nodeMarker) isNode() {}

// prettyTypeMarker is the marker of `sealed abstract class PrettyType(pretty: => String) extends Type`.
type prettyTypeMarker struct{
    typeMarker
    monitor *sourceInternalLazyMonitor
    rendered *sourceInternalLazyCell[string]
}
func newSourcePrettyTypeMarker() prettyTypeMarker {
    return prettyTypeMarker{monitor:new(sourceInternalLazyMonitor),rendered:new(sourceInternalLazyCell[string])}
}
func (m *prettyTypeMarker) sourcePrettyString(t Type)string{
    return m.rendered.get(m.monitor,func()string{return t.prettyValue()+t.GetAddressability().Pretty()})
}
// BinaryExpr mirrors `sealed abstract class BinaryExpr(val operator: String) extends Expr`.
// The accessors are GetX because the structs carry fields Left, Operator and Right.
type BinaryExpr interface {
	Expr
	GetLeft() Expr
	GetOperator() string
	GetRight() Expr
	isBinaryExpr()
}

type binaryExprMarker struct{ exprMarker }

func (binaryExprMarker) isBinaryExpr() {}

// BinaryIntExpr mirrors `sealed abstract class BinaryIntExpr(override val operator: String)
// extends BinaryExpr(operator) with IntOperation`; its typ is binaryIntExprTyp.
type BinaryIntExpr interface {
	BinaryExpr
	IntOperation
	isBinaryIntExpr()
}

type binaryIntExprMarker struct {
	binaryExprMarker
	intOperationMarker
}

func (binaryIntExprMarker) isBinaryIntExpr() {}

// Typed mirrors `sealed trait Typed { def typ: Type }`.
type Typed interface{ GetTyp() Type }

// *Opt are Option[X] for trait-typed X (value, Defined); Option[class] is a nil-able pointer.
type ExprOpt struct {
	Value   Expr
	Defined bool
}
type AssertionOpt struct {
	Value   Assertion
	Defined bool
}
type StmtOpt struct {
	Value   Stmt
	Defined bool
}
type TerminationMeasureOpt struct {
	Value   TerminationMeasure
	Defined bool
}

// Member mirrors `trait Member extends Node`.
type Member interface {
	Node
	isMember()
}

type memberMarker struct { nodeMarker }

func (memberMarker) isMember() {}

// BuiltInMember mirrors `trait BuiltInMember extends Member`.
type BuiltInMember interface {
	Member
	GetTag() base.BuiltInMemberTag
	GetProxy() Proxy
	GetArgsT() []Type
	isBuiltInMember()
}

type builtInMemberMarker struct { memberMarker }

func (builtInMemberMarker) isBuiltInMember() {}

// MethodLikeMember mirrors `trait MethodLikeMember extends Member`.
type MethodLikeMember interface {
	Member
	GetName() *MethodProxy
	isMethodLikeMember()
}

type methodLikeMemberMarker struct { memberMarker }

func (methodLikeMemberMarker) isMethodLikeMember() {}

// MethodMember mirrors `trait MethodMember extends MethodLikeMember`.
type MethodMember interface {
	MethodLikeMember
	GetReceiver() *ParameterIn
	GetArgs() []*ParameterIn
	GetResults() []*ParameterOut
	GetPres() []Assertion
	GetPosts() []Assertion
	GetTerminationMeasures() []TerminationMeasure
	GetBackendAnnotations() []*util.BackendAnnotation
	isMethodMember()
}

type methodMemberMarker struct { methodLikeMemberMarker }

func (methodMemberMarker) isMethodMember() {}

// FunctionLikeMember mirrors `trait FunctionLikeMember extends Member`.
type FunctionLikeMember interface {
	Member
	GetName() *FunctionProxy
	isFunctionLikeMember()
}

type functionLikeMemberMarker struct { memberMarker }

func (functionLikeMemberMarker) isFunctionLikeMember() {}

// FunctionLikeMemberOrLit mirrors `trait FunctionLikeMemberOrLit extends Node`.
type FunctionLikeMemberOrLit interface {
	Node
	GetArgs() []*ParameterIn
	GetResults() []*ParameterOut
	GetPres() []Assertion
	GetPosts() []Assertion
	GetTerminationMeasures() []TerminationMeasure
	GetBackendAnnotations() []*util.BackendAnnotation
	isFunctionLikeMemberOrLit()
}

type functionLikeMemberOrLitMarker struct { nodeMarker }

func (functionLikeMemberOrLitMarker) isFunctionLikeMemberOrLit() {}

// FunctionMember mirrors `trait FunctionMember extends FunctionLikeMember with FunctionLikeMemberOrLit`.
type FunctionMember interface {
	FunctionLikeMember
	FunctionLikeMemberOrLit
	isFunctionMember()
}

type functionMemberMarker struct { functionLikeMemberMarker; functionLikeMemberOrLitMarker }

func (functionMemberMarker) isFunctionMember() {}

// Location mirrors `trait Location extends Expr`.
type Location interface {
	Expr
	isLocation()
}

type locationMarker struct { exprMarker }

func (locationMarker) isLocation() {}

// PredicateMember mirrors `trait PredicateMember extends Member`.
type PredicateMember interface {
	Member
	GetPredicateProxy() PredicateProxy
	isPredicateMember()
}

type predicateMemberMarker struct { memberMarker }

func (predicateMemberMarker) isPredicateMember() {}

// FPredicateLikeMember mirrors `trait FPredicateLikeMember extends Member`.
type FPredicateLikeMember interface {
	Member
	GetName() *FPredicateProxy
	isFPredicateLikeMember()
}

type fPredicateLikeMemberMarker struct { memberMarker }

func (fPredicateLikeMemberMarker) isFPredicateLikeMember() {}

// MPredicateLikeMember mirrors `trait MPredicateLikeMember extends Member`.
type MPredicateLikeMember interface {
	Member
	GetName() *MPredicateProxy
	isMPredicateLikeMember()
}

type mPredicateLikeMemberMarker struct { memberMarker }

func (mPredicateLikeMemberMarker) isMPredicateLikeMember() {}

// Stmt mirrors `trait Stmt extends Node`.
type Stmt interface {
	Node
	isStmt()
}

type stmtMarker struct { nodeMarker }

func (stmtMarker) isStmt() {}

// Assignment mirrors `trait Assignment extends Stmt`.
type Assignment interface {
	Stmt
	isAssignment()
}

type assignmentMarker struct { stmtMarker }

func (assignmentMarker) isAssignment() {}

// Assignee mirrors `trait Assignee extends Node`.
type Assignee interface {
	Node
	isAssignee()
}

type assigneeMarker struct { nodeMarker }

func (assigneeMarker) isAssignee() {}

// MakeStmt mirrors `trait MakeStmt extends Stmt`.
type MakeStmt interface {
	Stmt
	GetTarget() *LocalVar
	GetTypeParam() Type
	isMakeStmt()
}

type makeStmtMarker struct { stmtMarker }

func (makeStmtMarker) isMakeStmt() {}

// Deferrable mirrors `trait Deferrable extends Stmt`.
type Deferrable interface {
	Stmt
	isDeferrable()
}

type deferrableMarker struct { stmtMarker }

func (deferrableMarker) isDeferrable() {}

// AssertBy mirrors `trait AssertBy extends Stmt`.
type AssertBy interface {
	Stmt
	GetAss() Assertion
	GetProof() Stmt
	isAssertBy()
}

type assertByMarker struct { stmtMarker }

func (assertByMarker) isAssertBy() {}

// MatchPattern mirrors `trait MatchPattern extends Node`.
type MatchPattern interface {
	Node
	isMatchPattern()
}

type matchPatternMarker struct { nodeMarker }

func (matchPatternMarker) isMatchPattern() {}

// Assertion mirrors `trait Assertion extends Node`.
type Assertion interface {
	Node
	isAssertion()
}

type assertionMarker struct { nodeMarker }

func (assertionMarker) isAssertion() {}

// TerminationMeasure mirrors `trait TerminationMeasure extends Assertion`.
type TerminationMeasure interface {
	Assertion
	CondOpt() ExprOpt
	isTerminationMeasure()
}

type terminationMeasureMarker struct { assertionMarker }

func (terminationMeasureMarker) isTerminationMeasure() {}

// ItfMethodMeasure mirrors `trait ItfMethodMeasure extends TerminationMeasure`.
type ItfMethodMeasure interface {
	TerminationMeasure
	isItfMethodMeasure()
}

type itfMethodMeasureMarker struct { terminationMeasureMarker }

func (itfMethodMeasureMarker) isItfMethodMeasure() {}

// NonItfMethodMeasure mirrors `trait NonItfMethodMeasure extends TerminationMeasure`.
type NonItfMethodMeasure interface {
	TerminationMeasure
	isNonItfMethodMeasure()
}

type nonItfMethodMeasureMarker struct { terminationMeasureMarker }

func (nonItfMethodMeasureMarker) isNonItfMethodMeasure() {}

// WildcardMeasure mirrors `trait WildcardMeasure extends TerminationMeasure`.
type WildcardMeasure interface {
	TerminationMeasure
	isWildcardMeasure()
}

type wildcardMeasureMarker struct { terminationMeasureMarker }

func (wildcardMeasureMarker) isWildcardMeasure() {}

// TupleTerminationMeasure mirrors `trait TupleTerminationMeasure extends TerminationMeasure`.
type TupleTerminationMeasure interface {
	TerminationMeasure
	TupleExprs() []Node
	isTupleTerminationMeasure()
}

type tupleTerminationMeasureMarker struct { terminationMeasureMarker }

func (tupleTerminationMeasureMarker) isTupleTerminationMeasure() {}

// Accessible mirrors `trait Accessible extends Node`.
type Accessible interface {
	Node
	isAccessible()
}

type accessibleMarker struct { nodeMarker }

func (accessibleMarker) isAccessible() {}

// PredicateAccess mirrors `trait PredicateAccess extends Node`.
type PredicateAccess interface {
	Node
	isPredicateAccess()
}

type predicateAccessMarker struct { nodeMarker }

func (predicateAccessMarker) isPredicateAccess() {}

// Expr mirrors `trait Expr extends Node with Typed with TriggerExpr`.
type Expr interface {
	Node
	Typed
	TriggerExpr
	isExpr()
}

type exprMarker struct { nodeMarker; triggerExprMarker }

func (exprMarker) isExpr() {}

// TriggerExpr mirrors `trait TriggerExpr extends Node`.
type TriggerExpr interface {
	Node
	isTriggerExpr()
}

type triggerExprMarker struct { nodeMarker }

func (triggerExprMarker) isTriggerExpr() {}

// Permission mirrors `trait Permission extends Expr`.
type Permission interface {
	Expr
	isPermission()
}

type permissionMarker struct { exprMarker }

func (permissionMarker) isPermission() {}

// TypeExpr mirrors `trait TypeExpr extends Expr`.
type TypeExpr interface {
	Expr
	isTypeExpr()
}

type typeExprMarker struct { exprMarker }

func (typeExprMarker) isTypeExpr() {}

// Addressable mirrors `trait Addressable extends Node`.
type Addressable interface {
	Node
	isAddressable()
}

type addressableMarker struct { nodeMarker }

func (addressableMarker) isAddressable() {}

// BoolOperation mirrors `trait BoolOperation extends Expr`.
type BoolOperation interface {
	Expr
	isBoolOperation()
}

type boolOperationMarker struct {
    exprMarker
    typ Type // actual eager BoolOperation.val; not a product child
}

func (boolOperationMarker) isBoolOperation() {}

// IntOperation mirrors `trait IntOperation extends Expr`.
type IntOperation interface {
	Expr
	isIntOperation()
}

type intOperationMarker struct { exprMarker }

func (intOperationMarker) isIntOperation() {}

// Lit mirrors `trait Lit extends Expr`.
type Lit interface {
	Expr
	isLit()
}

type litMarker struct { exprMarker }

func (litMarker) isLit() {}

// FunctionLitLike mirrors `trait FunctionLitLike extends Lit with FunctionLikeMemberOrLit`.
type FunctionLitLike interface {
	Lit
	FunctionLikeMemberOrLit
	GetName() *FunctionLitProxy
	GetCaptured() []struct{ F0 Expr; F1 *ParameterIn }
	isFunctionLitLike()
}

type functionLitLikeMarker struct { litMarker; functionLikeMemberOrLitMarker }

func (functionLitLikeMarker) isFunctionLitLike() {}

// CompositeLit mirrors `trait CompositeLit extends Lit`.
type CompositeLit interface {
	Lit
	isCompositeLit()
}

type compositeLitMarker struct { litMarker }

func (compositeLitMarker) isCompositeLit() {}

// Declaration mirrors `trait Declaration extends Node`.
type Declaration interface {
	Node
	isDeclaration()
}

type declarationMarker struct { nodeMarker }

func (declarationMarker) isDeclaration() {}

// BlockDeclaration mirrors `trait BlockDeclaration extends Declaration`.
type BlockDeclaration interface {
	Declaration
	isBlockDeclaration()
}

type blockDeclarationMarker struct { declarationMarker }

func (blockDeclarationMarker) isBlockDeclaration() {}

// Var mirrors `trait Var extends Expr with Location`.
type Var interface {
	Expr
	Location
	Id_() string
	isVar()
}

type varMarker struct { exprMarker; locationMarker }

func (varMarker) isVar() {}

// Global mirrors `trait Global extends Var`.
type Global interface {
	Var
	isGlobal()
}

type globalMarker struct { varMarker }

func (globalMarker) isGlobal() {}

// BodyVar mirrors `trait BodyVar extends Var`.
type BodyVar interface {
	Var
	isBodyVar()
}

type bodyVarMarker struct { varMarker }

func (bodyVarMarker) isBodyVar() {}

// AssignableVar mirrors `trait AssignableVar extends Var`.
type AssignableVar interface {
	Var
	isAssignableVar()
}

type assignableVarMarker struct { varMarker }

func (assignableVarMarker) isAssignableVar() {}

// Parameter mirrors `trait Parameter extends BodyVar`.
type Parameter interface {
	BodyVar
	isParameter()
}

type parameterMarker struct { bodyVarMarker }

func (parameterMarker) isParameter() {}

// GlobalConst mirrors `trait GlobalConst extends Global`.
type GlobalConst interface {
	Global
	isGlobalConst()
}

type globalConstMarker struct { globalMarker }

func (globalConstMarker) isGlobalConst() {}

// TopType mirrors `trait TopType`.
type TopType interface {
	isTopType()
}

type topTypeMarker struct{}

func (topTypeMarker) isTopType() {}

// Proxy mirrors `trait Proxy extends Node with Ordered[Proxy]`.
type Proxy interface {
	Node
	// Compare mirrors `override def compare(that: Proxy): Int`.
	Compare(that Proxy) int
	GetName() string
	isProxy()
}

type proxyMarker struct { nodeMarker }

func (proxyMarker) isProxy() {}

// MemberProxy mirrors `trait MemberProxy extends Proxy`.
type MemberProxy interface {
	Proxy
	GetUniqueName() string
	isMemberProxy()
}

type memberProxyMarker struct { proxyMarker }

func (memberProxyMarker) isMemberProxy() {}

// CallProxy mirrors `trait CallProxy extends Proxy`.
type CallProxy interface {
	Proxy
	isCallProxy()
}

type callProxyMarker struct { proxyMarker }

func (callProxyMarker) isCallProxy() {}

// FunctionMemberOrLitProxy mirrors `trait FunctionMemberOrLitProxy extends Proxy`.
type FunctionMemberOrLitProxy interface {
	Proxy
	isFunctionMemberOrLitProxy()
}

type functionMemberOrLitProxyMarker struct { proxyMarker }

func (functionMemberOrLitProxyMarker) isFunctionMemberOrLitProxy() {}

// PredicateProxy mirrors `trait PredicateProxy extends Proxy`.
type PredicateProxy interface {
	Proxy
	isPredicateProxy()
}

type predicateProxyMarker struct { proxyMarker }

func (predicateProxyMarker) isPredicateProxy() {}

// binaryIntExprMarker reaches these through several supertraits; Go would drop them as ambiguous.
func (binaryIntExprMarker) isExpr() {}
func (binaryIntExprMarker) isNode() {}
func (binaryIntExprMarker) isTriggerExpr() {}

// Program mirrors `case class Program(types: Vector[TopType], members: Vector[Member], table: LookupTable)(val info) extends Node`.
type Program struct {
	nodeMarker
	Types []TopType
	Members []Member
	Table *LookupTable
	Info reporting.ParserInfo
    sourceProgramFields *sourceProgramOwner
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Program) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Program) String() string { return formatted(x) }

func NewProgram(types []TopType, members []Member, table *LookupTable, info reporting.ParserInfo) *Program {
	return &Program{sourceLazy:new(sourceSelectedNodeLazy),Types: types, Members: members, Table: table, Info: info}
}


// GlobalVarDecl mirrors `case class GlobalVarDecl(left: Vector[GlobalVar], declStmts: Vector[Stmt])(val info) extends Member`.
type GlobalVarDecl struct {
	memberMarker
	Left []*GlobalVar
	DeclStmts []Stmt
	Info reporting.ParserInfo
    sourceGlobalVarFields *sourceGlobalVarOwner
    sourceLazy *sourceSelectedNodeLazy
}

func (x *GlobalVarDecl) GetInfo() reporting.ParserInfo { return x.Info }
func (x *GlobalVarDecl) String() string { return formatted(x) }

func NewGlobalVarDecl(left []*GlobalVar, declStmts []Stmt, info reporting.ParserInfo) *GlobalVarDecl {
	if !(len(declStmts) > 0) {
		panic("require failed: declStmts.nonEmpty")
	}
	return &GlobalVarDecl{sourceLazy:new(sourceSelectedNodeLazy),Left: left, DeclStmts: declStmts, Info: info}
}


// GlobalConstDecl mirrors `case class GlobalConstDecl(left: GlobalConst, right: Lit)(val info) extends Member`.
type GlobalConstDecl struct {
	memberMarker
	Left GlobalConst
	Right Lit
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *GlobalConstDecl) GetInfo() reporting.ParserInfo { return x.Info }
func (x *GlobalConstDecl) String() string { return formatted(x) }

func NewGlobalConstDecl(left GlobalConst, right Lit, info reporting.ParserInfo) *GlobalConstDecl {
	return &GlobalConstDecl{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info}
}


// Field mirrors `case class Field(name: String, typ: Type, ghost: Boolean)(val info) extends Node`.
type Field struct {
	nodeMarker
	Name string
	Typ Type
	Ghost bool
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Field) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Field) GetTyp() Type { return x.Typ }

func NewField(name string, typ Type, ghost bool, info reporting.ParserInfo) *Field {
	return &Field{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Typ: typ, Ghost: ghost, Info: info}
}


// Method mirrors `case class Method(receiver: Parameter.In, name: MethodProxy, args: Vector[Parameter.In], results: Vector[Parameter.Out], pres: Vector[Assertion], posts: Vector[Assertion], terminationMeasures: Vector[TerminationMeasure], backendAnnotations: Vector[BackendAnnotation], body: Option[MethodBody])(val info) extends Member with MethodMember`.
type Method struct {
	memberMarker
	methodMemberMarker
	Receiver *ParameterIn
	Name *MethodProxy
	Args []*ParameterIn
	Results []*ParameterOut
	Pres []Assertion
	Posts []Assertion
	TerminationMeasures []TerminationMeasure
	BackendAnnotations []*util.BackendAnnotation
	Body *MethodBody
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceImpureMember *sourceImpureMemberOwner
}

func (x *Method) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Method) GetName() *MethodProxy { return x.Name }
func (x *Method) GetReceiver() *ParameterIn { return x.Receiver }
func (x *Method) GetArgs() []*ParameterIn { return x.Args }
func (x *Method) GetResults() []*ParameterOut { return x.Results }
func (x *Method) GetPres() []Assertion { return x.Pres }
func (x *Method) GetPosts() []Assertion { return x.Posts }
func (x *Method) GetTerminationMeasures() []TerminationMeasure { return x.TerminationMeasures }
func (x *Method) GetBackendAnnotations() []*util.BackendAnnotation { return x.BackendAnnotations }
func (x *Method) String() string { return formatted(x) }

func NewMethod(
	receiver *ParameterIn,
	name *MethodProxy,
	args []*ParameterIn,
	results []*ParameterOut,
	pres []Assertion,
	posts []Assertion,
	terminationMeasures []TerminationMeasure,
	backendAnnotations []*util.BackendAnnotation,
	body *MethodBody,
	info reporting.ParserInfo,
) *Method {
	return &Method{sourceLazy:new(sourceSelectedNodeLazy),Receiver: receiver, Name: name, Args: args, Results: results, Pres: pres, Posts: posts, TerminationMeasures: terminationMeasures, BackendAnnotations: backendAnnotations, Body: body, Info: info}
}


// PureMethod mirrors `case class PureMethod(receiver: Parameter.In, name: MethodProxy, args: Vector[Parameter.In], results: Vector[Parameter.Out], pres: Vector[Assertion], posts: Vector[Assertion], terminationMeasures: Vector[TerminationMeasure], backendAnnotations: Vector[BackendAnnotation], body: Option[Expr], isOpaque: Boolean)(val info) extends Member with MethodMember`.
type PureMethod struct {
	memberMarker
	methodMemberMarker
	Receiver *ParameterIn
	Name *MethodProxy
	Args []*ParameterIn
	Results []*ParameterOut
	Pres []Assertion
	Posts []Assertion
	TerminationMeasures []TerminationMeasure
	BackendAnnotations []*util.BackendAnnotation
	Body ExprOpt
	IsOpaque bool
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourcePureMember *sourcePureMemberOwner
}

func (x *PureMethod) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PureMethod) GetName() *MethodProxy { return x.Name }
func (x *PureMethod) GetReceiver() *ParameterIn { return x.Receiver }
func (x *PureMethod) GetArgs() []*ParameterIn { return x.Args }
func (x *PureMethod) GetResults() []*ParameterOut { return x.Results }
func (x *PureMethod) GetPres() []Assertion { return x.Pres }
func (x *PureMethod) GetPosts() []Assertion { return x.Posts }
func (x *PureMethod) GetTerminationMeasures() []TerminationMeasure { return x.TerminationMeasures }
func (x *PureMethod) GetBackendAnnotations() []*util.BackendAnnotation { return x.BackendAnnotations }
func (x *PureMethod) String() string { return formatted(x) }

func NewPureMethod(
	receiver *ParameterIn,
	name *MethodProxy,
	args []*ParameterIn,
	results []*ParameterOut,
	pres []Assertion,
	posts []Assertion,
	terminationMeasures []TerminationMeasure,
	backendAnnotations []*util.BackendAnnotation,
	body ExprOpt,
	isOpaque bool,
	info reporting.ParserInfo,
) *PureMethod {
	if !(len(results) <= 1) {
		panic("require failed: results.size <= 1")
	}
	return &PureMethod{sourceLazy:new(sourceSelectedNodeLazy),Receiver: receiver, Name: name, Args: args, Results: results, Pres: pres, Posts: posts, TerminationMeasures: terminationMeasures, BackendAnnotations: backendAnnotations, Body: body, IsOpaque: isOpaque, Info: info}
}


// BuiltInMethod mirrors `case class BuiltInMethod(receiverT: Type, tag: BuiltInMethodTag, name: MethodProxy, argsT: Vector[Type])(val info) extends BuiltInMember with MethodLikeMember`.
type BuiltInMethod struct {
	builtInMemberMarker
	methodLikeMemberMarker
	ReceiverT Type
	Tag base.BuiltInMethodTag
	Name *MethodProxy
	ArgsT []Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *BuiltInMethod) GetInfo() reporting.ParserInfo { return x.Info }
func (x *BuiltInMethod) GetTag() base.BuiltInMemberTag { return x.Tag }
func (x *BuiltInMethod) GetProxy() Proxy { return x.Name }
func (x *BuiltInMethod) GetArgsT() []Type { return x.ArgsT }
func (x *BuiltInMethod) GetName() *MethodProxy { return x.Name }
func (x *BuiltInMethod) String() string { return formatted(x) }
func (*BuiltInMethod) isMember() {}
func (*BuiltInMethod) isNode() {}

func NewBuiltInMethod(receiverT Type, tag base.BuiltInMethodTag, name *MethodProxy, argsT []Type, info reporting.ParserInfo) *BuiltInMethod {
	if !(receiverT.GetAddressability() == theory.Exclusive) {
		panic("require failed: receiverT.addressability == Addressability.Exclusive")
	}
	if !(allExclusive(argsT)) {
		panic("require failed: argsT.forall(_.addressability == Addressability.Exclusive)")
	}
	return &BuiltInMethod{sourceLazy:new(sourceSelectedNodeLazy),ReceiverT: receiverT, Tag: tag, Name: name, ArgsT: argsT, Info: info}
}


// MethodSubtypeProof mirrors `case class MethodSubtypeProof(subProxy: MethodProxy, superT: InterfaceT, superProxy: MethodProxy, receiver: Parameter.In, args: Vector[Parameter.In], results: Vector[Parameter.Out], body: Option[Block])(val info) extends Member`.
type MethodSubtypeProof struct {
	memberMarker
	SubProxy *MethodProxy
	SuperT *InterfaceT
	SuperProxy *MethodProxy
	Receiver *ParameterIn
	Args []*ParameterIn
	Results []*ParameterOut
	Body *Block
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MethodSubtypeProof) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MethodSubtypeProof) String() string { return formatted(x) }

func NewMethodSubtypeProof(
	subProxy *MethodProxy,
	superT *InterfaceT,
	superProxy *MethodProxy,
	receiver *ParameterIn,
	args []*ParameterIn,
	results []*ParameterOut,
	body *Block,
	info reporting.ParserInfo,
) *MethodSubtypeProof {
	return &MethodSubtypeProof{sourceLazy:new(sourceSelectedNodeLazy),SubProxy: subProxy, SuperT: superT, SuperProxy: superProxy, Receiver: receiver, Args: args, Results: results, Body: body, Info: info}
}


// PureMethodSubtypeProof mirrors `case class PureMethodSubtypeProof(subProxy: MethodProxy, superT: InterfaceT, superProxy: MethodProxy, receiver: Parameter.In, args: Vector[Parameter.In], results: Vector[Parameter.Out], body: Option[Expr])(val info) extends Member`.
type PureMethodSubtypeProof struct {
	memberMarker
	SubProxy *MethodProxy
	SuperT *InterfaceT
	SuperProxy *MethodProxy
	Receiver *ParameterIn
	Args []*ParameterIn
	Results []*ParameterOut
	Body ExprOpt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PureMethodSubtypeProof) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PureMethodSubtypeProof) String() string { return formatted(x) }

func NewPureMethodSubtypeProof(
	subProxy *MethodProxy,
	superT *InterfaceT,
	superProxy *MethodProxy,
	receiver *ParameterIn,
	args []*ParameterIn,
	results []*ParameterOut,
	body ExprOpt,
	info reporting.ParserInfo,
) *PureMethodSubtypeProof {
	if !(len(results) <= 1) {
		panic("require failed: results.size <= 1")
	}
	return &PureMethodSubtypeProof{sourceLazy:new(sourceSelectedNodeLazy),SubProxy: subProxy, SuperT: superT, SuperProxy: superProxy, Receiver: receiver, Args: args, Results: results, Body: body, Info: info}
}


// Function mirrors `case class Function(name: FunctionProxy, args: Vector[Parameter.In], results: Vector[Parameter.Out], pres: Vector[Assertion], posts: Vector[Assertion], terminationMeasures: Vector[TerminationMeasure], backendAnnotations: Vector[BackendAnnotation], body: Option[MethodBody])(val info) extends Member with FunctionMember`.
type Function struct {
	memberMarker
	functionMemberMarker
	Name *FunctionProxy
	Args []*ParameterIn
	Results []*ParameterOut
	Pres []Assertion
	Posts []Assertion
	TerminationMeasures []TerminationMeasure
	BackendAnnotations []*util.BackendAnnotation
	Body *MethodBody
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceImpureMember *sourceImpureMemberOwner
}

func (x *Function) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Function) GetName() *FunctionProxy { return x.Name }
func (x *Function) GetArgs() []*ParameterIn { return x.Args }
func (x *Function) GetResults() []*ParameterOut { return x.Results }
func (x *Function) GetPres() []Assertion { return x.Pres }
func (x *Function) GetPosts() []Assertion { return x.Posts }
func (x *Function) GetTerminationMeasures() []TerminationMeasure { return x.TerminationMeasures }
func (x *Function) GetBackendAnnotations() []*util.BackendAnnotation { return x.BackendAnnotations }
func (x *Function) String() string { return formatted(x) }

func NewFunction(
	name *FunctionProxy,
	args []*ParameterIn,
	results []*ParameterOut,
	pres []Assertion,
	posts []Assertion,
	terminationMeasures []TerminationMeasure,
	backendAnnotations []*util.BackendAnnotation,
	body *MethodBody,
	info reporting.ParserInfo,
) *Function {
	return &Function{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Args: args, Results: results, Pres: pres, Posts: posts, TerminationMeasures: terminationMeasures, BackendAnnotations: backendAnnotations, Body: body, Info: info}
}


// PureFunction mirrors `case class PureFunction(name: FunctionProxy, args: Vector[Parameter.In], results: Vector[Parameter.Out], pres: Vector[Assertion], posts: Vector[Assertion], terminationMeasures: Vector[TerminationMeasure], backendAnnotations: Vector[BackendAnnotation], body: Option[Expr], isOpaque: Boolean)(val info) extends Member with FunctionMember`.
type PureFunction struct {
	memberMarker
	functionMemberMarker
	Name *FunctionProxy
	Args []*ParameterIn
	Results []*ParameterOut
	Pres []Assertion
	Posts []Assertion
	TerminationMeasures []TerminationMeasure
	BackendAnnotations []*util.BackendAnnotation
	Body ExprOpt
	IsOpaque bool
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourcePureMember *sourcePureMemberOwner
}

func (x *PureFunction) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PureFunction) GetName() *FunctionProxy { return x.Name }
func (x *PureFunction) GetArgs() []*ParameterIn { return x.Args }
func (x *PureFunction) GetResults() []*ParameterOut { return x.Results }
func (x *PureFunction) GetPres() []Assertion { return x.Pres }
func (x *PureFunction) GetPosts() []Assertion { return x.Posts }
func (x *PureFunction) GetTerminationMeasures() []TerminationMeasure { return x.TerminationMeasures }
func (x *PureFunction) GetBackendAnnotations() []*util.BackendAnnotation { return x.BackendAnnotations }
func (x *PureFunction) String() string { return formatted(x) }

func NewPureFunction(
	name *FunctionProxy,
	args []*ParameterIn,
	results []*ParameterOut,
	pres []Assertion,
	posts []Assertion,
	terminationMeasures []TerminationMeasure,
	backendAnnotations []*util.BackendAnnotation,
	body ExprOpt,
	isOpaque bool,
	info reporting.ParserInfo,
) *PureFunction {
	if !(len(results) <= 1) {
		panic("require failed: results.size <= 1")
	}
	return &PureFunction{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Args: args, Results: results, Pres: pres, Posts: posts, TerminationMeasures: terminationMeasures, BackendAnnotations: backendAnnotations, Body: body, IsOpaque: isOpaque, Info: info}
}


// BuiltInFunction mirrors `case class BuiltInFunction(tag: BuiltInFunctionTag, name: FunctionProxy, argsT: Vector[Type])(val info) extends BuiltInMember with FunctionLikeMember`.
type BuiltInFunction struct {
	builtInMemberMarker
	functionLikeMemberMarker
	Tag base.BuiltInFunctionTag
	Name *FunctionProxy
	ArgsT []Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *BuiltInFunction) GetInfo() reporting.ParserInfo { return x.Info }
func (x *BuiltInFunction) GetTag() base.BuiltInMemberTag { return x.Tag }
func (x *BuiltInFunction) GetProxy() Proxy { return x.Name }
func (x *BuiltInFunction) GetArgsT() []Type { return x.ArgsT }
func (x *BuiltInFunction) GetName() *FunctionProxy { return x.Name }
func (x *BuiltInFunction) String() string { return formatted(x) }
func (*BuiltInFunction) isMember() {}
func (*BuiltInFunction) isNode() {}

func NewBuiltInFunction(tag base.BuiltInFunctionTag, name *FunctionProxy, argsT []Type, info reporting.ParserInfo) *BuiltInFunction {
	if !(allExclusive(argsT)) {
		panic("require failed: argsT.forall(_.addressability == Addressability.Exclusive)")
	}
	return &BuiltInFunction{sourceLazy:new(sourceSelectedNodeLazy),Tag: tag, Name: name, ArgsT: argsT, Info: info}
}


// FPredicate mirrors `case class FPredicate(name: FPredicateProxy, args: Vector[Parameter.In], body: Option[Assertion])(val info) extends FPredicateLikeMember with PredicateMember`.
type FPredicate struct {
	fPredicateLikeMemberMarker
	predicateMemberMarker
	Name *FPredicateProxy
	Args []*ParameterIn
	Body AssertionOpt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourcePredicateMember *sourcePredicateMemberOwner
}

func (x *FPredicate) GetInfo() reporting.ParserInfo { return x.Info }
func (x *FPredicate) GetPredicateProxy() PredicateProxy { return x.Name }
func (x *FPredicate) GetName() *FPredicateProxy { return x.Name }
func (x *FPredicate) String() string { return formatted(x) }
func (*FPredicate) isMember() {}
func (*FPredicate) isNode() {}

func NewFPredicate(name *FPredicateProxy, args []*ParameterIn, body AssertionOpt, info reporting.ParserInfo) *FPredicate {
	return &FPredicate{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Args: args, Body: body, Info: info}
}


// BuiltInFPredicate mirrors `case class BuiltInFPredicate(tag: BuiltInFPredicateTag, name: FPredicateProxy, argsT: Vector[Type])(val info) extends BuiltInMember with FPredicateLikeMember`.
type BuiltInFPredicate struct {
	builtInMemberMarker
	fPredicateLikeMemberMarker
	Tag base.BuiltInFPredicateTag
	Name *FPredicateProxy
	ArgsT []Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *BuiltInFPredicate) GetInfo() reporting.ParserInfo { return x.Info }
func (x *BuiltInFPredicate) GetTag() base.BuiltInMemberTag { return x.Tag }
func (x *BuiltInFPredicate) GetProxy() Proxy { return x.Name }
func (x *BuiltInFPredicate) GetArgsT() []Type { return x.ArgsT }
func (x *BuiltInFPredicate) GetName() *FPredicateProxy { return x.Name }
func (x *BuiltInFPredicate) String() string { return formatted(x) }
func (*BuiltInFPredicate) isMember() {}
func (*BuiltInFPredicate) isNode() {}

func NewBuiltInFPredicate(tag base.BuiltInFPredicateTag, name *FPredicateProxy, argsT []Type, info reporting.ParserInfo) *BuiltInFPredicate {
	if !(allExclusive(argsT)) {
		panic("require failed: argsT.forall(_.addressability == Addressability.Exclusive)")
	}
	return &BuiltInFPredicate{sourceLazy:new(sourceSelectedNodeLazy),Tag: tag, Name: name, ArgsT: argsT, Info: info}
}


// MPredicate mirrors `case class MPredicate(receiver: Parameter.In, name: MPredicateProxy, args: Vector[Parameter.In], body: Option[Assertion])(val info) extends MPredicateLikeMember with PredicateMember`.
type MPredicate struct {
	mPredicateLikeMemberMarker
	predicateMemberMarker
	Receiver *ParameterIn
	Name *MPredicateProxy
	Args []*ParameterIn
	Body AssertionOpt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourcePredicateMember *sourcePredicateMemberOwner
}

func (x *MPredicate) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MPredicate) GetPredicateProxy() PredicateProxy { return x.Name }
func (x *MPredicate) GetName() *MPredicateProxy { return x.Name }
func (x *MPredicate) String() string { return formatted(x) }
func (*MPredicate) isMember() {}
func (*MPredicate) isNode() {}

func NewMPredicate(
	receiver *ParameterIn,
	name *MPredicateProxy,
	args []*ParameterIn,
	body AssertionOpt,
	info reporting.ParserInfo,
) *MPredicate {
	return &MPredicate{sourceLazy:new(sourceSelectedNodeLazy),Receiver: receiver, Name: name, Args: args, Body: body, Info: info}
}


// BuiltInMPredicate mirrors `case class BuiltInMPredicate(receiverT: Type, tag: BuiltInMPredicateTag, name: MPredicateProxy, argsT: Vector[Type])(val info) extends BuiltInMember with MPredicateLikeMember`.
type BuiltInMPredicate struct {
	builtInMemberMarker
	mPredicateLikeMemberMarker
	ReceiverT Type
	Tag base.BuiltInMPredicateTag
	Name *MPredicateProxy
	ArgsT []Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *BuiltInMPredicate) GetInfo() reporting.ParserInfo { return x.Info }
func (x *BuiltInMPredicate) GetTag() base.BuiltInMemberTag { return x.Tag }
func (x *BuiltInMPredicate) GetProxy() Proxy { return x.Name }
func (x *BuiltInMPredicate) GetArgsT() []Type { return x.ArgsT }
func (x *BuiltInMPredicate) GetName() *MPredicateProxy { return x.Name }
func (x *BuiltInMPredicate) String() string { return formatted(x) }
func (*BuiltInMPredicate) isMember() {}
func (*BuiltInMPredicate) isNode() {}

func NewBuiltInMPredicate(receiverT Type, tag base.BuiltInMPredicateTag, name *MPredicateProxy, argsT []Type, info reporting.ParserInfo) *BuiltInMPredicate {
	if !(receiverT.GetAddressability() == theory.Exclusive) {
		panic("require failed: receiverT.addressability == Addressability.Exclusive")
	}
	if !(allExclusive(argsT)) {
		panic("require failed: argsT.forall(_.addressability == Addressability.Exclusive)")
	}
	return &BuiltInMPredicate{sourceLazy:new(sourceSelectedNodeLazy),ReceiverT: receiverT, Tag: tag, Name: name, ArgsT: argsT, Info: info}
}


// DomainDefinition mirrors `case class DomainDefinition(name: String, funcs: Vector[DomainFunc], axioms: Vector[DomainAxiom])(val info) extends Member`.
type DomainDefinition struct {
	memberMarker
    sourceDomain *sourceDomainDefinitionOwner
	Name string
	Funcs []*DomainFunc
	Axioms []*DomainAxiom
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *DomainDefinition) GetInfo() reporting.ParserInfo { return x.Info }
func (x *DomainDefinition) String() string { return formatted(x) }

func NewDomainDefinition(name string, funcs []*DomainFunc, axioms []*DomainAxiom, info reporting.ParserInfo) *DomainDefinition {
	return &DomainDefinition{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Funcs: funcs, Axioms: axioms, Info: info}
}


// DomainAxiom mirrors `case class DomainAxiom(expr: Expr)(val info) extends Node`.
type DomainAxiom struct {
	nodeMarker
	Expr Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *DomainAxiom) GetInfo() reporting.ParserInfo { return x.Info }
func (x *DomainAxiom) String() string { return formatted(x) }

func NewDomainAxiom(expr Expr, info reporting.ParserInfo) *DomainAxiom {
	return &DomainAxiom{sourceLazy:new(sourceSelectedNodeLazy),Expr: expr, Info: info}
}


// DomainFunc mirrors `case class DomainFunc(name: DomainFuncProxy, args: Vector[Parameter.In], results: Parameter.Out)(val info) extends Node`.
type DomainFunc struct {
	nodeMarker
    sourceDomainFunc *sourceDomainFuncOwner
	Name *DomainFuncProxy
	Args []*ParameterIn
	Results *ParameterOut
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *DomainFunc) GetInfo() reporting.ParserInfo { return x.Info }
func (x *DomainFunc) String() string { return formatted(x) }

func NewDomainFunc(name *DomainFuncProxy, args []*ParameterIn, results *ParameterOut, info reporting.ParserInfo) *DomainFunc {
	return &DomainFunc{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Args: args, Results: results, Info: info}
}


// AdtDefinition mirrors `case class AdtDefinition(name: String, clauses: Vector[AdtClause])(val info) extends Member`.
type AdtDefinition struct {
	memberMarker
    sourceClauses *sourceAdtDefinitionClauseOwner
	Name string
	Clauses []*AdtClause
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *AdtDefinition) GetInfo() reporting.ParserInfo { return x.Info }
func (x *AdtDefinition) String() string { return formatted(x) }

func NewAdtDefinition(name string, clauses []*AdtClause, info reporting.ParserInfo) *AdtDefinition {
	return &AdtDefinition{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Clauses: clauses, Info: info}
}


// AdtClause mirrors `case class AdtClause(name: AdtClauseProxy, args: Vector[Field])(val info) extends Node`.
type AdtClause struct {
	nodeMarker
    sourceArgs *sourceAdtDefinitionArgsOwner
	Name *AdtClauseProxy
	Args []*Field
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *AdtClause) GetInfo() reporting.ParserInfo { return x.Info }
func (x *AdtClause) String() string { return formatted(x) }

func NewAdtClause(name *AdtClauseProxy, args []*Field, info reporting.ParserInfo) *AdtClause {
	return &AdtClause{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Args: args, Info: info}
}


// MethodBody mirrors `case class MethodBody(decls: Vector[BlockDeclaration], seqn: MethodBodySeqn, postprocessing: Vector[Stmt])(val info) extends Stmt`.
type MethodBody struct {
	stmtMarker
	Decls []BlockDeclaration
	Seqn *MethodBodySeqn
	Postprocessing []Stmt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceWriterDecls *sourceWriterNodeVectorOwner[BlockDeclaration]
    sourceWriterPost *sourceWriterNodeVectorOwner[Stmt]
    sourceWriterSeqn *MethodBodySeqn
}

func (x *MethodBody) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MethodBody) String() string { return formatted(x) }

func NewMethodBody(decls []BlockDeclaration, seqn *MethodBodySeqn, postprocessing []Stmt, info reporting.ParserInfo) *MethodBody {
	return &MethodBody{sourceLazy:new(sourceSelectedNodeLazy),Decls: decls, Seqn: seqn, Postprocessing: postprocessing, Info: info}
}


// MethodBodySeqn mirrors `case class MethodBodySeqn(stmts: Vector[Stmt])(val info) extends Stmt`.
type MethodBodySeqn struct {
	stmtMarker
	Stmts []Stmt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceWriterStmts *sourceWriterNodeVectorOwner[Stmt]
}

func (x *MethodBodySeqn) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MethodBodySeqn) String() string { return formatted(x) }

func NewMethodBodySeqn(stmts []Stmt, info reporting.ParserInfo) *MethodBodySeqn {
	return &MethodBodySeqn{sourceLazy:new(sourceSelectedNodeLazy),Stmts: stmts, Info: info}
}


// Block mirrors `case class Block(decls: Vector[BlockDeclaration], stmts: Vector[Stmt])(val info) extends Stmt`.
type Block struct {
	stmtMarker
	Decls []BlockDeclaration
	Stmts []Stmt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceWriterDecls *sourceWriterNodeVectorOwner[BlockDeclaration]
    sourceWriterStmts *sourceWriterNodeVectorOwner[Stmt]
}

func (x *Block) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Block) String() string { return formatted(x) }

func NewBlock(decls []BlockDeclaration, stmts []Stmt, info reporting.ParserInfo) *Block {
	return &Block{sourceLazy:new(sourceSelectedNodeLazy),Decls: decls, Stmts: stmts, Info: info}
}

// ToMethodBody mirrors `def toMethodBody: MethodBody = MethodBody(decls, MethodBodySeqn(stmts)(info))(info)`.
func (x *Block) ToMethodBody() *MethodBody {
    if x.sourceWriterDecls!=nil||x.sourceWriterStmts!=nil{
        decls,known:=sourceWriterNodeVector(x.sourceWriterDecls,x,x.Decls);if !known{panic(sourceDesugarResultVectorUnavailable{})}
        stmts,known:=sourceWriterNodeVector(x.sourceWriterStmts,x,x.Stmts);if !known{panic(sourceDesugarResultVectorUnavailable{})}
        seqn:=NewSourceWriterMethodBodySeqn(stmts,x.Info)
        post:=NewSourceDesugarResultVectorFromMappedResult[Stmt](nil)
        return NewSourceWriterMethodBody(decls,seqn,post,x.Info)
    }
	return NewMethodBody(x.Decls, NewMethodBodySeqn(x.Stmts, x.Info), []Stmt{}, x.Info)
}

// Seqn mirrors `case class Seqn(stmts: Vector[Stmt])(val info) extends Stmt`.
type Seqn struct {
	stmtMarker
	Stmts []Stmt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceWriterStmts *sourceWriterNodeVectorOwner[Stmt]
}

func (x *Seqn) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Seqn) String() string { return formatted(x) }

func NewSeqn(stmts []Stmt, info reporting.ParserInfo) *Seqn {
	return &Seqn{sourceLazy:new(sourceSelectedNodeLazy),Stmts: stmts, Info: info}
}


// Label mirrors `case class Label(id: LabelProxy)(val info) extends Stmt`.
type Label struct {
	stmtMarker
	Id *LabelProxy
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Label) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Label) String() string { return formatted(x) }

func NewLabel(id *LabelProxy, info reporting.ParserInfo) *Label {
	return &Label{sourceLazy:new(sourceSelectedNodeLazy),Id: id, Info: info}
}


// Continue mirrors `case class Continue(label: Option[String], escLabel: String)(val info) extends Stmt`.
type Continue struct {
	stmtMarker
	Label *string
	EscLabel string
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Continue) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Continue) String() string { return formatted(x) }

func NewContinue(label *string, escLabel string, info reporting.ParserInfo) *Continue {
	return &Continue{sourceLazy:new(sourceSelectedNodeLazy),Label: label, EscLabel: escLabel, Info: info}
}


// Break mirrors `case class Break(label: Option[String], escLabel: String)(val info) extends Stmt`.
type Break struct {
	stmtMarker
	Label *string
	EscLabel string
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Break) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Break) String() string { return formatted(x) }

func NewBreak(label *string, escLabel string, info reporting.ParserInfo) *Break {
	return &Break{sourceLazy:new(sourceSelectedNodeLazy),Label: label, EscLabel: escLabel, Info: info}
}


// If mirrors `case class If(cond: Expr, thn: Stmt, els: Stmt)(val info) extends Stmt`.
type If struct {
	stmtMarker
	Cond Expr
	Thn Stmt
	Els Stmt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *If) GetInfo() reporting.ParserInfo { return x.Info }
func (x *If) String() string { return formatted(x) }

func NewIf(cond Expr, thn Stmt, els Stmt, info reporting.ParserInfo) *If {
	return &If{sourceLazy:new(sourceSelectedNodeLazy),Cond: cond, Thn: thn, Els: els, Info: info}
}


// While mirrors `case class While(cond: Expr, invs: Vector[Assertion], terminationMeasure: Option[TerminationMeasure], body: Stmt)(val info) extends Stmt`.
type While struct {
	stmtMarker
	Cond Expr
	Invs []Assertion
	TerminationMeasure TerminationMeasureOpt
	Body Stmt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *While) GetInfo() reporting.ParserInfo { return x.Info }
func (x *While) String() string { return formatted(x) }

func NewWhile(cond Expr, invs []Assertion, terminationMeasure TerminationMeasureOpt, body Stmt, info reporting.ParserInfo) *While {
	return &While{sourceLazy:new(sourceSelectedNodeLazy),Cond: cond, Invs: invs, TerminationMeasure: terminationMeasure, Body: body, Info: info}
}


// Initialization mirrors `case class Initialization(left: AssignableVar)(val info) extends Stmt`.
type Initialization struct {
	stmtMarker
	Left AssignableVar
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Initialization) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Initialization) String() string { return formatted(x) }

func NewInitialization(left AssignableVar, info reporting.ParserInfo) *Initialization {
	return &Initialization{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Info: info}
}


// SingleAss mirrors `case class SingleAss(left: Assignee, right: Expr)(val info) extends Assignment`.
type SingleAss struct {
	assignmentMarker
	Left Assignee
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *SingleAss) GetInfo() reporting.ParserInfo { return x.Info }
func (x *SingleAss) String() string { return formatted(x) }

func NewSingleAss(left Assignee, right Expr, info reporting.ParserInfo) *SingleAss {
	return &SingleAss{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info}
}


// MakeSlice mirrors `case class MakeSlice(target: LocalVar, typeParam: SliceT, lenArg: Expr, capArg: Option[Expr])(val info) extends MakeStmt`.
type MakeSlice struct {
	makeStmtMarker
	Target *LocalVar
	TypeParam *SliceT
	LenArg Expr
	CapArg ExprOpt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MakeSlice) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MakeSlice) GetTarget() *LocalVar { return x.Target }
func (x *MakeSlice) GetTypeParam() Type { return x.TypeParam }
func (x *MakeSlice) String() string { return formatted(x) }

func NewMakeSlice(target *LocalVar, typeParam *SliceT, lenArg Expr, capArg ExprOpt, info reporting.ParserInfo) *MakeSlice {
	return &MakeSlice{sourceLazy:new(sourceSelectedNodeLazy),Target: target, TypeParam: typeParam, LenArg: lenArg, CapArg: capArg, Info: info}
}


// MakeChannel mirrors `case class MakeChannel(target: LocalVar, typeParam: ChannelT, bufferSizeArg: Option[Expr], isChannel: MPredicateProxy, bufferSize: MethodProxy)(val info) extends MakeStmt`.
type MakeChannel struct {
	makeStmtMarker
	Target *LocalVar
	TypeParam *ChannelT
	BufferSizeArg ExprOpt
	IsChannel *MPredicateProxy
	BufferSize *MethodProxy
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MakeChannel) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MakeChannel) GetTarget() *LocalVar { return x.Target }
func (x *MakeChannel) GetTypeParam() Type { return x.TypeParam }
func (x *MakeChannel) String() string { return formatted(x) }

func NewMakeChannel(
	target *LocalVar,
	typeParam *ChannelT,
	bufferSizeArg ExprOpt,
	isChannel *MPredicateProxy,
	bufferSize *MethodProxy,
	info reporting.ParserInfo,
) *MakeChannel {
	return &MakeChannel{sourceLazy:new(sourceSelectedNodeLazy),Target: target, TypeParam: typeParam, BufferSizeArg: bufferSizeArg, IsChannel: isChannel, BufferSize: bufferSize, Info: info}
}


// MakeMap mirrors `case class MakeMap(target: LocalVar, typeParam: MapT, initialSpaceArg: Option[Expr])(val info) extends MakeStmt`.
type MakeMap struct {
	makeStmtMarker
	Target *LocalVar
	TypeParam *MapT
	InitialSpaceArg ExprOpt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MakeMap) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MakeMap) GetTarget() *LocalVar { return x.Target }
func (x *MakeMap) GetTypeParam() Type { return x.TypeParam }
func (x *MakeMap) String() string { return formatted(x) }

func NewMakeMap(target *LocalVar, typeParam *MapT, initialSpaceArg ExprOpt, info reporting.ParserInfo) *MakeMap {
	return &MakeMap{sourceLazy:new(sourceSelectedNodeLazy),Target: target, TypeParam: typeParam, InitialSpaceArg: initialSpaceArg, Info: info}
}


// New mirrors `case class New(target: LocalVar, expr: Expr)(val info) extends Stmt`.
type New struct {
	stmtMarker
	Target *LocalVar
	Expr Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *New) GetInfo() reporting.ParserInfo { return x.Info }
func (x *New) String() string { return formatted(x) }

func NewNew(target *LocalVar, expr Expr, info reporting.ParserInfo) *New {
	return &New{sourceLazy:new(sourceSelectedNodeLazy),Target: target, Expr: expr, Info: info}
}


// SafeTypeAssertion mirrors `case class SafeTypeAssertion(resTarget: LocalVar, successTarget: LocalVar, expr: Expr, typ: Type)(val info) extends Stmt`.
type SafeTypeAssertion struct {
	stmtMarker
	ResTarget *LocalVar
	SuccessTarget *LocalVar
	Expr Expr
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *SafeTypeAssertion) GetInfo() reporting.ParserInfo { return x.Info }
func (x *SafeTypeAssertion) GetTyp() Type { return x.Typ }
func (x *SafeTypeAssertion) String() string { return formatted(x) }

func NewSafeTypeAssertion(resTarget *LocalVar, successTarget *LocalVar, expr Expr, typ Type, info reporting.ParserInfo) *SafeTypeAssertion {
	return &SafeTypeAssertion{sourceLazy:new(sourceSelectedNodeLazy),ResTarget: resTarget, SuccessTarget: successTarget, Expr: expr, Typ: typ, Info: info}
}


// FunctionCall mirrors `case class FunctionCall(targets: Vector[LocalVar], func: FunctionProxy, args: Vector[Expr])(val info) extends Stmt with Deferrable`.
type FunctionCall struct {
	stmtMarker
	deferrableMarker
	Targets []*LocalVar
	Func *FunctionProxy
	Args []Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *FunctionCall) GetInfo() reporting.ParserInfo { return x.Info }
func (x *FunctionCall) String() string { return formatted(x) }

func NewFunctionCall(targets []*LocalVar, func_ *FunctionProxy, args []Expr, info reporting.ParserInfo) *FunctionCall {
	return &FunctionCall{sourceLazy:new(sourceSelectedNodeLazy),Targets: targets, Func: func_, Args: args, Info: info}
}


// MethodCall mirrors `case class MethodCall(targets: Vector[LocalVar], recv: Expr, meth: MethodProxy, args: Vector[Expr])(val info) extends Stmt with Deferrable`.
type MethodCall struct {
	stmtMarker
	deferrableMarker
	Targets []*LocalVar
	Recv Expr
	Meth *MethodProxy
	Args []Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceCallTargets *sourceWriterNodeVectorOwner[*LocalVar]
    sourceCallArgs *sourceWriterNodeVectorOwner[Expr]
}

func (x *MethodCall) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MethodCall) String() string { return formatted(x) }

func NewMethodCall(targets []*LocalVar, recv Expr, meth *MethodProxy, args []Expr, info reporting.ParserInfo) *MethodCall {
	return &MethodCall{sourceLazy:new(sourceSelectedNodeLazy),Targets: targets, Recv: recv, Meth: meth, Args: args, Info: info}
}


// ClosureCall mirrors `case class ClosureCall(targets: Vector[LocalVar], closure: Expr, args: Vector[Expr], spec: ClosureSpec)(val info) extends Stmt with Deferrable`.
type ClosureCall struct {
	stmtMarker
	deferrableMarker
	Targets []*LocalVar
	Closure Expr
	Args []Expr
	Spec *ClosureSpec
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *ClosureCall) GetInfo() reporting.ParserInfo { return x.Info }
func (x *ClosureCall) String() string { return formatted(x) }

func NewClosureCall(targets []*LocalVar, closure Expr, args []Expr, spec *ClosureSpec, info reporting.ParserInfo) *ClosureCall {
	return &ClosureCall{sourceLazy:new(sourceSelectedNodeLazy),Targets: targets, Closure: closure, Args: args, Spec: spec, Info: info}
}


// GoFunctionCall mirrors `case class GoFunctionCall(func: FunctionProxy, args: Vector[Expr])(val info) extends Stmt`.
type GoFunctionCall struct {
	stmtMarker
	Func *FunctionProxy
	Args []Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *GoFunctionCall) GetInfo() reporting.ParserInfo { return x.Info }
func (x *GoFunctionCall) String() string { return formatted(x) }

func NewGoFunctionCall(func_ *FunctionProxy, args []Expr, info reporting.ParserInfo) *GoFunctionCall {
	return &GoFunctionCall{sourceLazy:new(sourceSelectedNodeLazy),Func: func_, Args: args, Info: info}
}


// GoMethodCall mirrors `case class GoMethodCall(recv: Expr, meth: MethodProxy, args: Vector[Expr])(val info) extends Stmt`.
type GoMethodCall struct {
	stmtMarker
	Recv Expr
	Meth *MethodProxy
	Args []Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *GoMethodCall) GetInfo() reporting.ParserInfo { return x.Info }
func (x *GoMethodCall) String() string { return formatted(x) }

func NewGoMethodCall(recv Expr, meth *MethodProxy, args []Expr, info reporting.ParserInfo) *GoMethodCall {
	return &GoMethodCall{sourceLazy:new(sourceSelectedNodeLazy),Recv: recv, Meth: meth, Args: args, Info: info}
}


// GoClosureCall mirrors `case class GoClosureCall(closure: Expr, args: Vector[Expr], spec: ClosureSpec)(val info) extends Stmt`.
type GoClosureCall struct {
	stmtMarker
	Closure Expr
	Args []Expr
	Spec *ClosureSpec
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *GoClosureCall) GetInfo() reporting.ParserInfo { return x.Info }
func (x *GoClosureCall) String() string { return formatted(x) }

func NewGoClosureCall(closure Expr, args []Expr, spec *ClosureSpec, info reporting.ParserInfo) *GoClosureCall {
	return &GoClosureCall{sourceLazy:new(sourceSelectedNodeLazy),Closure: closure, Args: args, Spec: spec, Info: info}
}


// Defer mirrors `case class Defer(stmt: Deferrable)(val info) extends Stmt`.
type Defer struct {
	stmtMarker
	Stmt Deferrable
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Defer) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Defer) String() string { return formatted(x) }

func NewDefer(stmt Deferrable, info reporting.ParserInfo) *Defer {
	return &Defer{sourceLazy:new(sourceSelectedNodeLazy),Stmt: stmt, Info: info}
}


// Return mirrors `case class Return(val info) extends Stmt`.
type Return struct {
	stmtMarker
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Return) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Return) String() string { return formatted(x) }

func NewReturn(info reporting.ParserInfo) *Return {
	return &Return{sourceLazy:new(sourceSelectedNodeLazy),Info: info}
}


// Assert mirrors `case class Assert(ass: Assertion)(val info) extends Stmt`.
type Assert struct {
	stmtMarker
	Ass Assertion
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Assert) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Assert) String() string { return formatted(x) }

func NewAssert(ass Assertion, info reporting.ParserInfo) *Assert {
	return &Assert{sourceLazy:new(sourceSelectedNodeLazy),Ass: ass, Info: info}
}


// Refute mirrors `case class Refute(ass: Assertion)(val info) extends Stmt`.
type Refute struct {
	stmtMarker
	Ass Assertion
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Refute) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Refute) String() string { return formatted(x) }

func NewRefute(ass Assertion, info reporting.ParserInfo) *Refute {
	return &Refute{sourceLazy:new(sourceSelectedNodeLazy),Ass: ass, Info: info}
}


// Assume mirrors `case class Assume(ass: Assertion)(val info) extends Stmt`.
type Assume struct {
	stmtMarker
	Ass Assertion
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Assume) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Assume) String() string { return formatted(x) }

func NewAssume(ass Assertion, info reporting.ParserInfo) *Assume {
	return &Assume{sourceLazy:new(sourceSelectedNodeLazy),Ass: ass, Info: info}
}


// Inhale mirrors `case class Inhale(ass: Assertion)(val info) extends Stmt`.
type Inhale struct {
	stmtMarker
	Ass Assertion
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Inhale) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Inhale) String() string { return formatted(x) }

func NewInhale(ass Assertion, info reporting.ParserInfo) *Inhale {
	return &Inhale{sourceLazy:new(sourceSelectedNodeLazy),Ass: ass, Info: info}
}


// Exhale mirrors `case class Exhale(ass: Assertion)(val info) extends Stmt`.
type Exhale struct {
	stmtMarker
	Ass Assertion
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Exhale) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Exhale) String() string { return formatted(x) }

func NewExhale(ass Assertion, info reporting.ParserInfo) *Exhale {
	return &Exhale{sourceLazy:new(sourceSelectedNodeLazy),Ass: ass, Info: info}
}


// AssertByProof mirrors `case class AssertByProof(ass: Assertion, proof: Stmt)(val info) extends AssertBy`.
type AssertByProof struct {
	assertByMarker
	Ass Assertion
	Proof Stmt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *AssertByProof) GetInfo() reporting.ParserInfo { return x.Info }
func (x *AssertByProof) GetAss() Assertion { return x.Ass }
func (x *AssertByProof) GetProof() Stmt { return x.Proof }
func (x *AssertByProof) String() string { return formatted(x) }

func NewAssertByProof(ass Assertion, proof Stmt, info reporting.ParserInfo) *AssertByProof {
	return &AssertByProof{sourceLazy:new(sourceSelectedNodeLazy),Ass: ass, Proof: proof, Info: info}
}


// AssertByContra mirrors `case class AssertByContra(ass: Assertion, proof: Stmt)(val info) extends AssertBy`.
type AssertByContra struct {
	assertByMarker
	Ass Assertion
	Proof Stmt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *AssertByContra) GetInfo() reporting.ParserInfo { return x.Info }
func (x *AssertByContra) GetAss() Assertion { return x.Ass }
func (x *AssertByContra) GetProof() Stmt { return x.Proof }
func (x *AssertByContra) String() string { return formatted(x) }

func NewAssertByContra(ass Assertion, proof Stmt, info reporting.ParserInfo) *AssertByContra {
	return &AssertByContra{sourceLazy:new(sourceSelectedNodeLazy),Ass: ass, Proof: proof, Info: info}
}


// AssignSuchThat mirrors `case class AssignSuchThat(v: LocalVar, cond: Expr)(val info) extends Stmt`.
type AssignSuchThat struct {
	stmtMarker
	V *LocalVar
	Cond Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *AssignSuchThat) GetInfo() reporting.ParserInfo { return x.Info }
func (x *AssignSuchThat) String() string { return formatted(x) }

func NewAssignSuchThat(v *LocalVar, cond Expr, info reporting.ParserInfo) *AssignSuchThat {
	return &AssignSuchThat{sourceLazy:new(sourceSelectedNodeLazy),V: v, Cond: cond, Info: info}
}


// Fold mirrors `case class Fold(acc: Access)(val info) extends Stmt with Deferrable`.
type Fold struct {
	stmtMarker
	deferrableMarker
	Acc *Access
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    op *sourceInternalLazyCell[PredicateAccess]
}

func (x *Fold) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Fold) String() string { return formatted(x) }

func NewFold(acc *Access, info reporting.ParserInfo) *Fold {
	if !(isAccessiblePredicate(acc.E)) {
		panic("require failed: acc.e.isInstanceOf[Accessible.Predicate]")
	}
	return &Fold{sourceLazy:new(sourceSelectedNodeLazy),Acc: acc, Info: info, op: new(sourceInternalLazyCell[PredicateAccess])}
}

// Op mirrors `lazy val op: PredicateAccess = acc.e.asInstanceOf[Accessible.Predicate].op`.
func (x *Fold) Op() PredicateAccess {
    return x.op.get(&x.sourceLazy.monitor,func() PredicateAccess {return x.Acc.E.(*AccessiblePredicate).Op})
}

// Unfold mirrors `case class Unfold(acc: Access)(val info) extends Stmt with Deferrable`.
type Unfold struct {
	stmtMarker
	deferrableMarker
	Acc *Access
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    op *sourceInternalLazyCell[PredicateAccess]
}

func (x *Unfold) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Unfold) String() string { return formatted(x) }

func NewUnfold(acc *Access, info reporting.ParserInfo) *Unfold {
	if !(isAccessiblePredicate(acc.E)) {
		panic("require failed: acc.e.isInstanceOf[Accessible.Predicate]")
	}
	return &Unfold{sourceLazy:new(sourceSelectedNodeLazy),Acc: acc, Info: info, op: new(sourceInternalLazyCell[PredicateAccess])}
}

// Op mirrors `lazy val op: PredicateAccess = acc.e.asInstanceOf[Accessible.Predicate].op`.
func (x *Unfold) Op() PredicateAccess {
    return x.op.get(&x.sourceLazy.monitor,func() PredicateAccess {return x.Acc.E.(*AccessiblePredicate).Op})
}

// PackageWand mirrors `case class PackageWand(wand: MagicWand, block: Option[Stmt])(val info) extends Stmt`.
type PackageWand struct {
	stmtMarker
	Wand *MagicWand
	Block StmtOpt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PackageWand) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PackageWand) String() string { return formatted(x) }

func NewPackageWand(wand *MagicWand, block StmtOpt, info reporting.ParserInfo) *PackageWand {
	return &PackageWand{sourceLazy:new(sourceSelectedNodeLazy),Wand: wand, Block: block, Info: info}
}


// ApplyWand mirrors `case class ApplyWand(wand: MagicWand)(val info) extends Stmt`.
type ApplyWand struct {
	stmtMarker
	Wand *MagicWand
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *ApplyWand) GetInfo() reporting.ParserInfo { return x.Info }
func (x *ApplyWand) String() string { return formatted(x) }

func NewApplyWand(wand *MagicWand, info reporting.ParserInfo) *ApplyWand {
	return &ApplyWand{sourceLazy:new(sourceSelectedNodeLazy),Wand: wand, Info: info}
}


// Outline mirrors `case class Outline(name: String, pres: Vector[Assertion], posts: Vector[Assertion], terminationMeasures: Vector[TerminationMeasure], backendAnnotations: Vector[BackendAnnotation], body: Stmt, trusted: Boolean)(val info) extends Stmt`.
type Outline struct {
	stmtMarker
	Name string
	Pres []Assertion
	Posts []Assertion
	TerminationMeasures []TerminationMeasure
	BackendAnnotations []*util.BackendAnnotation
	Body Stmt
	Trusted bool
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceOutlineFields *sourceOutlineFieldsOwner
}

func (x *Outline) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Outline) String() string { return formatted(x) }

func NewOutline(
	name string,
	pres []Assertion,
	posts []Assertion,
	terminationMeasures []TerminationMeasure,
	backendAnnotations []*util.BackendAnnotation,
	body Stmt,
	trusted bool,
	info reporting.ParserInfo,
) *Outline {
	return &Outline{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Pres: pres, Posts: posts, TerminationMeasures: terminationMeasures, BackendAnnotations: backendAnnotations, Body: body, Trusted: trusted, Info: info}
}


// Critical mirrors `case class Critical(inv: Expr, invIsInv: Expr, openInvs: LocalVar, body: Stmt)(val info) extends Stmt`.
type Critical struct {
	stmtMarker
	Inv Expr
	InvIsInv Expr
	OpenInvs *LocalVar
	Body Stmt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Critical) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Critical) String() string { return formatted(x) }

func NewCritical(inv Expr, invIsInv Expr, openInvs *LocalVar, body Stmt, info reporting.ParserInfo) *Critical {
	return &Critical{sourceLazy:new(sourceSelectedNodeLazy),Inv: inv, InvIsInv: invIsInv, OpenInvs: openInvs, Body: body, Info: info}
}


// Send mirrors `case class Send(channel: Expr, expr: Expr, sendChannel: MPredicateProxy, sendGivenPerm: MethodProxy, sendGotPerm: MethodProxy)(val info) extends Stmt`.
type Send struct {
	stmtMarker
	Channel Expr
	Expr Expr
	SendChannel *MPredicateProxy
	SendGivenPerm *MethodProxy
	SendGotPerm *MethodProxy
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Send) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Send) String() string { return formatted(x) }

func NewSend(
	channel Expr,
	expr Expr,
	sendChannel *MPredicateProxy,
	sendGivenPerm *MethodProxy,
	sendGotPerm *MethodProxy,
	info reporting.ParserInfo,
) *Send {
	return &Send{sourceLazy:new(sourceSelectedNodeLazy),Channel: channel, Expr: expr, SendChannel: sendChannel, SendGivenPerm: sendGivenPerm, SendGotPerm: sendGotPerm, Info: info}
}


// SafeReceive mirrors `case class SafeReceive(resTarget: LocalVar, successTarget: LocalVar, channel: Expr, recvChannel: MPredicateProxy, recvGivenPerm: MethodProxy, recvGotPerm: MethodProxy, closed: MPredicateProxy)(val info) extends Stmt`.
type SafeReceive struct {
	stmtMarker
	ResTarget *LocalVar
	SuccessTarget *LocalVar
	Channel Expr
	RecvChannel *MPredicateProxy
	RecvGivenPerm *MethodProxy
	RecvGotPerm *MethodProxy
	Closed *MPredicateProxy
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *SafeReceive) GetInfo() reporting.ParserInfo { return x.Info }
func (x *SafeReceive) String() string { return formatted(x) }

func NewSafeReceive(
	resTarget *LocalVar,
	successTarget *LocalVar,
	channel Expr,
	recvChannel *MPredicateProxy,
	recvGivenPerm *MethodProxy,
	recvGotPerm *MethodProxy,
	closed *MPredicateProxy,
	info reporting.ParserInfo,
) *SafeReceive {
	return &SafeReceive{sourceLazy:new(sourceSelectedNodeLazy),ResTarget: resTarget, SuccessTarget: successTarget, Channel: channel, RecvChannel: recvChannel, RecvGivenPerm: recvGivenPerm, RecvGotPerm: recvGotPerm, Closed: closed, Info: info}
}


// SafeMapLookup mirrors `case class SafeMapLookup(resTarget: LocalVar, successTarget: LocalVar, mapLookup: IndexedExp)(val info) extends Stmt`.
type SafeMapLookup struct {
	stmtMarker
	ResTarget *LocalVar
	SuccessTarget *LocalVar
	MapLookup *IndexedExp
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *SafeMapLookup) GetInfo() reporting.ParserInfo { return x.Info }
func (x *SafeMapLookup) String() string { return formatted(x) }

func NewSafeMapLookup(resTarget *LocalVar, successTarget *LocalVar, mapLookup *IndexedExp, info reporting.ParserInfo) *SafeMapLookup {
	return &SafeMapLookup{sourceLazy:new(sourceSelectedNodeLazy),ResTarget: resTarget, SuccessTarget: successTarget, MapLookup: mapLookup, Info: info}
}


// PatternMatchExp mirrors `case class PatternMatchExp(exp: Expr, typ: Type, cases: Vector[PatternMatchCaseExp], default: Option[Expr])(val info) extends Expr`.
type PatternMatchExp struct {
	exprMarker
	Exp Expr
	Typ Type
	Cases []*PatternMatchCaseExp
	Default ExprOpt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PatternMatchExp) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PatternMatchExp) GetTyp() Type { return x.Typ }
func (x *PatternMatchExp) String() string { return formatted(x) }

func NewPatternMatchExp(exp Expr, typ Type, cases []*PatternMatchCaseExp, default_ ExprOpt, info reporting.ParserInfo) *PatternMatchExp {
	return &PatternMatchExp{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Typ: typ, Cases: cases, Default: default_, Info: info}
}


// PatternMatchCaseExp mirrors `case class PatternMatchCaseExp(mExp: MatchPattern, exp: Expr)(val info) extends Node`.
type PatternMatchCaseExp struct {
	nodeMarker
	MExp MatchPattern
	Exp Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PatternMatchCaseExp) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PatternMatchCaseExp) String() string { return formatted(x) }

func NewPatternMatchCaseExp(mExp MatchPattern, exp Expr, info reporting.ParserInfo) *PatternMatchCaseExp {
	return &PatternMatchCaseExp{sourceLazy:new(sourceSelectedNodeLazy),MExp: mExp, Exp: exp, Info: info}
}


// PatternMatchAss mirrors `case class PatternMatchAss(exp: Expr, cases: Vector[PatternMatchCaseAss], default: Option[Assertion])(val info) extends Assertion`.
type PatternMatchAss struct {
	assertionMarker
	Exp Expr
	Cases []*PatternMatchCaseAss
	Default AssertionOpt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PatternMatchAss) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PatternMatchAss) String() string { return formatted(x) }

func NewPatternMatchAss(exp Expr, cases []*PatternMatchCaseAss, default_ AssertionOpt, info reporting.ParserInfo) *PatternMatchAss {
	return &PatternMatchAss{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Cases: cases, Default: default_, Info: info}
}


// PatternMatchCaseAss mirrors `case class PatternMatchCaseAss(mExp: MatchPattern, ass: Assertion)(val info) extends Node`.
type PatternMatchCaseAss struct {
	nodeMarker
	MExp MatchPattern
	Ass Assertion
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PatternMatchCaseAss) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PatternMatchCaseAss) String() string { return formatted(x) }

func NewPatternMatchCaseAss(mExp MatchPattern, ass Assertion, info reporting.ParserInfo) *PatternMatchCaseAss {
	return &PatternMatchCaseAss{sourceLazy:new(sourceSelectedNodeLazy),MExp: mExp, Ass: ass, Info: info}
}


// PatternMatchStmt mirrors `case class PatternMatchStmt(exp: Expr, cases: Vector[PatternMatchCaseStmt], strict: Boolean)(val info) extends Stmt`.
type PatternMatchStmt struct {
	stmtMarker
	Exp Expr
	Cases []*PatternMatchCaseStmt
	Strict bool
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PatternMatchStmt) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PatternMatchStmt) String() string { return formatted(x) }

func NewPatternMatchStmt(exp Expr, cases []*PatternMatchCaseStmt, strict bool, info reporting.ParserInfo) *PatternMatchStmt {
	return &PatternMatchStmt{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Cases: cases, Strict: strict, Info: info}
}


// PatternMatchCaseStmt mirrors `case class PatternMatchCaseStmt(mExp: MatchPattern, body: Stmt)(val info) extends Node`.
type PatternMatchCaseStmt struct {
	nodeMarker
	MExp MatchPattern
	Body Stmt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PatternMatchCaseStmt) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PatternMatchCaseStmt) String() string { return formatted(x) }

func NewPatternMatchCaseStmt(mExp MatchPattern, body Stmt, info reporting.ParserInfo) *PatternMatchCaseStmt {
	return &PatternMatchCaseStmt{sourceLazy:new(sourceSelectedNodeLazy),MExp: mExp, Body: body, Info: info}
}


// MatchValue mirrors `case class MatchValue(exp: Expr)(val info) extends MatchPattern`.
type MatchValue struct {
	matchPatternMarker
	Exp Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MatchValue) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MatchValue) String() string { return formatted(x) }

func NewMatchValue(exp Expr, info reporting.ParserInfo) *MatchValue {
	return &MatchValue{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Info: info}
}


// MatchBindVar mirrors `case class MatchBindVar(name: String, typ: Type)(val info) extends MatchPattern`.
type MatchBindVar struct {
	matchPatternMarker
	Name string
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MatchBindVar) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MatchBindVar) GetTyp() Type { return x.Typ }
func (x *MatchBindVar) String() string { return formatted(x) }

func NewMatchBindVar(name string, typ Type, info reporting.ParserInfo) *MatchBindVar {
	return &MatchBindVar{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Typ: typ, Info: info}
}


// MatchAdt mirrors `case class MatchAdt(clause: AdtClauseT, expr: Vector[MatchPattern])(val info) extends MatchPattern`.
type MatchAdt struct {
	matchPatternMarker
	Clause *AdtClauseT
	Expr []MatchPattern
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MatchAdt) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MatchAdt) String() string { return formatted(x) }

func NewMatchAdt(clause *AdtClauseT, expr []MatchPattern, info reporting.ParserInfo) *MatchAdt {
	return &MatchAdt{sourceLazy:new(sourceSelectedNodeLazy),Clause: clause, Expr: expr, Info: info}
}


// MatchWildcard mirrors `case class MatchWildcard(val info) extends MatchPattern`.
type MatchWildcard struct {
	matchPatternMarker
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MatchWildcard) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MatchWildcard) String() string { return formatted(x) }

func NewMatchWildcard(info reporting.ParserInfo) *MatchWildcard {
	return &MatchWildcard{sourceLazy:new(sourceSelectedNodeLazy),Info: info}
}


// SepAnd mirrors `case class SepAnd(left: Assertion, right: Assertion)(val info) extends Assertion`.
type SepAnd struct {
	assertionMarker
	Left Assertion
	Right Assertion
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *SepAnd) GetInfo() reporting.ParserInfo { return x.Info }
func (x *SepAnd) String() string { return formatted(x) }

func NewSepAnd(left Assertion, right Assertion, info reporting.ParserInfo) *SepAnd {
	return &SepAnd{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info}
}


// ExprAssertion mirrors `case class ExprAssertion(exp: Expr)(val info) extends Assertion`.
type ExprAssertion struct {
	assertionMarker
	Exp Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *ExprAssertion) GetInfo() reporting.ParserInfo { return x.Info }
func (x *ExprAssertion) String() string { return formatted(x) }

func NewExprAssertion(exp Expr, info reporting.ParserInfo) *ExprAssertion {
	return &ExprAssertion{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Info: info}
}


// Implication mirrors `case class Implication(left: Expr, right: Assertion)(val info) extends Assertion`.
type Implication struct {
	assertionMarker
	Left Expr
	Right Assertion
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Implication) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Implication) String() string { return formatted(x) }

func NewImplication(left Expr, right Assertion, info reporting.ParserInfo) *Implication {
	return &Implication{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info}
}


// Access mirrors `case class Access(e: Accessible, p: Expr)(val info) extends Assertion`.
type Access struct {
	assertionMarker
	E Accessible
	P Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Access) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Access) String() string { return formatted(x) }

func NewAccess(e Accessible, p Expr, info reporting.ParserInfo) *Access {
	if !(isPermissionT(p.GetTyp())) {
		panic("require failed: expected an expression of permission type but got " + p.String() + ".typ")
	}
	return &Access{sourceLazy:new(sourceSelectedNodeLazy),E: e, P: p, Info: info}
}


// ItfMethodWildcardMeasure mirrors `case class ItfMethodWildcardMeasure(cond: Option[Expr])(val info) extends ItfMethodMeasure with WildcardMeasure`.
type ItfMethodWildcardMeasure struct {
    sourceMeasure *sourceTerminationMeasureOwner
	itfMethodMeasureMarker
	wildcardMeasureMarker
	Cond ExprOpt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *ItfMethodWildcardMeasure) GetInfo() reporting.ParserInfo { return x.Info }
func (x *ItfMethodWildcardMeasure) CondOpt() ExprOpt { return x.Cond }
func (x *ItfMethodWildcardMeasure) String() string { return formatted(x) }
func (*ItfMethodWildcardMeasure) isAssertion() {}
func (*ItfMethodWildcardMeasure) isNode() {}
func (*ItfMethodWildcardMeasure) isTerminationMeasure() {}

func NewItfMethodWildcardMeasure(cond ExprOpt, info reporting.ParserInfo) *ItfMethodWildcardMeasure {
	return &ItfMethodWildcardMeasure{sourceLazy:new(sourceSelectedNodeLazy),Cond: cond, Info: info}
}


// NonItfMethodWildcardMeasure mirrors `case class NonItfMethodWildcardMeasure(cond: Option[Expr])(val info) extends NonItfMethodMeasure with WildcardMeasure`.
type NonItfMethodWildcardMeasure struct {
    sourceMeasure *sourceTerminationMeasureOwner
	nonItfMethodMeasureMarker
	wildcardMeasureMarker
	Cond ExprOpt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *NonItfMethodWildcardMeasure) GetInfo() reporting.ParserInfo { return x.Info }
func (x *NonItfMethodWildcardMeasure) CondOpt() ExprOpt { return x.Cond }
func (x *NonItfMethodWildcardMeasure) String() string { return formatted(x) }
func (*NonItfMethodWildcardMeasure) isAssertion() {}
func (*NonItfMethodWildcardMeasure) isNode() {}
func (*NonItfMethodWildcardMeasure) isTerminationMeasure() {}

func NewNonItfMethodWildcardMeasure(cond ExprOpt, info reporting.ParserInfo) *NonItfMethodWildcardMeasure {
	return &NonItfMethodWildcardMeasure{sourceLazy:new(sourceSelectedNodeLazy),Cond: cond, Info: info}
}


// ItfTupleTerminationMeasure mirrors `case class ItfTupleTerminationMeasure(tuple: Vector[Node], cond: Option[Expr])(val info) extends ItfMethodMeasure with TupleTerminationMeasure`.
type ItfTupleTerminationMeasure struct {
    sourceMeasure *sourceTerminationMeasureOwner
	itfMethodMeasureMarker
	tupleTerminationMeasureMarker
	Tuple []Node
	Cond ExprOpt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *ItfTupleTerminationMeasure) GetInfo() reporting.ParserInfo { return x.Info }
func (x *ItfTupleTerminationMeasure) CondOpt() ExprOpt { return x.Cond }
func (x *ItfTupleTerminationMeasure) TupleExprs() []Node { return x.Tuple }
func (x *ItfTupleTerminationMeasure) String() string { return formatted(x) }
func (*ItfTupleTerminationMeasure) isAssertion() {}
func (*ItfTupleTerminationMeasure) isNode() {}
func (*ItfTupleTerminationMeasure) isTerminationMeasure() {}

func NewItfTupleTerminationMeasure(tuple []Node, cond ExprOpt, info reporting.ParserInfo) *ItfTupleTerminationMeasure {
	if !(allExprOrAccess(tuple)) {
		panic("require failed: Unexpected tuple " + mkString(tuple, "Vector(", ", ", ")", Node.String))
	}
	return &ItfTupleTerminationMeasure{sourceLazy:new(sourceSelectedNodeLazy),Tuple: tuple, Cond: cond, Info: info}
}


// NonItfTupleTerminationMeasure mirrors `case class NonItfTupleTerminationMeasure(tuple: Vector[Node], cond: Option[Expr])(val info) extends NonItfMethodMeasure with TupleTerminationMeasure`.
type NonItfTupleTerminationMeasure struct {
    sourceMeasure *sourceTerminationMeasureOwner
	nonItfMethodMeasureMarker
	tupleTerminationMeasureMarker
	Tuple []Node
	Cond ExprOpt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *NonItfTupleTerminationMeasure) GetInfo() reporting.ParserInfo { return x.Info }
func (x *NonItfTupleTerminationMeasure) CondOpt() ExprOpt { return x.Cond }
func (x *NonItfTupleTerminationMeasure) TupleExprs() []Node { return x.Tuple }
func (x *NonItfTupleTerminationMeasure) String() string { return formatted(x) }
func (*NonItfTupleTerminationMeasure) isAssertion() {}
func (*NonItfTupleTerminationMeasure) isNode() {}
func (*NonItfTupleTerminationMeasure) isTerminationMeasure() {}

func NewNonItfTupleTerminationMeasure(tuple []Node, cond ExprOpt, info reporting.ParserInfo) *NonItfTupleTerminationMeasure {
	if !(allExprOrAccess(tuple)) {
		panic("require failed: Unexpected tuple " + mkString(tuple, "Vector(", ", ", ")", Node.String))
	}
	return &NonItfTupleTerminationMeasure{sourceLazy:new(sourceSelectedNodeLazy),Tuple: tuple, Cond: cond, Info: info}
}


// FPredicateAccess mirrors `case class FPredicateAccess(pred: FPredicateProxy, args: Vector[Expr])(val info) extends PredicateAccess`.
type FPredicateAccess struct {
	predicateAccessMarker
    sourcePredicateArgs *sourceLiteralExprVectorOwner
	Pred *FPredicateProxy
	Args []Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *FPredicateAccess) GetInfo() reporting.ParserInfo { return x.Info }
func (x *FPredicateAccess) String() string { return formatted(x) }

func NewFPredicateAccess(pred *FPredicateProxy, args []Expr, info reporting.ParserInfo) *FPredicateAccess {
	return &FPredicateAccess{sourceLazy:new(sourceSelectedNodeLazy),Pred: pred, Args: args, Info: info}
}


// MPredicateAccess mirrors `case class MPredicateAccess(recv: Expr, pred: MPredicateProxy, args: Vector[Expr])(val info) extends PredicateAccess`.
type MPredicateAccess struct {
	predicateAccessMarker
    sourcePredicateArgs *sourceLiteralExprVectorOwner
	Recv Expr
	Pred *MPredicateProxy
	Args []Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MPredicateAccess) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MPredicateAccess) String() string { return formatted(x) }

func NewMPredicateAccess(recv Expr, pred *MPredicateProxy, args []Expr, info reporting.ParserInfo) *MPredicateAccess {
	return &MPredicateAccess{sourceLazy:new(sourceSelectedNodeLazy),Recv: recv, Pred: pred, Args: args, Info: info}
}


// MemoryPredicateAccess mirrors `case class MemoryPredicateAccess(arg: Expr)(val info) extends PredicateAccess`.
type MemoryPredicateAccess struct {
	predicateAccessMarker
	Arg Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MemoryPredicateAccess) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MemoryPredicateAccess) String() string { return formatted(x) }

func NewMemoryPredicateAccess(arg Expr, info reporting.ParserInfo) *MemoryPredicateAccess {
	return &MemoryPredicateAccess{sourceLazy:new(sourceSelectedNodeLazy),Arg: arg, Info: info}
}


// Unfolding mirrors `case class Unfolding(acc: Access, in: Expr)(val info) extends Expr`.
type Unfolding struct {
	exprMarker
	Acc *Access
	In Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    op *sourceInternalLazyCell[PredicateAccess]
}

func (x *Unfolding) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Unfolding) String() string { return formatted(x) }

func NewUnfolding(acc *Access, in Expr, info reporting.ParserInfo) *Unfolding {
	if !(isAccessiblePredicate(acc.E)) {
		panic("require failed: acc.e.isInstanceOf[Accessible.Predicate]")
	}
	if !(in.GetTyp().GetAddressability() == theory.Unfolding(in.GetTyp().GetAddressability())) {
		panic("require failed: typ.addressability == Addressability.unfolding(in.typ.addressability)")
	}
	return &Unfolding{sourceLazy:new(sourceSelectedNodeLazy),Acc: acc, In: in, Info: info, op: new(sourceInternalLazyCell[PredicateAccess])}
}

// Op mirrors `lazy val op: PredicateAccess = acc.e.asInstanceOf[Accessible.Predicate].op`.
func (x *Unfolding) Op() PredicateAccess {
    return x.op.get(&x.sourceLazy.monitor,func() PredicateAccess {return x.Acc.E.(*AccessiblePredicate).Op})
}
// GetTyp mirrors `override def typ: Type = in.typ`.
func (x *Unfolding) GetTyp() Type {
	return x.In.GetTyp()
}

// Asserting mirrors `case class Asserting(assertion: Assertion, in: Expr)(val info) extends Expr`.
type Asserting struct {
	exprMarker
	Assertion Assertion
	In Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Asserting) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Asserting) String() string { return formatted(x) }

func NewAsserting(assertion Assertion, in Expr, info reporting.ParserInfo) *Asserting {
	if !(in.GetTyp().GetAddressability() == theory.Asserting(in.GetTyp().GetAddressability())) {
		panic("require failed: typ.addressability == Addressability.asserting(in.typ.addressability)")
	}
	return &Asserting{sourceLazy:new(sourceSelectedNodeLazy),Assertion: assertion, In: in, Info: info}
}

// GetTyp mirrors `override def typ: Type = in.typ`.
func (x *Asserting) GetTyp() Type {
	return x.In.GetTyp()
}

// PureLet mirrors `case class PureLet(left: LocalVar, right: Expr, in: Expr)(val info) extends Expr`.
type PureLet struct {
	exprMarker
	Left *LocalVar
	Right Expr
	In Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PureLet) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PureLet) String() string { return formatted(x) }

func NewPureLet(left *LocalVar, right Expr, in Expr, info reporting.ParserInfo) *PureLet {
	return &PureLet{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, In: in, Info: info}
}

// GetTyp mirrors `override def typ: Type = in.typ`.
func (x *PureLet) GetTyp() Type {
	return x.In.GetTyp()
}

// Let mirrors `case class Let(left: LocalVar, right: Expr, in: Assertion)(val info) extends Assertion`.
type Let struct {
	assertionMarker
	Left *LocalVar
	Right Expr
	In Assertion
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Let) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Let) String() string { return formatted(x) }

func NewLet(left *LocalVar, right Expr, in Assertion, info reporting.ParserInfo) *Let {
	return &Let{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, In: in, Info: info}
}


// Old mirrors `case class Old(operand: Expr)(val info) extends Expr`.
type Old struct {
	exprMarker
	Operand Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Old) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Old) String() string { return formatted(x) }

func NewOld(operand Expr, info reporting.ParserInfo) *Old {
	return &Old{sourceLazy:new(sourceSelectedNodeLazy),Operand: operand, Info: info}
}

// GetTyp mirrors `override def typ: Type = operand.typ.withAddressability(Addressability.rValue)`.
func (x *Old) GetTyp() Type {
	return x.Operand.GetTyp().WithAddressability(theory.RValue)
}

// LabeledOld mirrors `case class LabeledOld(label: LabelProxy, operand: Expr)(val info) extends Expr`.
type LabeledOld struct {
	exprMarker
	Label *LabelProxy
	Operand Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    typ Type // eager source val, not a product child
}

func (x *LabeledOld) GetInfo() reporting.ParserInfo { return x.Info }
func (x *LabeledOld) String() string { return formatted(x) }

func NewLabeledOld(label *LabelProxy, operand Expr, info reporting.ParserInfo) *LabeledOld {
	x := &LabeledOld{sourceLazy:new(sourceSelectedNodeLazy),Label: label, Operand: operand, Info: info}
	x.typ = operand.GetTyp().WithAddressability(theory.RValue)
	return x
}

// GetTyp mirrors `override val typ: Type = operand.typ.withAddressability(Addressability.rValue)`.
func (x *LabeledOld) GetTyp() Type {
    return x.typ
}

// Conditional mirrors `case class Conditional(cond: Expr, thn: Expr, els: Expr, typ: Type)(val info) extends Expr`.
type Conditional struct {
	exprMarker
	Cond Expr
	Thn Expr
	Els Expr
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Conditional) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Conditional) GetTyp() Type { return x.Typ }
func (x *Conditional) String() string { return formatted(x) }

func NewConditional(cond Expr, thn Expr, els Expr, typ Type, info reporting.ParserInfo) *Conditional {
	return &Conditional{sourceLazy:new(sourceSelectedNodeLazy),Cond: cond, Thn: thn, Els: els, Typ: typ, Info: info}
}


// Trigger mirrors `case class Trigger(exprs: Vector[TriggerExpr])(val info) extends Node`.
type Trigger struct {
	nodeMarker
	Exprs []TriggerExpr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceTriggerExprs *sourceInternalTriggerOwner
}

func (x *Trigger) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Trigger) String() string { return formatted(x) }

func NewTrigger(exprs []TriggerExpr, info reporting.ParserInfo) *Trigger {
	return &Trigger{sourceLazy:new(sourceSelectedNodeLazy),Exprs: exprs, Info: info}
}


// PureForall mirrors `case class PureForall(vars: Vector[BoundVar], triggers: Vector[Trigger], body: Expr)(val info) extends Expr`.
type PureForall struct {
	exprMarker
	Vars []*BoundVar
	Triggers []*Trigger
	Body Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceQuantifier *sourceInternalQuantifierOwner
}

func (x *PureForall) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PureForall) String() string { return formatted(x) }

func NewPureForall(vars []*BoundVar, triggers []*Trigger, body Expr, info reporting.ParserInfo) *PureForall {
	return &PureForall{sourceLazy:new(sourceSelectedNodeLazy),Vars: vars, Triggers: triggers, Body: body, Info: info}
}

// GetTyp mirrors `override def typ: Type = BoolT(Addressability.rValue)`.
func (x *PureForall) GetTyp() Type {
	return NewBoolT(theory.RValue)
}

// SepForall mirrors `case class SepForall(vars: Vector[BoundVar], triggers: Vector[Trigger], body: Assertion)(val info) extends Assertion`.
type SepForall struct {
	assertionMarker
	Vars []*BoundVar
	Triggers []*Trigger
	Body Assertion
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceQuantifier *sourceInternalQuantifierOwner
}

func (x *SepForall) GetInfo() reporting.ParserInfo { return x.Info }
func (x *SepForall) String() string { return formatted(x) }

func NewSepForall(vars []*BoundVar, triggers []*Trigger, body Assertion, info reporting.ParserInfo) *SepForall {
	return &SepForall{sourceLazy:new(sourceSelectedNodeLazy),Vars: vars, Triggers: triggers, Body: body, Info: info}
}


// MagicWand mirrors `case class MagicWand(left: Assertion, right: Assertion)(val info) extends Assertion`.
type MagicWand struct {
	assertionMarker
	Left Assertion
	Right Assertion
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MagicWand) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MagicWand) String() string { return formatted(x) }

func NewMagicWand(left Assertion, right Assertion, info reporting.ParserInfo) *MagicWand {
	return &MagicWand{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info}
}


// Exists mirrors `case class Exists(vars: Vector[BoundVar], triggers: Vector[Trigger], body: Expr)(val info) extends Expr`.
type Exists struct {
	exprMarker
	Vars []*BoundVar
	Triggers []*Trigger
	Body Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceQuantifier *sourceInternalQuantifierOwner
}

func (x *Exists) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Exists) String() string { return formatted(x) }

func NewExists(vars []*BoundVar, triggers []*Trigger, body Expr, info reporting.ParserInfo) *Exists {
	return &Exists{sourceLazy:new(sourceSelectedNodeLazy),Vars: vars, Triggers: triggers, Body: body, Info: info}
}

// GetTyp mirrors `override def typ: Type = BoolT(Addressability.rValue)`.
func (x *Exists) GetTyp() Type {
	return NewBoolT(theory.RValue)
}

// FullPerm mirrors `case class FullPerm(info: Source.Parser.Info) extends Permission`.
type FullPerm struct {
	permissionMarker
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *FullPerm) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from Permission.
func (x *FullPerm) GetTyp() Type { return NewPermissionT(theory.RValue) }
func (x *FullPerm) String() string { return formatted(x) }

func NewFullPerm(info reporting.ParserInfo) *FullPerm {
	return &FullPerm{sourceLazy:new(sourceSelectedNodeLazy),Info: info}
}


// NoPerm mirrors `case class NoPerm(info: Source.Parser.Info) extends Permission`.
type NoPerm struct {
	permissionMarker
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *NoPerm) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from Permission.
func (x *NoPerm) GetTyp() Type { return NewPermissionT(theory.RValue) }
func (x *NoPerm) String() string { return formatted(x) }

func NewNoPerm(info reporting.ParserInfo) *NoPerm {
	return &NoPerm{sourceLazy:new(sourceSelectedNodeLazy),Info: info}
}


// FractionalPerm mirrors `case class FractionalPerm(left: Expr, right: Expr)(val info) extends Permission`.
type FractionalPerm struct {
	permissionMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *FractionalPerm) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from Permission.
func (x *FractionalPerm) GetTyp() Type { return NewPermissionT(theory.RValue) }
func (x *FractionalPerm) String() string { return formatted(x) }

func NewFractionalPerm(left Expr, right Expr, info reporting.ParserInfo) *FractionalPerm {
	return &FractionalPerm{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info}
}


// WildcardPerm mirrors `case class WildcardPerm(info: Source.Parser.Info) extends Permission`.
type WildcardPerm struct {
	permissionMarker
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *WildcardPerm) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from Permission.
func (x *WildcardPerm) GetTyp() Type { return NewPermissionT(theory.RValue) }
func (x *WildcardPerm) String() string { return formatted(x) }

func NewWildcardPerm(info reporting.ParserInfo) *WildcardPerm {
	return &WildcardPerm{sourceLazy:new(sourceSelectedNodeLazy),Info: info}
}


// CurrentPerm mirrors `case class CurrentPerm(acc: Accessible.Predicate)(val info) extends Permission`.
type CurrentPerm struct {
	permissionMarker
	Acc *AccessiblePredicate
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *CurrentPerm) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from Permission.
func (x *CurrentPerm) GetTyp() Type { return NewPermissionT(theory.RValue) }
func (x *CurrentPerm) String() string { return formatted(x) }

func NewCurrentPerm(acc *AccessiblePredicate, info reporting.ParserInfo) *CurrentPerm {
	return &CurrentPerm{sourceLazy:new(sourceSelectedNodeLazy),Acc: acc, Info: info}
}


// PermMinus mirrors `case class PermMinus(exp: Expr)(val info) extends Permission`.
type PermMinus struct {
	permissionMarker
	Exp Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PermMinus) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from Permission.
func (x *PermMinus) GetTyp() Type { return NewPermissionT(theory.RValue) }
func (x *PermMinus) String() string { return formatted(x) }

func NewPermMinus(exp Expr, info reporting.ParserInfo) *PermMinus {
	return &PermMinus{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Info: info}
}


// PermAdd mirrors `case class PermAdd(left: Expr, right: Expr)(val info) extends BinaryExpr("+") with Permission`.
type PermAdd struct {
	binaryExprMarker
	permissionMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("+")
}

func (x *PermAdd) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from Permission.
func (x *PermAdd) GetTyp() Type { return NewPermissionT(theory.RValue) }
func (x *PermAdd) GetLeft() Expr { return x.Left }
func (x *PermAdd) GetOperator() string { return x.Operator }
func (x *PermAdd) GetRight() Expr { return x.Right }
func (x *PermAdd) String() string { return formatted(x) }
func (*PermAdd) isExpr() {}
func (*PermAdd) isNode() {}
func (*PermAdd) isTriggerExpr() {}

func NewPermAdd(left Expr, right Expr, info reporting.ParserInfo) *PermAdd {
	return &PermAdd{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "+"}
}


// PermSub mirrors `case class PermSub(left: Expr, right: Expr)(val info) extends BinaryExpr("-") with Permission`.
type PermSub struct {
	binaryExprMarker
	permissionMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("-")
}

func (x *PermSub) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from Permission.
func (x *PermSub) GetTyp() Type { return NewPermissionT(theory.RValue) }
func (x *PermSub) GetLeft() Expr { return x.Left }
func (x *PermSub) GetOperator() string { return x.Operator }
func (x *PermSub) GetRight() Expr { return x.Right }
func (x *PermSub) String() string { return formatted(x) }
func (*PermSub) isExpr() {}
func (*PermSub) isNode() {}
func (*PermSub) isTriggerExpr() {}

func NewPermSub(left Expr, right Expr, info reporting.ParserInfo) *PermSub {
	return &PermSub{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "-"}
}


// PermMul mirrors `case class PermMul(left: Expr, right: Expr)(val info) extends BinaryExpr("*") with Permission`.
type PermMul struct {
	binaryExprMarker
	permissionMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("*")
}

func (x *PermMul) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from Permission.
func (x *PermMul) GetTyp() Type { return NewPermissionT(theory.RValue) }
func (x *PermMul) GetLeft() Expr { return x.Left }
func (x *PermMul) GetOperator() string { return x.Operator }
func (x *PermMul) GetRight() Expr { return x.Right }
func (x *PermMul) String() string { return formatted(x) }
func (*PermMul) isExpr() {}
func (*PermMul) isNode() {}
func (*PermMul) isTriggerExpr() {}

func NewPermMul(left Expr, right Expr, info reporting.ParserInfo) *PermMul {
	return &PermMul{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "*"}
}


// PermDiv mirrors `case class PermDiv(left: Expr, right: Expr)(val info) extends BinaryExpr("/") with Permission`.
type PermDiv struct {
	binaryExprMarker
	permissionMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("/")
}

func (x *PermDiv) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from Permission.
func (x *PermDiv) GetTyp() Type { return NewPermissionT(theory.RValue) }
func (x *PermDiv) GetLeft() Expr { return x.Left }
func (x *PermDiv) GetOperator() string { return x.Operator }
func (x *PermDiv) GetRight() Expr { return x.Right }
func (x *PermDiv) String() string { return formatted(x) }
func (*PermDiv) isExpr() {}
func (*PermDiv) isNode() {}
func (*PermDiv) isTriggerExpr() {}

func NewPermDiv(left Expr, right Expr, info reporting.ParserInfo) *PermDiv {
	return &PermDiv{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "/"}
}


// PermLtCmp mirrors `case class PermLtCmp(left: Expr, right: Expr)(val info) extends BinaryExpr("<") with BoolOperation`.
type PermLtCmp struct {
	binaryExprMarker
	boolOperationMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("<")
}

func (x *PermLtCmp) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BoolOperation.
func (x *PermLtCmp) GetTyp() Type { return x.boolOperationMarker.typ }
func (x *PermLtCmp) GetLeft() Expr { return x.Left }
func (x *PermLtCmp) GetOperator() string { return x.Operator }
func (x *PermLtCmp) GetRight() Expr { return x.Right }
func (x *PermLtCmp) String() string { return formatted(x) }
func (*PermLtCmp) isExpr() {}
func (*PermLtCmp) isNode() {}
func (*PermLtCmp) isTriggerExpr() {}

func NewPermLtCmp(left Expr, right Expr, info reporting.ParserInfo) *PermLtCmp {
	return &PermLtCmp{sourceLazy:new(sourceSelectedNodeLazy),boolOperationMarker: boolOperationMarker{typ: NewBoolT(theory.RValue)}, Left: left, Right: right, Info: info, Operator: "<"}
}


// PermLeCmp mirrors `case class PermLeCmp(left: Expr, right: Expr)(val info) extends BinaryExpr("<=") with BoolOperation`.
type PermLeCmp struct {
	binaryExprMarker
	boolOperationMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("<=")
}

func (x *PermLeCmp) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BoolOperation.
func (x *PermLeCmp) GetTyp() Type { return x.boolOperationMarker.typ }
func (x *PermLeCmp) GetLeft() Expr { return x.Left }
func (x *PermLeCmp) GetOperator() string { return x.Operator }
func (x *PermLeCmp) GetRight() Expr { return x.Right }
func (x *PermLeCmp) String() string { return formatted(x) }
func (*PermLeCmp) isExpr() {}
func (*PermLeCmp) isNode() {}
func (*PermLeCmp) isTriggerExpr() {}

func NewPermLeCmp(left Expr, right Expr, info reporting.ParserInfo) *PermLeCmp {
	return &PermLeCmp{sourceLazy:new(sourceSelectedNodeLazy),boolOperationMarker: boolOperationMarker{typ: NewBoolT(theory.RValue)}, Left: left, Right: right, Info: info, Operator: "<="}
}


// PermGtCmp mirrors `case class PermGtCmp(left: Expr, right: Expr)(val info) extends BinaryExpr(">") with BoolOperation`.
type PermGtCmp struct {
	binaryExprMarker
	boolOperationMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr(">")
}

func (x *PermGtCmp) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BoolOperation.
func (x *PermGtCmp) GetTyp() Type { return x.boolOperationMarker.typ }
func (x *PermGtCmp) GetLeft() Expr { return x.Left }
func (x *PermGtCmp) GetOperator() string { return x.Operator }
func (x *PermGtCmp) GetRight() Expr { return x.Right }
func (x *PermGtCmp) String() string { return formatted(x) }
func (*PermGtCmp) isExpr() {}
func (*PermGtCmp) isNode() {}
func (*PermGtCmp) isTriggerExpr() {}

func NewPermGtCmp(left Expr, right Expr, info reporting.ParserInfo) *PermGtCmp {
	return &PermGtCmp{sourceLazy:new(sourceSelectedNodeLazy),boolOperationMarker: boolOperationMarker{typ: NewBoolT(theory.RValue)}, Left: left, Right: right, Info: info, Operator: ">"}
}


// PermGeCmp mirrors `case class PermGeCmp(left: Expr, right: Expr)(val info) extends BinaryExpr(">=") with BoolOperation`.
type PermGeCmp struct {
	binaryExprMarker
	boolOperationMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr(">=")
}

func (x *PermGeCmp) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BoolOperation.
func (x *PermGeCmp) GetTyp() Type { return x.boolOperationMarker.typ }
func (x *PermGeCmp) GetLeft() Expr { return x.Left }
func (x *PermGeCmp) GetOperator() string { return x.Operator }
func (x *PermGeCmp) GetRight() Expr { return x.Right }
func (x *PermGeCmp) String() string { return formatted(x) }
func (*PermGeCmp) isExpr() {}
func (*PermGeCmp) isNode() {}
func (*PermGeCmp) isTriggerExpr() {}

func NewPermGeCmp(left Expr, right Expr, info reporting.ParserInfo) *PermGeCmp {
	return &PermGeCmp{sourceLazy:new(sourceSelectedNodeLazy),boolOperationMarker: boolOperationMarker{typ: NewBoolT(theory.RValue)}, Left: left, Right: right, Info: info, Operator: ">="}
}


// TypeAssertion mirrors `case class TypeAssertion(exp: Expr, arg: Type)(val info) extends Expr`.
type TypeAssertion struct {
	exprMarker
	Exp Expr
	Arg Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    // Source eager val, not a first-list product child.
    typ Type
}

func (x *TypeAssertion) GetInfo() reporting.ParserInfo { return x.Info }
func (x *TypeAssertion) String() string { return formatted(x) }

func NewTypeAssertion(exp Expr, arg Type, info reporting.ParserInfo) *TypeAssertion {
    // Program.scala:662–664 initializes the source val in the primary
    // constructor and retains precisely this Type occurrence.
	return &TypeAssertion{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Arg: arg, Info: info, typ:arg.WithAddressability(theory.RValue)}
}

// GetTyp returns the original eager source val, not another constructor.
func (x *TypeAssertion) GetTyp() Type {
	return x.typ
}

// TypeOf mirrors `case class TypeOf(exp: Expr)(val info) extends Expr`.
type TypeOf struct {
	exprMarker
	Exp Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *TypeOf) GetInfo() reporting.ParserInfo { return x.Info }
func (x *TypeOf) String() string { return formatted(x) }

func NewTypeOf(exp Expr, info reporting.ParserInfo) *TypeOf {
	return &TypeOf{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Info: info}
}

// GetTyp mirrors `override val typ: Type = SortT`.
func (x *TypeOf) GetTyp() Type {
	return SortTSingleton
}

// IsComparableType mirrors `case class IsComparableType(exp: Expr)(val info) extends Expr`.
type IsComparableType struct {
	exprMarker
	Exp Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	typ Type
}

func (x *IsComparableType) GetInfo() reporting.ParserInfo { return x.Info }
func (x *IsComparableType) String() string { return formatted(x) }

func NewIsComparableType(exp Expr, info reporting.ParserInfo) *IsComparableType {
	return &IsComparableType{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Info: info, typ: NewBoolT(theory.RValue)}
}

// GetTyp mirrors `override val typ: Type = BoolT(Addressability.rValue)`.
func (x *IsComparableType) GetTyp() Type {
	return x.typ
}

// IsComparableInterface mirrors `case class IsComparableInterface(exp: Expr)(val info) extends Expr`.
type IsComparableInterface struct {
	exprMarker
	Exp Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	typ Type
}

func (x *IsComparableInterface) GetInfo() reporting.ParserInfo { return x.Info }
func (x *IsComparableInterface) String() string { return formatted(x) }

func NewIsComparableInterface(exp Expr, info reporting.ParserInfo) *IsComparableInterface {
	return &IsComparableInterface{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Info: info, typ: NewBoolT(theory.RValue)}
}

// GetTyp mirrors `override val typ: Type = BoolT(Addressability.rValue)`.
func (x *IsComparableInterface) GetTyp() Type {
	return x.typ
}

// IsBehaviouralSubtype mirrors `case class IsBehaviouralSubtype(subtype: Expr, supertype: Expr)(val info) extends Expr`.
type IsBehaviouralSubtype struct {
	exprMarker
	Subtype Expr
	Supertype Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	typ Type
}

func (x *IsBehaviouralSubtype) GetInfo() reporting.ParserInfo { return x.Info }
func (x *IsBehaviouralSubtype) String() string { return formatted(x) }

func NewIsBehaviouralSubtype(subtype Expr, supertype Expr, info reporting.ParserInfo) *IsBehaviouralSubtype {
	return &IsBehaviouralSubtype{sourceLazy:new(sourceSelectedNodeLazy),Subtype: subtype, Supertype: supertype, Info: info, typ: NewBoolT(theory.RValue)}
}

// GetTyp mirrors `override val typ: Type = BoolT(Addressability.rValue)`.
func (x *IsBehaviouralSubtype) GetTyp() Type {
	return x.typ
}

// ToInterface mirrors `case class ToInterface(exp: Expr, typ: Type)(val info) extends Expr`.
type ToInterface struct {
	exprMarker
	Exp Expr
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *ToInterface) GetInfo() reporting.ParserInfo { return x.Info }
func (x *ToInterface) GetTyp() Type { return x.Typ }
func (x *ToInterface) String() string { return formatted(x) }

func NewToInterface(exp Expr, typ Type, info reporting.ParserInfo) *ToInterface {
	return &ToInterface{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Typ: typ, Info: info}
}


// PointerTExpr mirrors `case class PointerTExpr(elems: Expr)(val info) extends TypeExpr`.
type PointerTExpr struct {
	typeExprMarker
	Elems Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PointerTExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *PointerTExpr) GetTyp() Type { return SortTSingleton }
func (x *PointerTExpr) String() string { return formatted(x) }

func NewPointerTExpr(elems Expr, info reporting.ParserInfo) *PointerTExpr {
	return &PointerTExpr{sourceLazy:new(sourceSelectedNodeLazy),Elems: elems, Info: info}
}


// DefinedTExpr mirrors `case class DefinedTExpr(name: String)(val info) extends TypeExpr`.
type DefinedTExpr struct {
	typeExprMarker
	Name string
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *DefinedTExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *DefinedTExpr) GetTyp() Type { return SortTSingleton }
func (x *DefinedTExpr) String() string { return formatted(x) }

func NewDefinedTExpr(name string, info reporting.ParserInfo) *DefinedTExpr {
	return &DefinedTExpr{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Info: info}
}


// BoolTExpr mirrors `case class BoolTExpr(val info) extends TypeExpr`.
type BoolTExpr struct {
	typeExprMarker
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *BoolTExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *BoolTExpr) GetTyp() Type { return SortTSingleton }
func (x *BoolTExpr) String() string { return formatted(x) }

func NewBoolTExpr(info reporting.ParserInfo) *BoolTExpr {
	return &BoolTExpr{sourceLazy:new(sourceSelectedNodeLazy),Info: info}
}


// StringTExpr mirrors `case class StringTExpr(val info) extends TypeExpr`.
type StringTExpr struct {
	typeExprMarker
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *StringTExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *StringTExpr) GetTyp() Type { return SortTSingleton }
func (x *StringTExpr) String() string { return formatted(x) }

func NewStringTExpr(info reporting.ParserInfo) *StringTExpr {
	return &StringTExpr{sourceLazy:new(sourceSelectedNodeLazy),Info: info}
}


// Float32TExpr mirrors `case class Float32TExpr(val info) extends TypeExpr`.
type Float32TExpr struct {
	typeExprMarker
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Float32TExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *Float32TExpr) GetTyp() Type { return SortTSingleton }
func (x *Float32TExpr) String() string { return formatted(x) }

func NewFloat32TExpr(info reporting.ParserInfo) *Float32TExpr {
	return &Float32TExpr{sourceLazy:new(sourceSelectedNodeLazy),Info: info}
}


// Float64TExpr mirrors `case class Float64TExpr(val info) extends TypeExpr`.
type Float64TExpr struct {
	typeExprMarker
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Float64TExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *Float64TExpr) GetTyp() Type { return SortTSingleton }
func (x *Float64TExpr) String() string { return formatted(x) }

func NewFloat64TExpr(info reporting.ParserInfo) *Float64TExpr {
	return &Float64TExpr{sourceLazy:new(sourceSelectedNodeLazy),Info: info}
}


// IntTExpr mirrors `case class IntTExpr(kind: IntegerKind)(val info) extends TypeExpr`.
type IntTExpr struct {
	typeExprMarker
	Kind util.IntegerKind
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *IntTExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *IntTExpr) GetTyp() Type { return SortTSingleton }
func (x *IntTExpr) String() string { return formatted(x) }

func NewIntTExpr(kind util.IntegerKind, info reporting.ParserInfo) *IntTExpr {
	return &IntTExpr{sourceLazy:new(sourceSelectedNodeLazy),Kind: kind, Info: info}
}


// StructTExpr mirrors `case class StructTExpr(fields: Vector[(String, Expr, Boolean)])(val info) extends TypeExpr`.
type StructTExpr struct {
	typeExprMarker
	Fields []struct{ F0 string; F1 Expr; F2 bool }
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *StructTExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *StructTExpr) GetTyp() Type { return SortTSingleton }
func (x *StructTExpr) String() string { return formatted(x) }

func NewStructTExpr(fields []struct{ F0 string; F1 Expr; F2 bool }, info reporting.ParserInfo) *StructTExpr {
	return &StructTExpr{sourceLazy:new(sourceSelectedNodeLazy),Fields: fields, Info: info}
}


// ArrayTExpr mirrors `case class ArrayTExpr(length: BigInt, elems: Expr)(val info) extends TypeExpr`.
type ArrayTExpr struct {
	typeExprMarker
	Length *big.Int
	Elems Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *ArrayTExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *ArrayTExpr) GetTyp() Type { return SortTSingleton }
func (x *ArrayTExpr) String() string { return formatted(x) }

func NewArrayTExpr(length *big.Int, elems Expr, info reporting.ParserInfo) *ArrayTExpr {
	return &ArrayTExpr{sourceLazy:new(sourceSelectedNodeLazy),Length: length, Elems: elems, Info: info}
}


// SliceTExpr mirrors `case class SliceTExpr(elems: Expr)(val info) extends TypeExpr`.
type SliceTExpr struct {
	typeExprMarker
	Elems Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *SliceTExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *SliceTExpr) GetTyp() Type { return SortTSingleton }
func (x *SliceTExpr) String() string { return formatted(x) }

func NewSliceTExpr(elems Expr, info reporting.ParserInfo) *SliceTExpr {
	return &SliceTExpr{sourceLazy:new(sourceSelectedNodeLazy),Elems: elems, Info: info}
}


// MapTExpr mirrors `case class MapTExpr(keys: Expr, elems: Expr)(val info) extends TypeExpr`.
type MapTExpr struct {
	typeExprMarker
	Keys Expr
	Elems Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MapTExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *MapTExpr) GetTyp() Type { return SortTSingleton }
func (x *MapTExpr) String() string { return formatted(x) }

func NewMapTExpr(keys Expr, elems Expr, info reporting.ParserInfo) *MapTExpr {
	return &MapTExpr{sourceLazy:new(sourceSelectedNodeLazy),Keys: keys, Elems: elems, Info: info}
}


// PermTExpr mirrors `case class PermTExpr(val info) extends TypeExpr`.
type PermTExpr struct {
	typeExprMarker
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PermTExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *PermTExpr) GetTyp() Type { return SortTSingleton }
func (x *PermTExpr) String() string { return formatted(x) }

func NewPermTExpr(info reporting.ParserInfo) *PermTExpr {
	return &PermTExpr{sourceLazy:new(sourceSelectedNodeLazy),Info: info}
}


// SequenceTExpr mirrors `case class SequenceTExpr(elems: Expr)(val info) extends TypeExpr`.
type SequenceTExpr struct {
	typeExprMarker
	Elems Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *SequenceTExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *SequenceTExpr) GetTyp() Type { return SortTSingleton }
func (x *SequenceTExpr) String() string { return formatted(x) }

func NewSequenceTExpr(elems Expr, info reporting.ParserInfo) *SequenceTExpr {
	return &SequenceTExpr{sourceLazy:new(sourceSelectedNodeLazy),Elems: elems, Info: info}
}


// SetTExpr mirrors `case class SetTExpr(elems: Expr)(val info) extends TypeExpr`.
type SetTExpr struct {
	typeExprMarker
	Elems Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *SetTExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *SetTExpr) GetTyp() Type { return SortTSingleton }
func (x *SetTExpr) String() string { return formatted(x) }

func NewSetTExpr(elems Expr, info reporting.ParserInfo) *SetTExpr {
	return &SetTExpr{sourceLazy:new(sourceSelectedNodeLazy),Elems: elems, Info: info}
}


// MultisetTExpr mirrors `case class MultisetTExpr(elems: Expr)(val info) extends TypeExpr`.
type MultisetTExpr struct {
	typeExprMarker
	Elems Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MultisetTExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *MultisetTExpr) GetTyp() Type { return SortTSingleton }
func (x *MultisetTExpr) String() string { return formatted(x) }

func NewMultisetTExpr(elems Expr, info reporting.ParserInfo) *MultisetTExpr {
	return &MultisetTExpr{sourceLazy:new(sourceSelectedNodeLazy),Elems: elems, Info: info}
}


// MathMapTExpr mirrors `case class MathMapTExpr(keys: Expr, elems: Expr)(val info) extends TypeExpr`.
type MathMapTExpr struct {
	typeExprMarker
	Keys Expr
	Elems Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MathMapTExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *MathMapTExpr) GetTyp() Type { return SortTSingleton }
func (x *MathMapTExpr) String() string { return formatted(x) }

func NewMathMapTExpr(keys Expr, elems Expr, info reporting.ParserInfo) *MathMapTExpr {
	return &MathMapTExpr{sourceLazy:new(sourceSelectedNodeLazy),Keys: keys, Elems: elems, Info: info}
}


// OptionTExpr mirrors `case class OptionTExpr(elems: Expr)(val info) extends TypeExpr`.
type OptionTExpr struct {
	typeExprMarker
	Elems Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *OptionTExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *OptionTExpr) GetTyp() Type { return SortTSingleton }
func (x *OptionTExpr) String() string { return formatted(x) }

func NewOptionTExpr(elems Expr, info reporting.ParserInfo) *OptionTExpr {
	return &OptionTExpr{sourceLazy:new(sourceSelectedNodeLazy),Elems: elems, Info: info}
}


// TupleTExpr mirrors `case class TupleTExpr(elems: Vector[Expr])(val info) extends TypeExpr`.
type TupleTExpr struct {
	typeExprMarker
	Elems []Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *TupleTExpr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from TypeExpr.
func (x *TupleTExpr) GetTyp() Type { return SortTSingleton }
func (x *TupleTExpr) String() string { return formatted(x) }

func NewTupleTExpr(elems []Expr, info reporting.ParserInfo) *TupleTExpr {
	return &TupleTExpr{sourceLazy:new(sourceSelectedNodeLazy),Elems: elems, Info: info}
}


// Low mirrors `case class Low(exp: Expr)(val info) extends Expr`.
type Low struct {
	exprMarker
	Exp Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	typ Type
}

func (x *Low) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Low) String() string { return formatted(x) }

func NewLow(exp Expr, info reporting.ParserInfo) *Low {
	return &Low{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Info: info, typ: NewBoolT(theory.RValue)}
}

// GetTyp mirrors `override val typ: Type = BoolT(Addressability.rValue)`.
func (x *Low) GetTyp() Type {
	return x.typ
}

// LowContext mirrors `case class LowContext(val info) extends Expr`.
type LowContext struct {
	exprMarker
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	typ Type
}

func (x *LowContext) GetInfo() reporting.ParserInfo { return x.Info }
func (x *LowContext) String() string { return formatted(x) }

func NewLowContext(info reporting.ParserInfo) *LowContext {
	return &LowContext{sourceLazy:new(sourceSelectedNodeLazy),Info: info, typ: NewBoolT(theory.RValue)}
}

// GetTyp mirrors `override val typ: Type = BoolT(Addressability.rValue)`.
func (x *LowContext) GetTyp() Type {
	return x.typ
}

// Rel mirrors `case class Rel(exp: Expr, lit: IntLit)(val info) extends Expr`.
type Rel struct {
	exprMarker
	Exp Expr
	Lit *IntLit
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	typ Type
}

func (x *Rel) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Rel) String() string { return formatted(x) }

func NewRel(exp Expr, lit *IntLit, info reporting.ParserInfo) *Rel {
	x := &Rel{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Lit: lit, Info: info}
	x.typ = exp.GetTyp()
	return x
}

// GetTyp mirrors `override val typ: Type = exp.typ`.
func (x *Rel) GetTyp() Type {
	return x.typ
}

// PredicateConstructor mirrors `case class PredicateConstructor(proxy: PredicateProxy, proxyT: PredT, args: Vector[Option[Expr]])(val info) extends Expr`.
type PredicateConstructor struct {
	exprMarker
	Proxy PredicateProxy
	ProxyT *PredT
	Args []ExprOpt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	typ Type
}

func (x *PredicateConstructor) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PredicateConstructor) String() string { return formatted(x) }

func NewPredicateConstructor(proxy PredicateProxy, proxyT *PredT, args []ExprOpt, info reporting.ParserInfo) *PredicateConstructor {
	x := &PredicateConstructor{sourceLazy:new(sourceSelectedNodeLazy),Proxy: proxy, ProxyT: proxyT, Args: args, Info: info}
	// Source zip truncates to the shorter sequence; filter None and then
	// map the retained first components in encounter order.
	type pair struct{ arg Type; value ExprOpt }
	zipped := make([]pair,0,min(len(proxyT.Args),len(args)))
	for i := 0; i < len(proxyT.Args) && i < len(args); i++ {
		zipped = append(zipped,pair{proxyT.Args[i],args[i]})
	}
	filtered := make([]pair,0,len(zipped))
	for _,p := range zipped { if !p.value.Defined { filtered = append(filtered,p) } }
	unapplied := make([]Type,0,len(filtered))
	for _,p := range filtered { unapplied = append(unapplied,p.arg) }
	x.typ = NewPredT(unapplied,theory.RValue)
	return x
}

// GetTyp mirrors `override val typ: Type = PredT(proxyT.args.zip(args).filter(_._2.isEmpty).map(_._1), Addressability.rValue)`.
func (x *PredicateConstructor) GetTyp() Type {
	return x.typ
}

// PredExprInstance mirrors `case class PredExprInstance(base: Expr, args: Vector[Expr])(val info) extends Node`.
type PredExprInstance struct {
	nodeMarker
	Base Expr
	Args []Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PredExprInstance) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PredExprInstance) String() string { return formatted(x) }

func NewPredExprInstance(base Expr, args []Expr, info reporting.ParserInfo) *PredExprInstance {
	return &PredExprInstance{sourceLazy:new(sourceSelectedNodeLazy),Base: base, Args: args, Info: info}
}


// PredExprFold mirrors `case class PredExprFold(base: PredicateConstructor, args: Vector[Expr], p: Expr)(val info) extends Stmt with Deferrable`.
type PredExprFold struct {
	stmtMarker
	deferrableMarker
	Base *PredicateConstructor
	Args []Expr
	P Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PredExprFold) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PredExprFold) String() string { return formatted(x) }

func NewPredExprFold(base *PredicateConstructor, args []Expr, p Expr, info reporting.ParserInfo) *PredExprFold {
	return &PredExprFold{sourceLazy:new(sourceSelectedNodeLazy),Base: base, Args: args, P: p, Info: info}
}


// PredExprUnfold mirrors `case class PredExprUnfold(base: PredicateConstructor, args: Vector[Expr], p: Expr)(val info) extends Stmt with Deferrable`.
type PredExprUnfold struct {
	stmtMarker
	deferrableMarker
	Base *PredicateConstructor
	Args []Expr
	P Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PredExprUnfold) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PredExprUnfold) String() string { return formatted(x) }

func NewPredExprUnfold(base *PredicateConstructor, args []Expr, p Expr, info reporting.ParserInfo) *PredExprUnfold {
	return &PredExprUnfold{sourceLazy:new(sourceSelectedNodeLazy),Base: base, Args: args, P: p, Info: info}
}


// OptionNone mirrors `case class OptionNone(elem: Type)(val info) extends Expr`.
type OptionNone struct {
	exprMarker
	Elem Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *OptionNone) GetInfo() reporting.ParserInfo { return x.Info }
func (x *OptionNone) String() string { return formatted(x) }

func NewOptionNone(elem Type, info reporting.ParserInfo) *OptionNone {
	return &OptionNone{sourceLazy:new(sourceSelectedNodeLazy),Elem: elem, Info: info}
}

// GetTyp mirrors `override def typ: Type = OptionT(elem, Addressability.rValue)`.
func (x *OptionNone) GetTyp() Type {
	return NewOptionT(x.Elem, theory.RValue)
}

// OptionSome mirrors `case class OptionSome(exp: Expr)(val info) extends Expr`.
type OptionSome struct {
	exprMarker
	Exp Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *OptionSome) GetInfo() reporting.ParserInfo { return x.Info }
func (x *OptionSome) String() string { return formatted(x) }

func NewOptionSome(exp Expr, info reporting.ParserInfo) *OptionSome {
	return &OptionSome{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Info: info}
}

// GetTyp mirrors `override def typ: Type = OptionT(exp.typ, Addressability.rValue)`.
func (x *OptionSome) GetTyp() Type {
	return NewOptionT(x.Exp.GetTyp(), theory.RValue)
}

// OptionGet mirrors `case class OptionGet(exp: Expr)(val info) extends Expr`.
type OptionGet struct {
	exprMarker
	Exp Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *OptionGet) GetInfo() reporting.ParserInfo { return x.Info }
func (x *OptionGet) String() string { return formatted(x) }

func NewOptionGet(exp Expr, info reporting.ParserInfo) *OptionGet {
	return &OptionGet{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Info: info}
}

// GetTyp mirrors `override def typ: Type = exp.typ match { case OptionT(t, _) => t case t => Violation.violation(s"expected an option type, but got $t") }`.
func (x *OptionGet) GetTyp() Type {
	t := x.Exp.GetTyp()
	if o, ok := t.(*OptionT); ok {
		return o.T
	}
	util.Violation("expected an option type, but got " + t.String())
	return nil
}

// Multiplicity mirrors `case class Multiplicity(left: Expr, right: Expr)(val info) extends BinaryExpr("#")`.
type Multiplicity struct {
	binaryExprMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("#")
}

func (x *Multiplicity) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Multiplicity) GetLeft() Expr { return x.Left }
func (x *Multiplicity) GetOperator() string { return x.Operator }
func (x *Multiplicity) GetRight() Expr { return x.Right }
func (x *Multiplicity) String() string { return formatted(x) }

func NewMultiplicity(left Expr, right Expr, info reporting.ParserInfo) *Multiplicity {
	return &Multiplicity{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "#"}
}

// GetTyp mirrors `override def typ: Type = IntT(Addressability.rValue)`.
func (x *Multiplicity) GetTyp() Type {
	return NewIntT(theory.RValue, util.UnboundedInteger)
}

// Length mirrors `case class Length(exp: Expr)(val info) extends Expr`.
type Length struct {
	exprMarker
	Exp Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Length) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Length) String() string { return formatted(x) }

func NewLength(exp Expr, info reporting.ParserInfo) *Length {
	return &Length{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Info: info}
}

// GetTyp mirrors `override def typ: Type = IntT(Addressability.rValue)`.
func (x *Length) GetTyp() Type {
	return NewIntT(theory.RValue, util.UnboundedInteger)
}

// Capacity mirrors `case class Capacity(exp: Expr)(val info) extends Expr`.
type Capacity struct {
	exprMarker
	Exp Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Capacity) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Capacity) String() string { return formatted(x) }

func NewCapacity(exp Expr, info reporting.ParserInfo) *Capacity {
	return &Capacity{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, Info: info}
}

// GetTyp mirrors `override def typ: Type = IntT(Addressability.rValue)`.
func (x *Capacity) GetTyp() Type {
	return NewIntT(theory.RValue, util.UnboundedInteger)
}

// IndexedExp mirrors `case class IndexedExp(base: Expr, index: Expr, baseUnderlyingType: Type)(val info) extends Expr with Location`.
type IndexedExp struct {
	exprMarker
	locationMarker
	Base Expr
	Index Expr
	BaseUnderlyingType Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    typ Type // eager source val, not a product child
}

func (x *IndexedExp) GetInfo() reporting.ParserInfo { return x.Info }
func (x *IndexedExp) String() string { return formatted(x) }

func NewIndexedExp(base Expr, index Expr, baseUnderlyingType Type, info reporting.ParserInfo) *IndexedExp {
	x := &IndexedExp{sourceLazy:new(sourceSelectedNodeLazy),Base: base, Index: index, BaseUnderlyingType: baseUnderlyingType, Info: info}
	x.typ = x.deriveIndexedExpTyp()
	return x
}

// GetTyp mirrors `override val typ: Type = baseUnderlyingType match { case t: ArrayT => t.elems case PointerT(t: ArrayT, _) => t.elems case t: SequenceT => t.t case t: SliceT => t.elems case t: MapT => t.values case t: MathMapT => t.values case _: StringT => IntT(Addressability.Exclusive, TypeBounds.Byte) case t => Violation.violation(s"expected an array, map or sequence type, but got $t") }`.
func (x *IndexedExp) GetTyp() Type { return x.typ }

func (x *IndexedExp) deriveIndexedExpTyp() Type {
	switch t := x.BaseUnderlyingType.(type) {
	case *ArrayT:
		return t.Elems
	case *PointerT:
		if a, ok := t.T.(*ArrayT); ok {
			return a.Elems
		}
	case *SequenceT:
		return t.T
	case *SliceT:
		return t.Elems
	case *MapT:
		return t.Values
	case *MathMapT:
		return t.Values
	case *StringT:
		return NewIntT(theory.Exclusive, util.Byte)
	}
	util.Violation("expected an array, map or sequence type, but got " + x.BaseUnderlyingType.String())
	return nil
}

// ArrayUpdate mirrors `case class ArrayUpdate(base: Expr, left: Expr, right: Expr)(val info) extends Expr`.
type ArrayUpdate struct {
	exprMarker
	Base Expr
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    typ Type // eager source val, not a product child
}

func (x *ArrayUpdate) GetInfo() reporting.ParserInfo { return x.Info }
func (x *ArrayUpdate) String() string { return formatted(x) }

func NewArrayUpdate(base Expr, left Expr, right Expr, info reporting.ParserInfo) *ArrayUpdate {
	if !(base.GetTyp().GetAddressability() == theory.Exclusive) {
		panic("require failed: base.typ.addressability == Addressability.Exclusive")
	}
	x := &ArrayUpdate{sourceLazy:new(sourceSelectedNodeLazy),Base: base, Left: left, Right: right, Info: info}
	x.typ = base.GetTyp()
	return x
}

// GetTyp mirrors `override val typ: Type = base.typ`.
func (x *ArrayUpdate) GetTyp() Type {
    return x.typ
}

// SequenceLit mirrors `case class SequenceLit(length: BigInt, memberType: Type, elems: Map[BigInt, Expr])(val info) extends CompositeLit`.
type SequenceLit struct {
    compositeLitMarker
    Length *big.Int
    MemberType Type
    Elems SourceIndexedExprMap
    typ Type // source eager val typ, not constructor product
    Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}
func (x *SequenceLit) GetInfo() reporting.ParserInfo { return x.Info }
func (x *SequenceLit) String() string { return formatted(x) }
func NewSequenceLit(length *big.Int, memberType Type, elems SourceIndexedExprMap, info reporting.ParserInfo) *SequenceLit {
    if !elems.allWithinBounds(length){panic("require failed: All elements should be within bounds")}
    return &SequenceLit{sourceLazy:new(sourceSelectedNodeLazy),Length:length,MemberType:memberType,Elems:elems,typ:NewSequenceT(memberType,theory.Literal),Info:info}
}

// GetTyp mirrors `override val typ: Type = SequenceT(memberType, Addressability.literal)`.
func (x *SequenceLit) GetTyp() Type {
	return x.typ
}

// RangeSequence mirrors `case class RangeSequence(low: Expr, high: Expr)(val info) extends Expr`.
type RangeSequence struct {
	exprMarker
	Low Expr
	High Expr
	typ Type // source eager val typ, not constructor product
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *RangeSequence) GetInfo() reporting.ParserInfo { return x.Info }
func (x *RangeSequence) String() string { return formatted(x) }

func NewRangeSequence(low Expr, high Expr, info reporting.ParserInfo) *RangeSequence {
	return &RangeSequence{sourceLazy:new(sourceSelectedNodeLazy),Low: low, High: high, typ: NewSequenceT(NewIntT(theory.MathDataStructureLookup, util.UnboundedInteger), theory.RValue), Info: info}
}

// GetTyp mirrors `override val typ: Type = SequenceT(IntT(Addressability.mathDataStructureLookup), Addressability.rValue)`.
func (x *RangeSequence) GetTyp() Type {
	return x.typ
}

// SequenceAppend mirrors `case class SequenceAppend(left: Expr, right: Expr, typ: Type)(val info) extends BinaryExpr("++")`.
type SequenceAppend struct {
	binaryExprMarker
	Left Expr
	Right Expr
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("++")
}

func (x *SequenceAppend) GetInfo() reporting.ParserInfo { return x.Info }
func (x *SequenceAppend) GetTyp() Type { return x.Typ }
func (x *SequenceAppend) GetLeft() Expr { return x.Left }
func (x *SequenceAppend) GetOperator() string { return x.Operator }
func (x *SequenceAppend) GetRight() Expr { return x.Right }
func (x *SequenceAppend) String() string { return formatted(x) }

func NewSequenceAppend(left Expr, right Expr, typ Type, info reporting.ParserInfo) *SequenceAppend {
	return &SequenceAppend{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Typ: typ, Info: info, Operator: "++"}
}


// GhostCollectionUpdate mirrors `case class GhostCollectionUpdate(base: Expr, left: Expr, right: Expr, baseUnderlyingType: Type)(val info) extends Expr`.
type GhostCollectionUpdate struct {
	exprMarker
	Base Expr
	Left Expr
	Right Expr
	BaseUnderlyingType Type
	typ Type // source eager val typ, not constructor product
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *GhostCollectionUpdate) GetInfo() reporting.ParserInfo { return x.Info }
func (x *GhostCollectionUpdate) String() string { return formatted(x) }

func NewGhostCollectionUpdate(base Expr, left Expr, right Expr, baseUnderlyingType Type, info reporting.ParserInfo) *GhostCollectionUpdate {
	x := &GhostCollectionUpdate{sourceLazy:new(sourceSelectedNodeLazy),Base: base, Left: left, Right: right, BaseUnderlyingType: baseUnderlyingType, Info: info}
	x.typ = x.computeSourceTyp() // source eager val: compute once, retaining exact result
	return x
}

// GetTyp mirrors `override val typ: Type = base.typ.withAddressability(Addressability.rValue)`.
func (x *GhostCollectionUpdate) GetTyp() Type {
	return x.typ
}

func (x *GhostCollectionUpdate) computeSourceTyp() Type {
	return x.Base.GetTyp().WithAddressability(theory.RValue)
}

// SequenceDrop mirrors `case class SequenceDrop(left: Expr, right: Expr)(val info) extends Expr`.
type SequenceDrop struct {
	exprMarker
	Left Expr
	Right Expr
	typ Type // source eager val typ, not constructor product
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *SequenceDrop) GetInfo() reporting.ParserInfo { return x.Info }
func (x *SequenceDrop) String() string { return formatted(x) }

func NewSequenceDrop(left Expr, right Expr, info reporting.ParserInfo) *SequenceDrop {
	x := &SequenceDrop{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info}
	x.typ = x.computeSourceTyp() // source eager val: compute once, retaining exact result
	return x
}

// GetTyp mirrors `override val typ: Type = left.typ.withAddressability(Addressability.rValue)`.
func (x *SequenceDrop) GetTyp() Type {
	return x.typ
}

func (x *SequenceDrop) computeSourceTyp() Type {
	return x.Left.GetTyp().WithAddressability(theory.RValue)
}

// SequenceTake mirrors `case class SequenceTake(left: Expr, right: Expr)(val info) extends Expr`.
type SequenceTake struct {
	exprMarker
	Left Expr
	Right Expr
	typ Type // source eager val typ, not constructor product
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *SequenceTake) GetInfo() reporting.ParserInfo { return x.Info }
func (x *SequenceTake) String() string { return formatted(x) }

func NewSequenceTake(left Expr, right Expr, info reporting.ParserInfo) *SequenceTake {
	x := &SequenceTake{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info}
	x.typ = x.computeSourceTyp() // source eager val: compute once, retaining exact result
	return x
}

// GetTyp mirrors `override val typ: Type = left.typ.withAddressability(Addressability.rValue)`.
func (x *SequenceTake) GetTyp() Type {
	return x.typ
}

func (x *SequenceTake) computeSourceTyp() Type {
	return x.Left.GetTyp().WithAddressability(theory.RValue)
}

// SequenceConversion mirrors `case class SequenceConversion(expr: Expr)(val info) extends Expr`.
type SequenceConversion struct {
	exprMarker
	Expr Expr
	typ Type // source eager val typ, not constructor product
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *SequenceConversion) GetInfo() reporting.ParserInfo { return x.Info }
func (x *SequenceConversion) String() string { return formatted(x) }

func NewSequenceConversion(expr Expr, info reporting.ParserInfo) *SequenceConversion {
	x := &SequenceConversion{sourceLazy:new(sourceSelectedNodeLazy),Expr: expr, Info: info}
	x.typ = x.computeSourceTyp() // source eager val: compute once, retaining exact result
	return x
}

// GetTyp mirrors `override val typ: Type = expr.typ match { case t: SequenceT => t case t: ArrayT => t.sequence case t: SliceT => t.sequence case OptionT(t, addr) => SequenceT(t, addr) case t => Violation.violation(s"expected a sequence, array, slice, or option type, but got $t") }`.
func (x *SequenceConversion) GetTyp() Type {
	return x.typ
}

func (x *SequenceConversion) computeSourceTyp() Type {
	typ := x.Expr.GetTyp()
	switch t := typ.(type) {
	case *SequenceT:
		return t
	case *ArrayT:
		return t.Sequence()
	case *SliceT:
		return t.Sequence()
	case *OptionT:
		return NewSequenceT(t.T, t.Addressability)
	}
	util.Violation("expected a sequence, array, slice, or option type, but got " + typ.String())
	return nil
}

// Union mirrors `case class Union(left: Expr, right: Expr, typ: Type)(val info) extends BinaryExpr("union")`.
type Union struct {
	binaryExprMarker
	Left Expr
	Right Expr
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("union")
}

func (x *Union) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Union) GetTyp() Type { return x.Typ }
func (x *Union) GetLeft() Expr { return x.Left }
func (x *Union) GetOperator() string { return x.Operator }
func (x *Union) GetRight() Expr { return x.Right }
func (x *Union) String() string { return formatted(x) }

func NewUnion(left Expr, right Expr, typ Type, info reporting.ParserInfo) *Union {
	return &Union{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Typ: typ, Info: info, Operator: "union"}
}


// Intersection mirrors `case class Intersection(left: Expr, right: Expr, typ: Type)(val info) extends BinaryExpr("intersection")`.
type Intersection struct {
	binaryExprMarker
	Left Expr
	Right Expr
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("intersection")
}

func (x *Intersection) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Intersection) GetTyp() Type { return x.Typ }
func (x *Intersection) GetLeft() Expr { return x.Left }
func (x *Intersection) GetOperator() string { return x.Operator }
func (x *Intersection) GetRight() Expr { return x.Right }
func (x *Intersection) String() string { return formatted(x) }

func NewIntersection(left Expr, right Expr, typ Type, info reporting.ParserInfo) *Intersection {
	return &Intersection{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Typ: typ, Info: info, Operator: "intersection"}
}


// SetMinus mirrors `case class SetMinus(left: Expr, right: Expr, typ: Type)(val info) extends BinaryExpr("setminus")`.
type SetMinus struct {
	binaryExprMarker
	Left Expr
	Right Expr
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("setminus")
}

func (x *SetMinus) GetInfo() reporting.ParserInfo { return x.Info }
func (x *SetMinus) GetTyp() Type { return x.Typ }
func (x *SetMinus) GetLeft() Expr { return x.Left }
func (x *SetMinus) GetOperator() string { return x.Operator }
func (x *SetMinus) GetRight() Expr { return x.Right }
func (x *SetMinus) String() string { return formatted(x) }

func NewSetMinus(left Expr, right Expr, typ Type, info reporting.ParserInfo) *SetMinus {
	return &SetMinus{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Typ: typ, Info: info, Operator: "setminus"}
}


// Subset mirrors `case class Subset(left: Expr, right: Expr)(val info) extends BinaryExpr("subset")`.
type Subset struct {
	binaryExprMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("subset")
    typ Type // actual eager source val, not a product child
}

func (x *Subset) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Subset) GetLeft() Expr { return x.Left }
func (x *Subset) GetOperator() string { return x.Operator }
func (x *Subset) GetRight() Expr { return x.Right }
func (x *Subset) String() string { return formatted(x) }

func NewSubset(left Expr, right Expr, info reporting.ParserInfo) *Subset {
	return &Subset{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "subset", typ: NewBoolT(theory.RValue)}
}

// GetTyp mirrors `override val typ: Type = BoolT(Addressability.rValue)`.
func (x *Subset) GetTyp() Type {
	return x.typ
}

// Contains mirrors `case class Contains(left: Expr, right: Expr)(val info) extends BinaryExpr("elem")`.
type Contains struct {
	binaryExprMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("elem")
    typ Type // actual eager source val, not a product child
}

func (x *Contains) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Contains) GetLeft() Expr { return x.Left }
func (x *Contains) GetOperator() string { return x.Operator }
func (x *Contains) GetRight() Expr { return x.Right }
func (x *Contains) String() string { return formatted(x) }

func NewContains(left Expr, right Expr, info reporting.ParserInfo) *Contains {
	return &Contains{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "elem", typ: NewBoolT(theory.RValue)}
}

// GetTyp mirrors `override val typ: Type = BoolT(Addressability.rValue)`.
func (x *Contains) GetTyp() Type {
	return x.typ
}

// SetLit mirrors `case class SetLit(memberType: Type, exprs: Vector[Expr])(val info) extends CompositeLit`.
type SetLit struct {
    sourceLiteralExprs *sourceLiteralExprVectorOwner
	compositeLitMarker
	MemberType Type
	Exprs []Expr
	typ Type // source eager val typ, not constructor product
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *SetLit) GetInfo() reporting.ParserInfo { return x.Info }
func (x *SetLit) String() string { return formatted(x) }

func NewSetLit(memberType Type, exprs []Expr, info reporting.ParserInfo) *SetLit {
	return &SetLit{sourceLazy:new(sourceSelectedNodeLazy),MemberType: memberType, Exprs: exprs, typ: NewSetT(memberType, theory.Literal), Info: info}
}

// GetTyp mirrors `override val typ: Type = SetT(memberType, Addressability.literal)`.
func (x *SetLit) GetTyp() Type {
	return x.typ
}

// SetConversion mirrors `case class SetConversion(expr: Expr)(val info) extends Expr`.
type SetConversion struct {
	exprMarker
	Expr Expr
	typ Type // source eager val typ, not constructor product
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *SetConversion) GetInfo() reporting.ParserInfo { return x.Info }
func (x *SetConversion) String() string { return formatted(x) }

func NewSetConversion(expr Expr, info reporting.ParserInfo) *SetConversion {
	x := &SetConversion{sourceLazy:new(sourceSelectedNodeLazy),Expr: expr, Info: info}
	x.typ = x.computeSourceTyp() // source eager val: compute once, retaining exact result
	return x
}

// GetTyp mirrors `override val typ: Type = expr.typ match { case SequenceT(t, _) => SetT(t, Addressability.conversionResult) case SetT(t, _) => SetT(t, Addressability.conversionResult) case t => Violation.violation(s"expected a sequence or set type but got $t") }`.
func (x *SetConversion) GetTyp() Type {
	return x.typ
}

func (x *SetConversion) computeSourceTyp() Type {
	typ := x.Expr.GetTyp()
	switch t := typ.(type) {
	case *SequenceT:
		return NewSetT(t.T, theory.ConversionResult)
	case *SetT:
		return NewSetT(t.T, theory.ConversionResult)
	}
	util.Violation("expected a sequence or set type but got " + typ.String())
	return nil
}

// MultisetLit mirrors `case class MultisetLit(memberType: Type, exprs: Vector[Expr])(val info) extends CompositeLit`.
type MultisetLit struct {
    sourceLiteralExprs *sourceLiteralExprVectorOwner
	compositeLitMarker
	MemberType Type
	Exprs []Expr
	typ Type // source eager val typ, not constructor product
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MultisetLit) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MultisetLit) String() string { return formatted(x) }

func NewMultisetLit(memberType Type, exprs []Expr, info reporting.ParserInfo) *MultisetLit {
	return &MultisetLit{sourceLazy:new(sourceSelectedNodeLazy),MemberType: memberType, Exprs: exprs, typ: NewMultisetT(memberType, theory.Literal), Info: info}
}

// GetTyp mirrors `override val typ: Type = MultisetT(memberType, Addressability.literal)`.
func (x *MultisetLit) GetTyp() Type {
	return x.typ
}

// MultisetConversion mirrors `case class MultisetConversion(expr: Expr)(val info) extends Expr`.
type MultisetConversion struct {
	exprMarker
	Expr Expr
	typ Type // source eager val typ, not constructor product
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MultisetConversion) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MultisetConversion) String() string { return formatted(x) }

func NewMultisetConversion(expr Expr, info reporting.ParserInfo) *MultisetConversion {
	x := &MultisetConversion{sourceLazy:new(sourceSelectedNodeLazy),Expr: expr, Info: info}
	x.typ = x.computeSourceTyp() // source eager val: compute once, retaining exact result
	return x
}

// GetTyp mirrors `override val typ: Type = expr.typ match { case SequenceT(t, _) => MultisetT(t, Addressability.conversionResult) case MultisetT(t, _) => MultisetT(t, Addressability.conversionResult) case t => Violation.violation(s"expected a sequence or multiset type but got $t") }`.
func (x *MultisetConversion) GetTyp() Type {
	return x.typ
}

func (x *MultisetConversion) computeSourceTyp() Type {
	typ := x.Expr.GetTyp()
	switch t := typ.(type) {
	case *SequenceT:
		return NewMultisetT(t.T, theory.ConversionResult)
	case *MultisetT:
		return NewMultisetT(t.T, theory.ConversionResult)
	}
	util.Violation("expected a sequence or multiset type but got " + typ.String())
	return nil
}

// MathMapLit mirrors `case class MathMapLit(keys: Type, values: Type, entries: Seq[(Expr, Expr)])(val info) extends CompositeLit`.
type MathMapLit struct {
	compositeLitMarker
	Keys Type
	Values Type
	Entries []struct{ F0 Expr; F1 Expr }
	typ Type // source eager val typ, not constructor product
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceLiteralMapEntries *sourceLiteralMapVectorOwner
}

func (x *MathMapLit) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MathMapLit) String() string { return formatted(x) }

func NewMathMapLit(keys Type, values Type, entries []struct{ F0 Expr; F1 Expr }, info reporting.ParserInfo) *MathMapLit {
	return &MathMapLit{sourceLazy:new(sourceSelectedNodeLazy),Keys: keys, Values: values, Entries: entries, typ: NewMathMapT(keys, values, theory.Literal), Info: info}
}

// GetTyp mirrors `override val typ: Type = MathMapT(keys, values, Addressability.literal)`.
func (x *MathMapLit) GetTyp() Type {
	return x.typ
}

// MapKeys mirrors `case class MapKeys(exp: Expr, expUnderlyingType: Type)(val info) extends Expr`.
type MapKeys struct {
	exprMarker
	Exp Expr
	ExpUnderlyingType Type
	typ Type // source eager val typ, not constructor product
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MapKeys) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MapKeys) String() string { return formatted(x) }

func NewMapKeys(exp Expr, expUnderlyingType Type, info reporting.ParserInfo) *MapKeys {
	x := &MapKeys{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, ExpUnderlyingType: expUnderlyingType, Info: info}
	x.typ = x.computeSourceTyp() // source eager val: compute once, retaining exact result
	return x
}

// GetTyp mirrors `override val typ: Type = expUnderlyingType match { case t: MathMapT => SetT(t.keys, Addressability.mathDataStructureElement) case t: MapT => SetT(t.keys, Addressability.rValue) case _ => violation(s"unexpected type ${exp.typ}") }`.
func (x *MapKeys) GetTyp() Type {
	return x.typ
}

func (x *MapKeys) computeSourceTyp() Type {
	switch t := x.ExpUnderlyingType.(type) {
	case *MathMapT:
		return NewSetT(t.Keys, theory.MathDataStructureElement)
	case *MapT:
		return NewSetT(t.Keys, theory.RValue)
	}
	util.Violation("unexpected type " + x.Exp.GetTyp().String())
	return nil
}

// MapValues mirrors `case class MapValues(exp: Expr, expUnderlyingType: Type)(val info) extends Expr`.
type MapValues struct {
	exprMarker
	Exp Expr
	ExpUnderlyingType Type
	typ Type // source eager val typ, not constructor product
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MapValues) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MapValues) String() string { return formatted(x) }

func NewMapValues(exp Expr, expUnderlyingType Type, info reporting.ParserInfo) *MapValues {
	x := &MapValues{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, ExpUnderlyingType: expUnderlyingType, Info: info}
	x.typ = x.computeSourceTyp() // source eager val: compute once, retaining exact result
	return x
}

// GetTyp mirrors `override val typ: Type = expUnderlyingType match { case t: MathMapT => SetT(t.keys, Addressability.mathDataStructureElement) case t: MapT => SetT(t.keys, Addressability.rValue) case _ => violation(s"unexpected type ${exp.typ}") }`.
func (x *MapValues) GetTyp() Type {
	return x.typ
}

func (x *MapValues) computeSourceTyp() Type {
	switch t := x.ExpUnderlyingType.(type) {
	case *MathMapT:
		return NewSetT(t.Keys, theory.MathDataStructureElement)
	case *MapT:
		return NewSetT(t.Keys, theory.RValue)
	}
	util.Violation("unexpected type " + x.Exp.GetTyp().String())
	return nil
}

// MapConversion mirrors `case class MapConversion(expr: Expr)(val info) extends Expr`.
type MapConversion struct {
	exprMarker
	Expr Expr
	typ Type // source eager val typ, not constructor product
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MapConversion) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MapConversion) String() string { return formatted(x) }

func NewMapConversion(expr Expr, info reporting.ParserInfo) *MapConversion {
	x := &MapConversion{sourceLazy:new(sourceSelectedNodeLazy),Expr: expr, Info: info}
	x.typ = x.computeSourceTyp() // source eager val: compute once, retaining exact result
	return x
}

// GetTyp mirrors `override val typ: Type = expr.typ match { case MapT(k, v, _) => MathMapT(k, v, Addressability.conversionResult) case t => Violation.violation(s"expected a map but got $t") }`.
func (x *MapConversion) GetTyp() Type {
	return x.typ
}

func (x *MapConversion) computeSourceTyp() Type {
	t := x.Expr.GetTyp()
	if m, ok := t.(*MapT); ok {
		return NewMathMapT(m.Keys, m.Values, theory.ConversionResult)
	}
	util.Violation("expected a map but got " + t.String())
	return nil
}

// PureFunctionCall mirrors `case class PureFunctionCall(func: FunctionProxy, args: Vector[Expr], typ: Type, reveal: Boolean)(val info) extends Expr`.
type PureFunctionCall struct {
	exprMarker
	Func *FunctionProxy
	Args []Expr
	Typ Type
	Reveal bool
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceCallArgs *sourceLiteralExprVectorOwner
}

func (x *PureFunctionCall) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PureFunctionCall) GetTyp() Type { return x.Typ }
func (x *PureFunctionCall) String() string { return formatted(x) }

func NewPureFunctionCall(func_ *FunctionProxy, args []Expr, typ Type, reveal bool, info reporting.ParserInfo) *PureFunctionCall {
	return &PureFunctionCall{sourceLazy:new(sourceSelectedNodeLazy),Func: func_, Args: args, Typ: typ, Reveal: reveal, Info: info}
}


// PureMethodCall mirrors `case class PureMethodCall(recv: Expr, meth: MethodProxy, args: Vector[Expr], typ: Type, reveal: Boolean)(val info) extends Expr`.
type PureMethodCall struct {
	exprMarker
	Recv Expr
	Meth *MethodProxy
	Args []Expr
	Typ Type
	Reveal bool
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceCallArgs *sourceLiteralExprVectorOwner
}

func (x *PureMethodCall) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PureMethodCall) GetTyp() Type { return x.Typ }
func (x *PureMethodCall) String() string { return formatted(x) }

func NewPureMethodCall(recv Expr, meth *MethodProxy, args []Expr, typ Type, reveal bool, info reporting.ParserInfo) *PureMethodCall {
	return &PureMethodCall{sourceLazy:new(sourceSelectedNodeLazy),Recv: recv, Meth: meth, Args: args, Typ: typ, Reveal: reveal, Info: info}
}


// PureClosureCall mirrors `case class PureClosureCall(closure: Expr, args: Vector[Expr], spec: ClosureSpec, typ: Type)(val info) extends Expr`.
type PureClosureCall struct {
	exprMarker
	Closure Expr
	Args []Expr
	Spec *ClosureSpec
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PureClosureCall) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PureClosureCall) GetTyp() Type { return x.Typ }
func (x *PureClosureCall) String() string { return formatted(x) }

func NewPureClosureCall(closure Expr, args []Expr, spec *ClosureSpec, typ Type, info reporting.ParserInfo) *PureClosureCall {
	return &PureClosureCall{sourceLazy:new(sourceSelectedNodeLazy),Closure: closure, Args: args, Spec: spec, Typ: typ, Info: info}
}


// DomainFunctionCall mirrors `case class DomainFunctionCall(func: DomainFuncProxy, args: Vector[Expr], typ: Type)(val info) extends Expr`.
type DomainFunctionCall struct {
	exprMarker
	Func *DomainFuncProxy
	Args []Expr
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceCallArgs *sourceLiteralExprVectorOwner
}

func (x *DomainFunctionCall) GetInfo() reporting.ParserInfo { return x.Info }
func (x *DomainFunctionCall) GetTyp() Type { return x.Typ }
func (x *DomainFunctionCall) String() string { return formatted(x) }

func NewDomainFunctionCall(func_ *DomainFuncProxy, args []Expr, typ Type, info reporting.ParserInfo) *DomainFunctionCall {
	return &DomainFunctionCall{sourceLazy:new(sourceSelectedNodeLazy),Func: func_, Args: args, Typ: typ, Info: info}
}


// Deref mirrors `case class Deref(exp: Expr, underlyingTypeExpr: Type)(val info) extends Expr with Location`.
type Deref struct {
	exprMarker
	locationMarker
	Exp Expr
	UnderlyingTypeExpr Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    typ Type // eager source val, not a product child
}

func (x *Deref) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Deref) String() string { return formatted(x) }

func NewDeref(exp Expr, underlyingTypeExpr Type, info reporting.ParserInfo) *Deref {
	if !(isPointerT(underlyingTypeExpr)) {
		panic("require failed: underlyingTypeExpr.isInstanceOf[PointerT]")
	}
	return &Deref{sourceLazy:new(sourceSelectedNodeLazy),Exp: exp, UnderlyingTypeExpr: underlyingTypeExpr, Info: info, typ:underlyingTypeExpr.(*PointerT).T}
}

// GetTyp mirrors `override val typ: Type = underlyingTypeExpr.asInstanceOf[PointerT].t`.
func (x *Deref) GetTyp() Type {
    return x.typ
}

// Ref mirrors `case class Ref(ref: Addressable, typ: PointerT)(val info) extends Expr with Location`.
type Ref struct {
	exprMarker
	locationMarker
	Ref Addressable
	Typ *PointerT
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Ref) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Ref) GetTyp() Type { return x.Typ }
func (x *Ref) String() string { return formatted(x) }

func NewRef(ref Addressable, typ *PointerT, info reporting.ParserInfo) *Ref {
	return &Ref{sourceLazy:new(sourceSelectedNodeLazy),Ref: ref, Typ: typ, Info: info}
}


// FieldRef mirrors `case class FieldRef(recv: Expr, field: Field)(val info) extends Expr with Location`.
type FieldRef struct {
	exprMarker
	locationMarker
	Recv Expr
	Field *Field
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    typ Type // eager source val, not a product child
}

func (x *FieldRef) GetInfo() reporting.ParserInfo { return x.Info }
func (x *FieldRef) String() string { return formatted(x) }

func NewFieldRef(recv Expr, field *Field, info reporting.ParserInfo) *FieldRef {
	return &FieldRef{sourceLazy:new(sourceSelectedNodeLazy),Recv: recv, Field: field, Info: info, typ:field.Typ}
}

// GetTyp mirrors `override val typ: Type = field.typ`.
func (x *FieldRef) GetTyp() Type {
    return x.typ
}

// StructUpdate mirrors `case class StructUpdate(base: Expr, field: Field, newVal: Expr)(val info) extends Expr`.
type StructUpdate struct {
	exprMarker
	Base Expr
	Field *Field
	NewVal Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    typ Type // eager source val, not a product child
}

func (x *StructUpdate) GetInfo() reporting.ParserInfo { return x.Info }
func (x *StructUpdate) String() string { return formatted(x) }

func NewStructUpdate(base Expr, field *Field, newVal Expr, info reporting.ParserInfo) *StructUpdate {
	if !(base.GetTyp().GetAddressability() == theory.Exclusive) {
		panic("require failed: base.typ.addressability == Addressability.Exclusive")
	}
	x := &StructUpdate{sourceLazy:new(sourceSelectedNodeLazy),Base: base, Field: field, NewVal: newVal, Info: info}
	x.typ = base.GetTyp()
	return x
}

// GetTyp mirrors `override val typ: Type = base.typ`.
func (x *StructUpdate) GetTyp() Type {
    return x.typ
}

// AdtDestructor mirrors `case class AdtDestructor(base: Expr, field: Field)(val info) extends Expr`.
type AdtDestructor struct {
	exprMarker
	Base Expr
	Field *Field
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *AdtDestructor) GetInfo() reporting.ParserInfo { return x.Info }
func (x *AdtDestructor) String() string { return formatted(x) }

func NewAdtDestructor(base Expr, field *Field, info reporting.ParserInfo) *AdtDestructor {
	return &AdtDestructor{sourceLazy:new(sourceSelectedNodeLazy),Base: base, Field: field, Info: info}
}

// GetTyp mirrors `override def typ: Type = field.typ`.
func (x *AdtDestructor) GetTyp() Type {
	return x.Field.Typ
}

// AdtDiscriminator mirrors `case class AdtDiscriminator(base: Expr, clause: AdtClauseProxy)(val info) extends Expr`.
type AdtDiscriminator struct {
	exprMarker
	Base Expr
	Clause *AdtClauseProxy
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *AdtDiscriminator) GetInfo() reporting.ParserInfo { return x.Info }
func (x *AdtDiscriminator) String() string { return formatted(x) }

func NewAdtDiscriminator(base Expr, clause *AdtClauseProxy, info reporting.ParserInfo) *AdtDiscriminator {
	return &AdtDiscriminator{sourceLazy:new(sourceSelectedNodeLazy),Base: base, Clause: clause, Info: info}
}

// GetTyp mirrors `override def typ: Type = BoolT(Addressability.literal)`.
func (x *AdtDiscriminator) GetTyp() Type {
	return NewBoolT(theory.Literal)
}

// Negation mirrors `case class Negation(operand: Expr)(val info) extends BoolOperation`.
type Negation struct {
	boolOperationMarker
	Operand Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Negation) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BoolOperation.
func (x *Negation) GetTyp() Type { return x.boolOperationMarker.typ }
func (x *Negation) String() string { return formatted(x) }

func NewNegation(operand Expr, info reporting.ParserInfo) *Negation {
	node := &Negation{sourceLazy:new(sourceSelectedNodeLazy),boolOperationMarker: boolOperationMarker{typ: NewBoolT(theory.RValue)}, Operand: operand, Info: info}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// EqCmp mirrors `case class EqCmp(left: Expr, right: Expr)(val info) extends BinaryExpr("==") with BoolOperation`.
type EqCmp struct {
	binaryExprMarker
	boolOperationMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("==")
}

func (x *EqCmp) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BoolOperation.
func (x *EqCmp) GetTyp() Type { return x.boolOperationMarker.typ }
func (x *EqCmp) GetLeft() Expr { return x.Left }
func (x *EqCmp) GetOperator() string { return x.Operator }
func (x *EqCmp) GetRight() Expr { return x.Right }
func (x *EqCmp) String() string { return formatted(x) }
func (*EqCmp) isExpr() {}
func (*EqCmp) isNode() {}
func (*EqCmp) isTriggerExpr() {}

func NewEqCmp(left Expr, right Expr, info reporting.ParserInfo) *EqCmp {
	node := &EqCmp{sourceLazy:new(sourceSelectedNodeLazy),boolOperationMarker: boolOperationMarker{typ: NewBoolT(theory.RValue)}, Left: left, Right: right, Info: info, Operator: "=="}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// UneqCmp mirrors `case class UneqCmp(left: Expr, right: Expr)(val info) extends BinaryExpr("!=") with BoolOperation`.
type UneqCmp struct {
	binaryExprMarker
	boolOperationMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("!=")
}

func (x *UneqCmp) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BoolOperation.
func (x *UneqCmp) GetTyp() Type { return x.boolOperationMarker.typ }
func (x *UneqCmp) GetLeft() Expr { return x.Left }
func (x *UneqCmp) GetOperator() string { return x.Operator }
func (x *UneqCmp) GetRight() Expr { return x.Right }
func (x *UneqCmp) String() string { return formatted(x) }
func (*UneqCmp) isExpr() {}
func (*UneqCmp) isNode() {}
func (*UneqCmp) isTriggerExpr() {}

func NewUneqCmp(left Expr, right Expr, info reporting.ParserInfo) *UneqCmp {
	node := &UneqCmp{sourceLazy:new(sourceSelectedNodeLazy),boolOperationMarker: boolOperationMarker{typ: NewBoolT(theory.RValue)}, Left: left, Right: right, Info: info, Operator: "!="}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// GhostEqCmp mirrors `case class GhostEqCmp(left: Expr, right: Expr)(val info) extends BinaryExpr("===") with BoolOperation`.
type GhostEqCmp struct {
	binaryExprMarker
	boolOperationMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("===")
}

func (x *GhostEqCmp) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BoolOperation.
func (x *GhostEqCmp) GetTyp() Type { return x.boolOperationMarker.typ }
func (x *GhostEqCmp) GetLeft() Expr { return x.Left }
func (x *GhostEqCmp) GetOperator() string { return x.Operator }
func (x *GhostEqCmp) GetRight() Expr { return x.Right }
func (x *GhostEqCmp) String() string { return formatted(x) }
func (*GhostEqCmp) isExpr() {}
func (*GhostEqCmp) isNode() {}
func (*GhostEqCmp) isTriggerExpr() {}

func NewGhostEqCmp(left Expr, right Expr, info reporting.ParserInfo) *GhostEqCmp {
	node := &GhostEqCmp{sourceLazy:new(sourceSelectedNodeLazy),boolOperationMarker: boolOperationMarker{typ: NewBoolT(theory.RValue)}, Left: left, Right: right, Info: info, Operator: "==="}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// GhostUneqCmp mirrors `case class GhostUneqCmp(left: Expr, right: Expr)(val info) extends BinaryExpr("!==") with BoolOperation`.
type GhostUneqCmp struct {
	binaryExprMarker
	boolOperationMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("!==")
}

func (x *GhostUneqCmp) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BoolOperation.
func (x *GhostUneqCmp) GetTyp() Type { return x.boolOperationMarker.typ }
func (x *GhostUneqCmp) GetLeft() Expr { return x.Left }
func (x *GhostUneqCmp) GetOperator() string { return x.Operator }
func (x *GhostUneqCmp) GetRight() Expr { return x.Right }
func (x *GhostUneqCmp) String() string { return formatted(x) }
func (*GhostUneqCmp) isExpr() {}
func (*GhostUneqCmp) isNode() {}
func (*GhostUneqCmp) isTriggerExpr() {}

func NewGhostUneqCmp(left Expr, right Expr, info reporting.ParserInfo) *GhostUneqCmp {
	node := &GhostUneqCmp{sourceLazy:new(sourceSelectedNodeLazy),boolOperationMarker: boolOperationMarker{typ: NewBoolT(theory.RValue)}, Left: left, Right: right, Info: info, Operator: "!=="}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// LessCmp mirrors `case class LessCmp(left: Expr, right: Expr)(val info) extends BinaryExpr("<" ) with BoolOperation`.
type LessCmp struct {
	binaryExprMarker
	boolOperationMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("<")
}

func (x *LessCmp) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BoolOperation.
func (x *LessCmp) GetTyp() Type { return x.boolOperationMarker.typ }
func (x *LessCmp) GetLeft() Expr { return x.Left }
func (x *LessCmp) GetOperator() string { return x.Operator }
func (x *LessCmp) GetRight() Expr { return x.Right }
func (x *LessCmp) String() string { return formatted(x) }
func (*LessCmp) isExpr() {}
func (*LessCmp) isNode() {}
func (*LessCmp) isTriggerExpr() {}

func NewLessCmp(left Expr, right Expr, info reporting.ParserInfo) *LessCmp {
	node := &LessCmp{sourceLazy:new(sourceSelectedNodeLazy),boolOperationMarker: boolOperationMarker{typ: NewBoolT(theory.RValue)}, Left: left, Right: right, Info: info, Operator: "<"}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// AtMostCmp mirrors `case class AtMostCmp(left: Expr, right: Expr)(val info) extends BinaryExpr("<=") with BoolOperation`.
type AtMostCmp struct {
	binaryExprMarker
	boolOperationMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("<=")
}

func (x *AtMostCmp) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BoolOperation.
func (x *AtMostCmp) GetTyp() Type { return x.boolOperationMarker.typ }
func (x *AtMostCmp) GetLeft() Expr { return x.Left }
func (x *AtMostCmp) GetOperator() string { return x.Operator }
func (x *AtMostCmp) GetRight() Expr { return x.Right }
func (x *AtMostCmp) String() string { return formatted(x) }
func (*AtMostCmp) isExpr() {}
func (*AtMostCmp) isNode() {}
func (*AtMostCmp) isTriggerExpr() {}

func NewAtMostCmp(left Expr, right Expr, info reporting.ParserInfo) *AtMostCmp {
	node := &AtMostCmp{sourceLazy:new(sourceSelectedNodeLazy),boolOperationMarker: boolOperationMarker{typ: NewBoolT(theory.RValue)}, Left: left, Right: right, Info: info, Operator: "<="}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// GreaterCmp mirrors `case class GreaterCmp(left: Expr, right: Expr)(val info) extends BinaryExpr(">" ) with BoolOperation`.
type GreaterCmp struct {
	binaryExprMarker
	boolOperationMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr(">")
}

func (x *GreaterCmp) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BoolOperation.
func (x *GreaterCmp) GetTyp() Type { return x.boolOperationMarker.typ }
func (x *GreaterCmp) GetLeft() Expr { return x.Left }
func (x *GreaterCmp) GetOperator() string { return x.Operator }
func (x *GreaterCmp) GetRight() Expr { return x.Right }
func (x *GreaterCmp) String() string { return formatted(x) }
func (*GreaterCmp) isExpr() {}
func (*GreaterCmp) isNode() {}
func (*GreaterCmp) isTriggerExpr() {}

func NewGreaterCmp(left Expr, right Expr, info reporting.ParserInfo) *GreaterCmp {
	node := &GreaterCmp{sourceLazy:new(sourceSelectedNodeLazy),boolOperationMarker: boolOperationMarker{typ: NewBoolT(theory.RValue)}, Left: left, Right: right, Info: info, Operator: ">"}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// AtLeastCmp mirrors `case class AtLeastCmp(left: Expr, right: Expr)(val info) extends BinaryExpr(">=") with BoolOperation`.
type AtLeastCmp struct {
	binaryExprMarker
	boolOperationMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr(">=")
}

func (x *AtLeastCmp) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BoolOperation.
func (x *AtLeastCmp) GetTyp() Type { return x.boolOperationMarker.typ }
func (x *AtLeastCmp) GetLeft() Expr { return x.Left }
func (x *AtLeastCmp) GetOperator() string { return x.Operator }
func (x *AtLeastCmp) GetRight() Expr { return x.Right }
func (x *AtLeastCmp) String() string { return formatted(x) }
func (*AtLeastCmp) isExpr() {}
func (*AtLeastCmp) isNode() {}
func (*AtLeastCmp) isTriggerExpr() {}

func NewAtLeastCmp(left Expr, right Expr, info reporting.ParserInfo) *AtLeastCmp {
	node := &AtLeastCmp{sourceLazy:new(sourceSelectedNodeLazy),boolOperationMarker: boolOperationMarker{typ: NewBoolT(theory.RValue)}, Left: left, Right: right, Info: info, Operator: ">="}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// And mirrors `case class And(left: Expr, right: Expr)(val info) extends BinaryExpr("&&") with BoolOperation`.
type And struct {
	binaryExprMarker
	boolOperationMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("&&")
}

func (x *And) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BoolOperation.
func (x *And) GetTyp() Type { return x.boolOperationMarker.typ }
func (x *And) GetLeft() Expr { return x.Left }
func (x *And) GetOperator() string { return x.Operator }
func (x *And) GetRight() Expr { return x.Right }
func (x *And) String() string { return formatted(x) }
func (*And) isExpr() {}
func (*And) isNode() {}
func (*And) isTriggerExpr() {}

func NewAnd(left Expr, right Expr, info reporting.ParserInfo) *And {
	node := &And{sourceLazy:new(sourceSelectedNodeLazy),boolOperationMarker: boolOperationMarker{typ: NewBoolT(theory.RValue)}, Left: left, Right: right, Info: info, Operator: "&&"}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// Or mirrors `case class Or(left: Expr, right: Expr)(val info) extends BinaryExpr("||") with BoolOperation`.
type Or struct {
	binaryExprMarker
	boolOperationMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryExpr("||")
}

func (x *Or) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BoolOperation.
func (x *Or) GetTyp() Type { return x.boolOperationMarker.typ }
func (x *Or) GetLeft() Expr { return x.Left }
func (x *Or) GetOperator() string { return x.Operator }
func (x *Or) GetRight() Expr { return x.Right }
func (x *Or) String() string { return formatted(x) }
func (*Or) isExpr() {}
func (*Or) isNode() {}
func (*Or) isTriggerExpr() {}

func NewOr(left Expr, right Expr, info reporting.ParserInfo) *Or {
	node := &Or{sourceLazy:new(sourceSelectedNodeLazy),boolOperationMarker: boolOperationMarker{typ: NewBoolT(theory.RValue)}, Left: left, Right: right, Info: info, Operator: "||"}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// Add mirrors `case class Add(left: Expr, right: Expr)(val info) extends BinaryIntExpr("+")`.
type Add struct {
	binaryIntExprMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryIntExpr("+")
}

func (x *Add) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BinaryIntExpr.
func (x *Add) GetTyp() Type { return binaryIntExprTyp(x) }
func (x *Add) GetLeft() Expr { return x.Left }
func (x *Add) GetOperator() string { return x.Operator }
func (x *Add) GetRight() Expr { return x.Right }
func (x *Add) String() string { return formatted(x) }

func NewAdd(left Expr, right Expr, info reporting.ParserInfo) *Add {
	node := &Add{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "+"}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// Sub mirrors `case class Sub(left: Expr, right: Expr)(val info) extends BinaryIntExpr("-")`.
type Sub struct {
	binaryIntExprMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryIntExpr("-")
}

func (x *Sub) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BinaryIntExpr.
func (x *Sub) GetTyp() Type { return binaryIntExprTyp(x) }
func (x *Sub) GetLeft() Expr { return x.Left }
func (x *Sub) GetOperator() string { return x.Operator }
func (x *Sub) GetRight() Expr { return x.Right }
func (x *Sub) String() string { return formatted(x) }

func NewSub(left Expr, right Expr, info reporting.ParserInfo) *Sub {
	node := &Sub{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "-"}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// Mul mirrors `case class Mul(left: Expr, right: Expr)(val info) extends BinaryIntExpr("*")`.
type Mul struct {
	binaryIntExprMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryIntExpr("*")
}

func (x *Mul) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BinaryIntExpr.
func (x *Mul) GetTyp() Type { return binaryIntExprTyp(x) }
func (x *Mul) GetLeft() Expr { return x.Left }
func (x *Mul) GetOperator() string { return x.Operator }
func (x *Mul) GetRight() Expr { return x.Right }
func (x *Mul) String() string { return formatted(x) }

func NewMul(left Expr, right Expr, info reporting.ParserInfo) *Mul {
	node := &Mul{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "*"}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// Mod mirrors `case class Mod(left: Expr, right: Expr)(val info) extends BinaryIntExpr("%")`.
type Mod struct {
	binaryIntExprMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryIntExpr("%")
}

func (x *Mod) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BinaryIntExpr.
func (x *Mod) GetTyp() Type { return binaryIntExprTyp(x) }
func (x *Mod) GetLeft() Expr { return x.Left }
func (x *Mod) GetOperator() string { return x.Operator }
func (x *Mod) GetRight() Expr { return x.Right }
func (x *Mod) String() string { return formatted(x) }

func NewMod(left Expr, right Expr, info reporting.ParserInfo) *Mod {
	node := &Mod{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "%"}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// Div mirrors `case class Div(left: Expr, right: Expr)(val info) extends BinaryIntExpr("/")`.
type Div struct {
	binaryIntExprMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryIntExpr("/")
}

func (x *Div) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BinaryIntExpr.
func (x *Div) GetTyp() Type { return binaryIntExprTyp(x) }
func (x *Div) GetLeft() Expr { return x.Left }
func (x *Div) GetOperator() string { return x.Operator }
func (x *Div) GetRight() Expr { return x.Right }
func (x *Div) String() string { return formatted(x) }

func NewDiv(left Expr, right Expr, info reporting.ParserInfo) *Div {
	node := &Div{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "/"}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// BitAnd mirrors `case class BitAnd(left: Expr, right: Expr)(val info) extends BinaryIntExpr("&")`.
type BitAnd struct {
	binaryIntExprMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryIntExpr("&")
}

func (x *BitAnd) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BinaryIntExpr.
func (x *BitAnd) GetTyp() Type { return binaryIntExprTyp(x) }
func (x *BitAnd) GetLeft() Expr { return x.Left }
func (x *BitAnd) GetOperator() string { return x.Operator }
func (x *BitAnd) GetRight() Expr { return x.Right }
func (x *BitAnd) String() string { return formatted(x) }

func NewBitAnd(left Expr, right Expr, info reporting.ParserInfo) *BitAnd {
	return &BitAnd{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "&"}
}


// BitOr mirrors `case class BitOr(left: Expr, right: Expr)(val info) extends BinaryIntExpr("|")`.
type BitOr struct {
	binaryIntExprMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryIntExpr("|")
}

func (x *BitOr) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BinaryIntExpr.
func (x *BitOr) GetTyp() Type { return binaryIntExprTyp(x) }
func (x *BitOr) GetLeft() Expr { return x.Left }
func (x *BitOr) GetOperator() string { return x.Operator }
func (x *BitOr) GetRight() Expr { return x.Right }
func (x *BitOr) String() string { return formatted(x) }

func NewBitOr(left Expr, right Expr, info reporting.ParserInfo) *BitOr {
	return &BitOr{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "|"}
}


// BitXor mirrors `case class BitXor(left: Expr, right: Expr)(val info) extends BinaryIntExpr("^")`.
type BitXor struct {
	binaryIntExprMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryIntExpr("^")
}

func (x *BitXor) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BinaryIntExpr.
func (x *BitXor) GetTyp() Type { return binaryIntExprTyp(x) }
func (x *BitXor) GetLeft() Expr { return x.Left }
func (x *BitXor) GetOperator() string { return x.Operator }
func (x *BitXor) GetRight() Expr { return x.Right }
func (x *BitXor) String() string { return formatted(x) }

func NewBitXor(left Expr, right Expr, info reporting.ParserInfo) *BitXor {
	return &BitXor{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "^"}
}


// BitClear mirrors `case class BitClear(left: Expr, right: Expr)(val info) extends BinaryIntExpr("&^")`.
type BitClear struct {
	binaryIntExprMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryIntExpr("&^")
}

func (x *BitClear) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from BinaryIntExpr.
func (x *BitClear) GetTyp() Type { return binaryIntExprTyp(x) }
func (x *BitClear) GetLeft() Expr { return x.Left }
func (x *BitClear) GetOperator() string { return x.Operator }
func (x *BitClear) GetRight() Expr { return x.Right }
func (x *BitClear) String() string { return formatted(x) }

func NewBitClear(left Expr, right Expr, info reporting.ParserInfo) *BitClear {
	return &BitClear{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "&^"}
}


// ShiftLeft mirrors `case class ShiftLeft(left: Expr, right: Expr)(val info) extends BinaryIntExpr("<<")`.
type ShiftLeft struct {
	binaryIntExprMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryIntExpr("<<")
    typ Type // actual eager source val, not a product child
}

func (x *ShiftLeft) GetInfo() reporting.ParserInfo { return x.Info }
func (x *ShiftLeft) GetLeft() Expr { return x.Left }
func (x *ShiftLeft) GetOperator() string { return x.Operator }
func (x *ShiftLeft) GetRight() Expr { return x.Right }
func (x *ShiftLeft) String() string { return formatted(x) }

func NewShiftLeft(left Expr, right Expr, info reporting.ParserInfo) *ShiftLeft {
	x := &ShiftLeft{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: "<<"}
	x.typ = x.Left.GetTyp() // source eager val retains exact left.typ occurrence
	return x
}

// GetTyp mirrors `override val typ: Type = left.typ`.
func (x *ShiftLeft) GetTyp() Type {
	return x.typ
}

// ShiftRight mirrors `case class ShiftRight(left: Expr, right: Expr)(val info) extends BinaryIntExpr(">>")`.
type ShiftRight struct {
	binaryIntExprMarker
	Left Expr
	Right Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
	Operator string // trait parameter BinaryIntExpr(">>")
    typ Type // actual eager source val, not a product child
}

func (x *ShiftRight) GetInfo() reporting.ParserInfo { return x.Info }
func (x *ShiftRight) GetLeft() Expr { return x.Left }
func (x *ShiftRight) GetOperator() string { return x.Operator }
func (x *ShiftRight) GetRight() Expr { return x.Right }
func (x *ShiftRight) String() string { return formatted(x) }

func NewShiftRight(left Expr, right Expr, info reporting.ParserInfo) *ShiftRight {
	x := &ShiftRight{sourceLazy:new(sourceSelectedNodeLazy),Left: left, Right: right, Info: info, Operator: ">>"}
	x.typ = x.Left.GetTyp() // source eager val retains exact left.typ occurrence
	return x
}

// GetTyp mirrors `override val typ: Type = left.typ`.
func (x *ShiftRight) GetTyp() Type {
	return x.typ
}

// BitNeg mirrors `case class BitNeg(op: Expr)(val info) extends IntOperation`.
type BitNeg struct {
	intOperationMarker
	Op Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *BitNeg) GetInfo() reporting.ParserInfo { return x.Info }
// GetTyp is inherited from IntOperation.
func (x *BitNeg) GetTyp() Type { return NewIntT(theory.RValue, util.UnboundedInteger) }
func (x *BitNeg) String() string { return formatted(x) }

func NewBitNeg(op Expr, info reporting.ParserInfo) *BitNeg {
	return &BitNeg{sourceLazy:new(sourceSelectedNodeLazy),Op: op, Info: info}
}


// Conversion mirrors `case class Conversion(newType: Type, expr: Expr)(val info) extends Expr`.
type Conversion struct {
	exprMarker
	NewType Type
	Expr Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Conversion) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Conversion) String() string { return formatted(x) }

func NewConversion(newType Type, expr Expr, info reporting.ParserInfo) *Conversion {
	return &Conversion{sourceLazy:new(sourceSelectedNodeLazy),NewType: newType, Expr: expr, Info: info}
}

// GetTyp mirrors `override def typ: Type = newType`.
func (x *Conversion) GetTyp() Type {
	return x.NewType
}

// EffectfulConversion mirrors `case class EffectfulConversion(target: LocalVar, newType: Type, expr: Expr)(val info) extends Stmt`.
type EffectfulConversion struct {
	stmtMarker
	Target *LocalVar
	NewType Type
	Expr Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *EffectfulConversion) GetInfo() reporting.ParserInfo { return x.Info }
func (x *EffectfulConversion) String() string { return formatted(x) }

func NewEffectfulConversion(target *LocalVar, newType Type, expr Expr, info reporting.ParserInfo) *EffectfulConversion {
	return &EffectfulConversion{sourceLazy:new(sourceSelectedNodeLazy),Target: target, NewType: newType, Expr: expr, Info: info}
}


// Receive mirrors `case class Receive(channel: Expr, recvChannel: MPredicateProxy, recvGivenPerm: MethodProxy, recvGotPerm: MethodProxy)(val info) extends Expr`.
type Receive struct {
	exprMarker
	Channel Expr
	RecvChannel *MPredicateProxy
	RecvGivenPerm *MethodProxy
	RecvGotPerm *MethodProxy
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Receive) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Receive) String() string { return formatted(x) }

func NewReceive(
	channel Expr,
	recvChannel *MPredicateProxy,
	recvGivenPerm *MethodProxy,
	recvGotPerm *MethodProxy,
	info reporting.ParserInfo,
) *Receive {
	if !(isChannelT(channel.GetTyp())) {
		panic("require failed: channel.typ.isInstanceOf[ChannelT]")
	}
	return &Receive{sourceLazy:new(sourceSelectedNodeLazy),Channel: channel, RecvChannel: recvChannel, RecvGivenPerm: recvGivenPerm, RecvGotPerm: recvGotPerm, Info: info}
}

// GetTyp mirrors `override def typ: Type = channel.typ.asInstanceOf[ChannelT].elem`.
func (x *Receive) GetTyp() Type {
	return x.Channel.GetTyp().(*ChannelT).Elem
}

// DfltVal mirrors `case class DfltVal(typ: Type)(val info) extends Expr`.
type DfltVal struct {
	exprMarker
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *DfltVal) GetInfo() reporting.ParserInfo { return x.Info }
func (x *DfltVal) GetTyp() Type { return x.Typ }
func (x *DfltVal) String() string { return formatted(x) }

func NewDfltVal(typ Type, info reporting.ParserInfo) *DfltVal {
	node := &DfltVal{sourceLazy:new(sourceSelectedNodeLazy),Typ: typ, Info: info}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// IntLit mirrors `case class IntLit(v: BigInt, kind: IntegerKind, base: NumBase)(val info) extends Lit`.
type IntLit struct {
	litMarker
	V *big.Int
	Kind util.IntegerKind
	Base util.NumBase
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *IntLit) GetInfo() reporting.ParserInfo { return x.Info }
func (x *IntLit) String() string { return formatted(x) }

func NewIntLit(v *big.Int, kind util.IntegerKind, base util.NumBase, info reporting.ParserInfo) *IntLit {
	node := &IntLit{sourceLazy:new(sourceSelectedNodeLazy),V: v, Kind: kind, Base: base, Info: info}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}

// GetTyp mirrors `override def typ: Type = IntT(Addressability.literal, kind)`.
func (x *IntLit) GetTyp() Type {
	return NewIntT(theory.Literal, x.Kind)
}

// PermLit mirrors `case class PermLit(dividend: BigInt, divisor: BigInt)(val info) extends Lit with Permission`.
type PermLit struct {
	litMarker
	permissionMarker
	Dividend *big.Int
	Divisor *big.Int
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *PermLit) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PermLit) String() string { return formatted(x) }
func (*PermLit) isExpr() {}
func (*PermLit) isNode() {}
func (*PermLit) isTriggerExpr() {}

func NewPermLit(dividend *big.Int, divisor *big.Int, info reporting.ParserInfo) *PermLit {
	if !(divisor.Sign() != 0) {
		panic("require failed: divisor != 0")
	}
	node := &PermLit{sourceLazy:new(sourceSelectedNodeLazy),Dividend: dividend, Divisor: divisor, Info: info}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}

// GetTyp mirrors `override def typ: Type = PermissionT(Addressability.literal)`.
func (x *PermLit) GetTyp() Type {
	return NewPermissionT(theory.Literal)
}

// BoolLit mirrors `case class BoolLit(b: Boolean)(val info) extends Lit`.
type BoolLit struct {
	litMarker
	B bool
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *BoolLit) GetInfo() reporting.ParserInfo { return x.Info }
func (x *BoolLit) String() string { return formatted(x) }

func NewBoolLit(b bool, info reporting.ParserInfo) *BoolLit {
	node := &BoolLit{sourceLazy:new(sourceSelectedNodeLazy),B: b, Info: info}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}

// GetTyp mirrors `override def typ: Type = BoolT(Addressability.literal)`.
func (x *BoolLit) GetTyp() Type {
	return NewBoolT(theory.Literal)
}

// StringLit mirrors `case class StringLit(s: GoString)(val info) extends Lit`.
type StringLit struct {
	litMarker
	S util.GoString
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *StringLit) GetInfo() reporting.ParserInfo { return x.Info }
func (x *StringLit) String() string { return formatted(x) }

func NewStringLit(s util.GoString, info reporting.ParserInfo) *StringLit {
	node := &StringLit{sourceLazy:new(sourceSelectedNodeLazy),S: s, Info: info}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}

// GetTyp mirrors `override def typ: Type = StringT(Addressability.literal)`.
func (x *StringLit) GetTyp() Type {
	return NewStringT(theory.Literal)
}

// NilLit mirrors `case class NilLit(typ: Type)(val info) extends Lit`.
type NilLit struct {
	litMarker
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *NilLit) GetInfo() reporting.ParserInfo { return x.Info }
func (x *NilLit) GetTyp() Type { return x.Typ }
func (x *NilLit) String() string { return formatted(x) }

func NewNilLit(typ Type, info reporting.ParserInfo) *NilLit {
	node := &NilLit{sourceLazy:new(sourceSelectedNodeLazy),Typ: typ, Info: info}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// FunctionLit mirrors `case class FunctionLit(name: FunctionLitProxy, args: Vector[Parameter.In], captured: Vector[(Expr, Parameter.In)], results: Vector[Parameter.Out], pres: Vector[Assertion], posts: Vector[Assertion], terminationMeasures: Vector[TerminationMeasure], backendAnnotations: Vector[BackendAnnotation], body: Option[MethodBody])(val info) extends FunctionLitLike`.
type FunctionLit struct {
	functionLitLikeMarker
	Name *FunctionLitProxy
	Args []*ParameterIn
	Captured []struct{ F0 Expr; F1 *ParameterIn }
	Results []*ParameterOut
	Pres []Assertion
	Posts []Assertion
	TerminationMeasures []TerminationMeasure
	BackendAnnotations []*util.BackendAnnotation
	Body *MethodBody
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourceImpureMember *sourceImpureMemberOwner
    sourceCapturedAliases *sourceFunctionLitCaptureOwner
}

func (x *FunctionLit) GetInfo() reporting.ParserInfo { return x.Info }
func (x *FunctionLit) GetArgs() []*ParameterIn { return x.Args }
func (x *FunctionLit) GetResults() []*ParameterOut { return x.Results }
func (x *FunctionLit) GetPres() []Assertion { return x.Pres }
func (x *FunctionLit) GetPosts() []Assertion { return x.Posts }
func (x *FunctionLit) GetTerminationMeasures() []TerminationMeasure { return x.TerminationMeasures }
func (x *FunctionLit) GetBackendAnnotations() []*util.BackendAnnotation { return x.BackendAnnotations }
func (x *FunctionLit) GetName() *FunctionLitProxy { return x.Name }
func (x *FunctionLit) GetCaptured() []struct{ F0 Expr; F1 *ParameterIn } { return x.Captured }
func (x *FunctionLit) String() string { return formatted(x) }

func NewFunctionLit(
	name *FunctionLitProxy,
	args []*ParameterIn,
	captured []struct{ F0 Expr; F1 *ParameterIn },
	results []*ParameterOut,
	pres []Assertion,
	posts []Assertion,
	terminationMeasures []TerminationMeasure,
	backendAnnotations []*util.BackendAnnotation,
	body *MethodBody,
	info reporting.ParserInfo,
) *FunctionLit {
	return &FunctionLit{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Args: args, Captured: captured, Results: results, Pres: pres, Posts: posts, TerminationMeasures: terminationMeasures, BackendAnnotations: backendAnnotations, Body: body, Info: info}
}

// GetTyp mirrors `override def typ: Type = FunctionT(args.map(_.typ), results.map(_.typ), Addressability.literal)`.
func (x *FunctionLit) GetTyp() Type {
    if x.ScopedSourceImpureMarked(){
        f,_,known:=x.ScopedSourceImpureFunctionLitFields();if !known{panic(sourceDesugarResultVectorUnavailable{})}
        args:=sourceParameterTypes(f.Args)
        results:=sourceParameterTypes(f.Results)
        return NewSourceFunctionT(args,results,theory.Literal)
    }
	return NewFunctionT(typesOf(x.Args), typesOf(x.Results), theory.Literal)
}

// PureFunctionLit mirrors `case class PureFunctionLit(name: FunctionLitProxy, args: Vector[Parameter.In], captured: Vector[(Expr, Parameter.In)], results: Vector[Parameter.Out], pres: Vector[Assertion], posts: Vector[Assertion], terminationMeasures: Vector[TerminationMeasure], backendAnnotations: Vector[BackendAnnotation], body: Option[Expr])(val info) extends FunctionLitLike`.
type PureFunctionLit struct {
	functionLitLikeMarker
	Name *FunctionLitProxy
	Args []*ParameterIn
	Captured []struct{ F0 Expr; F1 *ParameterIn }
	Results []*ParameterOut
	Pres []Assertion
	Posts []Assertion
	TerminationMeasures []TerminationMeasure
	BackendAnnotations []*util.BackendAnnotation
	Body ExprOpt
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    sourcePureMember *sourcePureMemberOwner
}

func (x *PureFunctionLit) GetInfo() reporting.ParserInfo { return x.Info }
func (x *PureFunctionLit) GetArgs() []*ParameterIn { return x.Args }
func (x *PureFunctionLit) GetResults() []*ParameterOut { return x.Results }
func (x *PureFunctionLit) GetPres() []Assertion { return x.Pres }
func (x *PureFunctionLit) GetPosts() []Assertion { return x.Posts }
func (x *PureFunctionLit) GetTerminationMeasures() []TerminationMeasure { return x.TerminationMeasures }
func (x *PureFunctionLit) GetBackendAnnotations() []*util.BackendAnnotation { return x.BackendAnnotations }
func (x *PureFunctionLit) GetName() *FunctionLitProxy { return x.Name }
func (x *PureFunctionLit) GetCaptured() []struct{ F0 Expr; F1 *ParameterIn } { return x.Captured }
func (x *PureFunctionLit) String() string { return formatted(x) }

func NewPureFunctionLit(
	name *FunctionLitProxy,
	args []*ParameterIn,
	captured []struct{ F0 Expr; F1 *ParameterIn },
	results []*ParameterOut,
	pres []Assertion,
	posts []Assertion,
	terminationMeasures []TerminationMeasure,
	backendAnnotations []*util.BackendAnnotation,
	body ExprOpt,
	info reporting.ParserInfo,
) *PureFunctionLit {
	if !(len(results) <= 1) {
		panic("require failed: results.size <= 1")
	}
	return &PureFunctionLit{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Args: args, Captured: captured, Results: results, Pres: pres, Posts: posts, TerminationMeasures: terminationMeasures, BackendAnnotations: backendAnnotations, Body: body, Info: info}
}

// GetTyp mirrors `override def typ: Type = FunctionT(args.map(_.typ), results.map(_.typ), Addressability.literal)`.
func (x *PureFunctionLit) GetTyp() Type {
    if x.ScopedSourcePureMarked(){
        f,_,known:=x.ScopedSourcePureFunctionLitFields();if !known{panic(sourceDesugarResultVectorUnavailable{})}
        args:=sourceParameterTypes(f.Args)
        results:=sourceParameterTypes(f.Results)
        return NewSourceFunctionT(args,results,theory.Literal)
    }
	return NewFunctionT(typesOf(x.Args), typesOf(x.Results), theory.Literal)
}

// ClosureImplements mirrors `case class ClosureImplements(closure: Expr, spec: ClosureSpec)(val info) extends Expr`.
type ClosureImplements struct {
	exprMarker
	Closure Expr
	Spec *ClosureSpec
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *ClosureImplements) GetInfo() reporting.ParserInfo { return x.Info }
func (x *ClosureImplements) String() string { return formatted(x) }

func NewClosureImplements(closure Expr, spec *ClosureSpec, info reporting.ParserInfo) *ClosureImplements {
	return &ClosureImplements{sourceLazy:new(sourceSelectedNodeLazy),Closure: closure, Spec: spec, Info: info}
}

// GetTyp mirrors `override def typ: Type = BoolT(Addressability.rValue)`.
func (x *ClosureImplements) GetTyp() Type {
	return NewBoolT(theory.RValue)
}

// ClosureSpec mirrors `case class ClosureSpec(func: FunctionMemberOrLitProxy, params: Map[Int, Expr])(val info) extends Node`.
type ClosureSpec struct {
    nodeMarker
    Func FunctionMemberOrLitProxy
    Params SourceClosureParamMap
    Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    paramValues *sourceInternalLazyCell[[]ExprOpt]
}

func (x *ClosureSpec) GetInfo() reporting.ParserInfo { return x.Info }
func (x *ClosureSpec) String() string { return formatted(x) }
func NewClosureSpec(func_ FunctionMemberOrLitProxy, params SourceClosureParamMap, info reporting.ParserInfo) *ClosureSpec {
    if !params.Valid(){panic("source ClosureSpec parameter Map unavailable")}
    return &ClosureSpec{sourceLazy:new(sourceSelectedNodeLazy),Func:func_,Params:params,Info:info,paramValues:new(sourceInternalLazyCell[[]ExprOpt])}
}

// Source lazy val computes once on this retained constructor occurrence.
// Return a fresh read-only-use native slice projection, not the private
// published slice's mutable backing store or a source Vector identity.
func (x *ClosureSpec) ParamValues() []ExprOpt {
    values:=x.paramValues.get(&x.sourceLazy.monitor,func()[]ExprOpt{
        if x.Params.Len()==0{return []ExprOpt{}}
        entries:=x.Params.SourceEntries()
        last:=entries[0].Index
        for _,entry:=range entries[1:]{if entry.Index>last{last=entry.Index}}
        if last<1{return []ExprOpt{}}
        out:=make([]ExprOpt,int(last))
        for i:=range out{
            exp,found:=x.Params.GetAt(i+1)
            out[i]=ExprOpt{Value:exp,Defined:found}
        }
        return out
    })
    return slices.Clone(values)
}

// SpecImplementationProof mirrors `case class SpecImplementationProof(closure: Expr, spec: ClosureSpec, body: Block, pres: Vector[Assertion], posts: Vector[Assertion])(val info) extends Stmt`.
type SpecImplementationProof struct {
	stmtMarker
	Closure Expr
	Spec *ClosureSpec
	Body *Block
	Pres []Assertion
	Posts []Assertion
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *SpecImplementationProof) GetInfo() reporting.ParserInfo { return x.Info }
func (x *SpecImplementationProof) String() string { return formatted(x) }

func NewSpecImplementationProof(closure Expr, spec *ClosureSpec, body *Block, pres []Assertion, posts []Assertion, info reporting.ParserInfo) *SpecImplementationProof {
	return &SpecImplementationProof{sourceLazy:new(sourceSelectedNodeLazy),Closure: closure, Spec: spec, Body: body, Pres: pres, Posts: posts, Info: info}
}


// ClosureObject mirrors `case class ClosureObject(func: FunctionLitProxy, typ: Type)(val info) extends Expr`.
type ClosureObject struct {
	exprMarker
	Func *FunctionLitProxy
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *ClosureObject) GetInfo() reporting.ParserInfo { return x.Info }
func (x *ClosureObject) GetTyp() Type { return x.Typ }
func (x *ClosureObject) String() string { return formatted(x) }

func NewClosureObject(func_ *FunctionLitProxy, typ Type, info reporting.ParserInfo) *ClosureObject {
	return &ClosureObject{sourceLazy:new(sourceSelectedNodeLazy),Func: func_, Typ: typ, Info: info}
}


// FunctionObject mirrors `case class FunctionObject(func: FunctionProxy, typ: Type)(val info) extends Expr`.
type FunctionObject struct {
	exprMarker
	Func *FunctionProxy
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *FunctionObject) GetInfo() reporting.ParserInfo { return x.Info }
func (x *FunctionObject) GetTyp() Type { return x.Typ }
func (x *FunctionObject) String() string { return formatted(x) }

func NewFunctionObject(func_ *FunctionProxy, typ Type, info reporting.ParserInfo) *FunctionObject {
	return &FunctionObject{sourceLazy:new(sourceSelectedNodeLazy),Func: func_, Typ: typ, Info: info}
}


// MethodObject mirrors `case class MethodObject(recv: Expr, meth: MethodProxy, typ: Type)(val info) extends Expr`.
type MethodObject struct {
	exprMarker
	Recv Expr
	Meth *MethodProxy
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MethodObject) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MethodObject) GetTyp() Type { return x.Typ }
func (x *MethodObject) String() string { return formatted(x) }

func NewMethodObject(recv Expr, meth *MethodProxy, typ Type, info reporting.ParserInfo) *MethodObject {
	return &MethodObject{sourceLazy:new(sourceSelectedNodeLazy),Recv: recv, Meth: meth, Typ: typ, Info: info}
}


// Slice mirrors `case class Slice(base: Expr, low: Expr, high: Expr, max: Option[Expr], baseUnderlyingType: Type)(val info) extends Expr`.
type Slice struct {
	exprMarker
	Base Expr
	Low Expr
	High Expr
	Max ExprOpt
	BaseUnderlyingType Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *Slice) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Slice) String() string { return formatted(x) }

func NewSlice(base Expr, low Expr, high Expr, max ExprOpt, baseUnderlyingType Type, info reporting.ParserInfo) *Slice {
	return &Slice{sourceLazy:new(sourceSelectedNodeLazy),Base: base, Low: low, High: high, Max: max, BaseUnderlyingType: baseUnderlyingType, Info: info}
}

// GetTyp mirrors `override def typ: Type = baseUnderlyingType match { case t: ArrayT => SliceT(t.elems, Addressability.sliceElement) case _: SliceT | _: StringT => base.typ case PointerT(t: ArrayT, _) => SliceT(t.elems, Addressability.sliceElement) case t => Violation.violation(s"expected an array, slice or string type, but got $t") }`.
func (x *Slice) GetTyp() Type {
	switch t := x.BaseUnderlyingType.(type) {
	case *ArrayT:
		return NewSliceT(t.Elems, theory.SliceElement)
	case *SliceT, *StringT:
		return x.Base.GetTyp()
	case *PointerT:
		if a, ok := t.T.(*ArrayT); ok {
			return NewSliceT(a.Elems, theory.SliceElement)
		}
	}
	util.Violation("expected an array, slice or string type, but got " + x.BaseUnderlyingType.String())
	return nil
}

// Tuple mirrors `case class Tuple(args: Vector[Expr])(val info) extends Expr`.
type Tuple struct {
	exprMarker
	Args []Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    typ *sourceInternalLazyCell[Type]
}

func (x *Tuple) GetInfo() reporting.ParserInfo { return x.Info }
func (x *Tuple) String() string { return formatted(x) }

func NewTuple(args []Expr, info reporting.ParserInfo) *Tuple {
	return &Tuple{sourceLazy:new(sourceSelectedNodeLazy),Args: args, Info: info, typ:new(sourceInternalLazyCell[Type])}
}

// GetTyp mirrors `lazy val typ: Type = TupleT(args map (_.typ), Addressability.literal)`.
func (x *Tuple) GetTyp() Type {
	return x.typ.get(&x.sourceLazy.monitor,func() Type{return NewTupleT(typesOf(x.Args),theory.Literal)})
}

// ArrayLit mirrors `case class ArrayLit(length: BigInt, memberType: Type, elems: Map[BigInt, Expr])(val info) extends CompositeLit`.
type ArrayLit struct {
    compositeLitMarker
    Length *big.Int
    MemberType Type
    Elems SourceIndexedExprMap
    Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    typ Type
}
func (x *ArrayLit) GetInfo() reporting.ParserInfo { return x.Info }
func (x *ArrayLit) String() string { return formatted(x) }
func NewArrayLit(length *big.Int, memberType Type, elems SourceIndexedExprMap, info reporting.ParserInfo) *ArrayLit {
    if !elems.Valid(){panic("source indexed expression Map unavailable")}
    return &ArrayLit{sourceLazy:new(sourceSelectedNodeLazy),Length:length,MemberType:memberType,Elems:elems,Info:info,typ:NewArrayT(length,memberType,theory.Literal)}
}
// GetTyp mirrors `override val typ: Type = ArrayT(length, memberType, Addressability.literal)`.
func (x *ArrayLit) GetTyp() Type {
    return x.typ
}

// NewSliceLit mirrors the source first constructor list.
type NewSliceLit struct {
    stmtMarker
    Target *LocalVar
    MemberType Type
    Elems SourceIndexedExprMap
    Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    length *sourceInternalLazyCell[*big.Int]
    asArrayLit *sourceInternalLazyCell[*ArrayLit]
    typ Type
}
func (x *NewSliceLit) GetInfo() reporting.ParserInfo { return x.Info }
func (x *NewSliceLit) String() string { return formatted(x) }
func NewNewSliceLit(target *LocalVar, memberType Type, elems SourceIndexedExprMap, info reporting.ParserInfo) *NewSliceLit {
    if !elems.Valid(){panic("source indexed expression Map unavailable")}
    return &NewSliceLit{sourceLazy:new(sourceSelectedNodeLazy),Target:target,MemberType:memberType,Elems:elems,Info:info,length:new(sourceInternalLazyCell[*big.Int]),asArrayLit:new(sourceInternalLazyCell[*ArrayLit]),typ:NewSliceT(memberType,theory.Literal)}
}

// scalaMapOrder returns the iteration order of a Scala 2.13 immutable Map whose distinct keys were
// inserted in the given order: Map1..Map4 keep the insertion order, larger maps are CHAMP tries.
// hash is key.## followed by collection.Hashing.improve.
func scalaMapOrder[K any](order []K, hash func(K) uint32) []K {
	if len(order) <= 4 {
		return order
	}
	type entry struct {
		key  K
		hash uint32
	}
	input := make([]entry, 0, len(order))
	for _, k := range order {
		input = append(input, entry{k, hash(k)})
	}
	out := make([]K, 0, len(order))
	var visit func([]entry, uint)
	visit = func(entries []entry, shift uint) {
		if shift >= 32 {
			// Complete hash collision nodes retain first-insertion order.
			for _, e := range entries {
				out = append(out, e.key)
			}
			return
		}
		var buckets [32][]entry
		for _, e := range entries {
			i := (e.hash >> shift) & 31
			buckets[i] = append(buckets[i], e)
		}
		// A CHAMP iterator exhausts the bitmap node's singleton payloads
		// before recursively visiting child bitmap nodes.
		for _, bucket := range buckets {
			if len(bucket) == 1 {
				out = append(out, bucket[0].key)
			}
		}
		for _, bucket := range buckets {
			if len(bucket) > 1 {
				visit(bucket, shift+5)
			}
		}
	}
	visit(input, 0)
	return out
}

// scala213HashImprove mirrors collection.Hashing.improve.
func scala213HashImprove(h uint32) uint32 {
	h += ^(h << 9)
	h ^= h >> 14
	h += h << 4
	h ^= h >> 10
	return h
}

// Length mirrors `lazy val length: BigInt = if (elems.isEmpty) 0 else elems.maxBy(_._1)._1 + 1`.
func (x *NewSliceLit) sourceLengthRHS()*big.Int{
    var last *big.Int
    for _,entry:=range x.Elems.SourceEntries(){
        idx:=entry.Index
        if last==nil||idx.Cmp(last)>0{last=idx}
    }
    if last==nil{return zeroBigInt()}
    return new(big.Int).Add(last,big.NewInt(1))
}
func (x *NewSliceLit) Length() *big.Int {
    length:=x.length.get(&x.sourceLazy.monitor,x.sourceLengthRHS)
    // Source BigInt is immutable. Do not expose a mutable alias to the
    // published Go big.Int. Native value projection, not key identity.
    return new(big.Int).Set(length)
}
// AsArrayLit mirrors `lazy val asArrayLit: ArrayLit = ArrayLit(length, memberType.withAddressability(Addressability.rValue), elems)(info)`.
func (x *NewSliceLit) AsArrayLit() *ArrayLit {
    return x.asArrayLit.get(&x.sourceLazy.monitor,func()*ArrayLit{
        // The asArrayLit slow path already owns this receiver's
        // monitor. The source nested length accessor reenters it.
        length:=x.length.getHeld(x.sourceLengthRHS)
        return NewArrayLit(new(big.Int).Set(length),x.MemberType.WithAddressability(theory.RValue),x.Elems,x.Info)
    })
}
// GetTyp mirrors `val typ: Type = SliceT(memberType, Addressability.literal)`.
func (x *NewSliceLit) GetTyp() Type {return x.typ}

// StructLit mirrors `case class StructLit(typ: Type, args: Vector[Expr])(val info) extends CompositeLit`.
type StructLit struct {
    sourceLiteralExprs *sourceLiteralExprVectorOwner
	compositeLitMarker
	Typ Type
	Args []Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *StructLit) GetInfo() reporting.ParserInfo { return x.Info }
func (x *StructLit) GetTyp() Type { return x.Typ }
func (x *StructLit) String() string { return formatted(x) }

func NewStructLit(typ Type, args []Expr, info reporting.ParserInfo) *StructLit {
	return &StructLit{sourceLazy:new(sourceSelectedNodeLazy),Typ: typ, Args: args, Info: info}
}


// NewMapLit mirrors `case class NewMapLit(target: LocalVar, keys: Type, values: Type, entries: Seq[(Expr, Expr)])(val info) extends Stmt`.
type NewMapLit struct {
	stmtMarker
	Target *LocalVar
	Keys Type
	Values Type
	Entries []struct{ F0 Expr; F1 Expr }
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
    typ *MapT
    sourceLiteralMapEntries *sourceLiteralMapVectorOwner
}

func (x *NewMapLit) GetInfo() reporting.ParserInfo { return x.Info }
func (x *NewMapLit) String() string { return formatted(x) }

func NewNewMapLit(target *LocalVar, keys Type, values Type, entries []struct{ F0 Expr; F1 Expr }, info reporting.ParserInfo) *NewMapLit {
	return &NewMapLit{sourceLazy:new(sourceSelectedNodeLazy),Target: target, Keys: keys, Values: values, Entries: entries, Info: info,typ:NewMapT(keys,values,theory.Literal)}
}

// GetTyp mirrors `val typ: Type = MapT(keys, values, Addressability.literal)`.
func (x *NewMapLit) GetTyp() Type {return x.typ}

// AdtConstructorLit mirrors `case class AdtConstructorLit(typ: Type, clause: AdtClauseProxy, args: Vector[Expr])(val info) extends CompositeLit`.
type AdtConstructorLit struct {
    sourceLiteralExprs *sourceLiteralExprVectorOwner
	compositeLitMarker
	Typ Type
	Clause *AdtClauseProxy
	Args []Expr
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *AdtConstructorLit) GetInfo() reporting.ParserInfo { return x.Info }
func (x *AdtConstructorLit) GetTyp() Type { return x.Typ }
func (x *AdtConstructorLit) String() string { return formatted(x) }

func NewAdtConstructorLit(typ Type, clause *AdtClauseProxy, args []Expr, info reporting.ParserInfo) *AdtConstructorLit {
	return &AdtConstructorLit{sourceLazy:new(sourceSelectedNodeLazy),Typ: typ, Clause: clause, Args: args, Info: info}
}


// BoundVar mirrors `case class BoundVar(id: String, typ: Type)(val info) extends BodyVar`.
type BoundVar struct {
	bodyVarMarker
	Id string
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *BoundVar) GetInfo() reporting.ParserInfo { return x.Info }
func (x *BoundVar) GetTyp() Type { return x.Typ }
func (x *BoundVar) Id_() string { return x.Id }
func (x *BoundVar) String() string { return formatted(x) }

func NewBoundVar(id string, typ Type, info reporting.ParserInfo) *BoundVar {
	if !(typ.GetAddressability() == theory.BoundVariable) {
		panic("require failed: typ.addressability == Addressability.boundVariable")
	}
	node := &BoundVar{sourceLazy:new(sourceSelectedNodeLazy),Id: id, Typ: typ, Info: info}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// LocalVar mirrors `case class LocalVar(id: String, typ: Type)(val info) extends BodyVar with AssignableVar with BlockDeclaration`.
type LocalVar struct {
	bodyVarMarker
	assignableVarMarker
	blockDeclarationMarker
	Id string
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *LocalVar) GetInfo() reporting.ParserInfo { return x.Info }
func (x *LocalVar) GetTyp() Type { return x.Typ }
func (x *LocalVar) Id_() string { return x.Id }
func (x *LocalVar) String() string { return formatted(x) }
func (*LocalVar) isExpr() {}
func (*LocalVar) isLocation() {}
func (*LocalVar) isTriggerExpr() {}
func (*LocalVar) isVar() {}

func NewLocalVar(id string, typ Type, info reporting.ParserInfo) *LocalVar {
	node := &LocalVar{sourceLazy:new(sourceSelectedNodeLazy),Id: id, Typ: typ, Info: info}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// GlobalVar mirrors `case class GlobalVar(name: GlobalVarProxy, typ: Type)(val info) extends AssignableVar with Global`.
type GlobalVar struct {
	assignableVarMarker
	globalMarker
	Name *GlobalVarProxy
	Typ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *GlobalVar) GetInfo() reporting.ParserInfo { return x.Info }
func (x *GlobalVar) GetTyp() Type { return x.Typ }
func (x *GlobalVar) String() string { return formatted(x) }
func (*GlobalVar) isExpr() {}
func (*GlobalVar) isLocation() {}
func (*GlobalVar) isNode() {}
func (*GlobalVar) isTriggerExpr() {}
func (*GlobalVar) isVar() {}

func NewGlobalVar(name *GlobalVarProxy, typ Type, info reporting.ParserInfo) *GlobalVar {
	node := &GlobalVar{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Typ: typ, Info: info}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}

// Id_ mirrors `override def id: String = name.name`.
func (x *GlobalVar) Id_() string {
	return x.Name.Name
}

// BoolT mirrors `case class BoolT(addressability: Addressability) extends PrettyType("bool")`.
type BoolT struct {
	prettyTypeMarker
	Addressability theory.Addressability
	Pretty string // trait parameter PrettyType("bool")
}

func (x *BoolT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *BoolT) Compare(that Type) int { return CompareType(x, that) }

func NewBoolT(addressability theory.Addressability) *BoolT {
	return &BoolT{prettyTypeMarker:newSourcePrettyTypeMarker(),Addressability: addressability, Pretty: "bool"}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *BoolT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t.isInstanceOf[BoolT]`.
func (x *BoolT) EqualsWithoutMod(t Type) bool {
	_, ok := t.(*BoolT)
	return ok
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): BoolT = BoolT(newAddressability)`.
func (x *BoolT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewBoolT(newAddressability)
}

// IntT mirrors `case class IntT(addressability: Addressability, kind: IntegerKind) extends PrettyType(kind.name)`.
type IntT struct {
	prettyTypeMarker
	Addressability theory.Addressability
	Kind util.IntegerKind
	// prettyValue() is translated in types.go from `PrettyType(kind.name)`.
}

func (x *IntT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *IntT) Compare(that Type) int { return CompareType(x, that) }

func NewIntT(addressability theory.Addressability, kind util.IntegerKind) *IntT {
	return &IntT{prettyTypeMarker:newSourcePrettyTypeMarker(),Addressability: addressability, Kind: kind}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *IntT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t.isInstanceOf[IntT] && t.asInstanceOf[IntT].kind == kind`.
func (x *IntT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*IntT)
	return ok && util.EqualIntegerKinds(o.Kind, x.Kind)
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): IntT = IntT(newAddressability, kind)`.
func (x *IntT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewIntT(newAddressability, x.Kind)
}

// Float32T mirrors `case class Float32T(addressability: Addressability) extends PrettyType("float32")`.
type Float32T struct {
	prettyTypeMarker
	Addressability theory.Addressability
	Pretty string // trait parameter PrettyType("float32")
}

func (x *Float32T) GetAddressability() theory.Addressability { return x.Addressability }
func (x *Float32T) Compare(that Type) int { return CompareType(x, that) }

func NewFloat32T(addressability theory.Addressability) *Float32T {
	return &Float32T{prettyTypeMarker:newSourcePrettyTypeMarker(),Addressability: addressability, Pretty: "float32"}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *Float32T) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t.isInstanceOf[Float32T]`.
func (x *Float32T) EqualsWithoutMod(t Type) bool {
	_, ok := t.(*Float32T)
	return ok
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): Float32T = Float32T(newAddressability)`.
func (x *Float32T) WithAddressability(newAddressability theory.Addressability) Type {
	return NewFloat32T(newAddressability)
}

// Float64T mirrors `case class Float64T(addressability: Addressability) extends PrettyType("float64")`.
type Float64T struct {
	prettyTypeMarker
	Addressability theory.Addressability
	Pretty string // trait parameter PrettyType("float64")
}

func (x *Float64T) GetAddressability() theory.Addressability { return x.Addressability }
func (x *Float64T) Compare(that Type) int { return CompareType(x, that) }

func NewFloat64T(addressability theory.Addressability) *Float64T {
	return &Float64T{prettyTypeMarker:newSourcePrettyTypeMarker(),Addressability: addressability, Pretty: "float64"}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *Float64T) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t.isInstanceOf[Float64T]`.
func (x *Float64T) EqualsWithoutMod(t Type) bool {
	_, ok := t.(*Float64T)
	return ok
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): Float64T = Float64T(newAddressability)`.
func (x *Float64T) WithAddressability(newAddressability theory.Addressability) Type {
	return NewFloat64T(newAddressability)
}

// StringT mirrors `case class StringT(addressability: Addressability) extends PrettyType("string")`.
type StringT struct {
	prettyTypeMarker
	Addressability theory.Addressability
	Pretty string // trait parameter PrettyType("string")
}

func (x *StringT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *StringT) Compare(that Type) int { return CompareType(x, that) }

func NewStringT(addressability theory.Addressability) *StringT {
	return &StringT{prettyTypeMarker:newSourcePrettyTypeMarker(),Addressability: addressability, Pretty: "string"}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *StringT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t.isInstanceOf[StringT]`.
func (x *StringT) EqualsWithoutMod(t Type) bool {
	_, ok := t.(*StringT)
	return ok
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): StringT = StringT(newAddressability)`.
func (x *StringT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewStringT(newAddressability)
}

// VoidT mirrors `case object VoidT extends PrettyType("void")`.
type VoidT struct {
	prettyTypeMarker
	Pretty string // trait parameter PrettyType("void")
}

func (x *VoidT) Compare(that Type) int { return CompareType(x, that) }

var VoidTSingleton = &VoidT{prettyTypeMarker:newSourcePrettyTypeMarker(),Pretty: "void"}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *VoidT) String() string {return x.sourcePrettyString(x)}

// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t == VoidT`.
func (x *VoidT) EqualsWithoutMod(t Type) bool {
	_, ok := t.(*VoidT)
	return ok
}

// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): VoidT.type = VoidT`.
func (x *VoidT) WithAddressability(newAddressability theory.Addressability) Type {
	return VoidTSingleton
}

// GetAddressability mirrors `override val addressability: Addressability = Addressability.unit`.
func (x *VoidT) GetAddressability() theory.Addressability {
	return theory.Unit
}

// FunctionT mirrors `case class FunctionT(args: Vector[Type], res: Vector[Type], addressability: Addressability) extends PrettyType(f"func${args.mkString("(", ", ", ")")}${res.mkString("(", ", ", ")")}")`.
type FunctionT struct {
	prettyTypeMarker
	Args []Type
	Res []Type
	Addressability theory.Addressability
	// prettyValue() is translated in types.go from `PrettyType(f"func${args.mkString("(", ", ", ")")}${res.mkString("(", ", ", ")")}")`.
    sourceTypeVectors *sourceFunctionTypeVectors
}

func (x *FunctionT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *FunctionT) Compare(that Type) int { return CompareType(x, that) }

func NewFunctionT(args []Type, res []Type, addressability theory.Addressability) *FunctionT {
	return &FunctionT{prettyTypeMarker:newSourcePrettyTypeMarker(),Args: args, Res: res, Addressability: addressability}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *FunctionT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case FunctionT(otherArgs, otherRes, _) => otherArgs.length == args.length && (otherArgs zip args).forall{ t => t._1.equalsWithoutMod(t._2)} && (otherRes zip res).forall{ t => t._1.equalsWithoutMod(t._2)} case _ => false }`.
func (x *FunctionT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*FunctionT)
    if !ok{return false}
    if x.sourceTypeVectors!=nil||o.sourceTypeVectors!=nil{
        otherArgs,otherRes,known:=o.ScopedSourceFunctionTypeVectors();if !known{panic(sourceDesugarResultVectorUnavailable{})}
        args,res,known:=x.ScopedSourceFunctionTypeVectors();if !known{panic(sourceDesugarResultVectorUnavailable{})}
        return otherArgs.Len()==args.Len()&&sourceTypeZipForall(otherArgs,args)&&sourceTypeZipForall(otherRes,res)
    }
	return len(o.Args) == len(x.Args) && zipForall(o.Args, x.Args, Type.EqualsWithoutMod) && zipForall(o.Res, x.Res, Type.EqualsWithoutMod)
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): FunctionT = FunctionT(args, res, newAddressability)`.
func (x *FunctionT) WithAddressability(newAddressability theory.Addressability) Type {
    if x.sourceTypeVectors!=nil{
        args,res,known:=x.ScopedSourceFunctionTypeVectors();if !known{panic(sourceDesugarResultVectorUnavailable{})}
        return NewSourceFunctionT(args,res,newAddressability)
    }
	return NewFunctionT(x.Args, x.Res, newAddressability)
}

// PermissionT mirrors `case class PermissionT(addressability: Addressability) extends PrettyType("perm")`.
type PermissionT struct {
	prettyTypeMarker
	Addressability theory.Addressability
	Pretty string // trait parameter PrettyType("perm")
}

func (x *PermissionT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *PermissionT) Compare(that Type) int { return CompareType(x, that) }

func NewPermissionT(addressability theory.Addressability) *PermissionT {
	return &PermissionT{prettyTypeMarker:newSourcePrettyTypeMarker(),Addressability: addressability, Pretty: "perm"}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *PermissionT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t.isInstanceOf[PermissionT]`.
func (x *PermissionT) EqualsWithoutMod(t Type) bool {
	_, ok := t.(*PermissionT)
	return ok
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): PermissionT = PermissionT(newAddressability)`.
func (x *PermissionT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewPermissionT(newAddressability)
}

// SortT mirrors `case object SortT extends PrettyType("sort")`.
type SortT struct {
	prettyTypeMarker
	Pretty string // trait parameter PrettyType("sort")
}

func (x *SortT) Compare(that Type) int { return CompareType(x, that) }

var SortTSingleton = &SortT{prettyTypeMarker:newSourcePrettyTypeMarker(),Pretty: "sort"}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *SortT) String() string {return x.sourcePrettyString(x)}

// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t == SortT`.
func (x *SortT) EqualsWithoutMod(t Type) bool {
	_, ok := t.(*SortT)
	return ok
}

// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): SortT.type = SortT`.
func (x *SortT) WithAddressability(newAddressability theory.Addressability) Type {
	return SortTSingleton
}

// GetAddressability mirrors `override val addressability: Addressability = Addressability.mathDataStructureElement`.
func (x *SortT) GetAddressability() theory.Addressability {
	return theory.MathDataStructureElement
}

// ArrayT mirrors `case class ArrayT(length: BigInt, elems: Type, addressability: Addressability) extends PrettyType(s"[$length]$elems")`.
type ArrayT struct {
	prettyTypeMarker
	Length *big.Int
	Elems Type
	Addressability theory.Addressability
    sequence *sourceInternalLazyCell[*SequenceT]
	// prettyValue() is translated in types.go from `PrettyType(s"[$length]$elems")`.
}

func (x *ArrayT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *ArrayT) Compare(that Type) int { return CompareType(x, that) }

func NewArrayT(length *big.Int, elems Type, addressability theory.Addressability) *ArrayT {
	return &ArrayT{prettyTypeMarker:newSourcePrettyTypeMarker(),Length:length,Elems:elems,Addressability:addressability,sequence:new(sourceInternalLazyCell[*SequenceT])}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *ArrayT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case ArrayT(otherLength, otherElems, _) => length == otherLength && elems.equalsWithoutMod(otherElems) case _ => false }`.
func (x *ArrayT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*ArrayT)
	return ok && x.Length.Cmp(o.Length) == 0 && x.Elems.EqualsWithoutMod(o.Elems)
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): ArrayT = ArrayT(length, elems.withAddressability(Addressability.arrayElement(newAddressability)), newAddressability)`.
func (x *ArrayT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewArrayT(x.Length, x.Elems.WithAddressability(theory.ArrayElement(newAddressability)), newAddressability)
}
// Sequence mirrors `lazy val sequence: SequenceT = SequenceT(elems match { case t: ArrayT => t.sequence case t => t }, addressability).withAddressability(Addressability.conversionResult)`.
func (x *ArrayT) Sequence() *SequenceT {
    return x.sequence.get(x.monitor,func()*SequenceT{
        elems:=x.Elems
        if t,ok:=elems.(*ArrayT);ok{elems=t.Sequence()}
        return NewSequenceT(elems,x.Addressability).WithAddressability(theory.ConversionResult).(*SequenceT)
    })
}

// SliceT mirrors `case class SliceT(elems: Type, addressability: Addressability) extends PrettyType(s"[]$elems")`.
type SliceT struct {
	prettyTypeMarker
	Elems Type
	Addressability theory.Addressability
    sequence *sourceInternalLazyCell[*SequenceT]
	// prettyValue() is translated in types.go from `PrettyType(s"[]$elems")`.
}

func (x *SliceT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *SliceT) Compare(that Type) int { return CompareType(x, that) }

func NewSliceT(elems Type, addressability theory.Addressability) *SliceT {
	return &SliceT{prettyTypeMarker:newSourcePrettyTypeMarker(),Elems:elems,Addressability:addressability,sequence:new(sourceInternalLazyCell[*SequenceT])}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *SliceT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case SliceT(otherT, _) => t.equalsWithoutMod(otherT) case _ => false }`.
func (x *SliceT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*SliceT)
	return ok && t.EqualsWithoutMod(o.Elems) // sic: t, as upstream
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): SliceT = SliceT(elems.withAddressability(Addressability.sliceElement), newAddressability)`.
func (x *SliceT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewSliceT(x.Elems.WithAddressability(theory.SliceElement), newAddressability)
}
// Sequence mirrors `lazy val sequence: SequenceT = SequenceT(elems, addressability).withAddressability(Addressability.conversionResult)`.
func (x *SliceT) Sequence() *SequenceT {
    return x.sequence.get(x.monitor,func()*SequenceT{return NewSequenceT(x.Elems,x.Addressability).WithAddressability(theory.ConversionResult).(*SequenceT)})
}

// MapT mirrors `case class MapT(keys: Type, values: Type, addressability: Addressability) extends PrettyType(s"map[$keys]$values")`.
type MapT struct {
	prettyTypeMarker
	Keys Type
	Values Type
	Addressability theory.Addressability
	// prettyValue() is translated in types.go from `PrettyType(s"map[$keys]$values")`.
}

func (x *MapT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *MapT) Compare(that Type) int { return CompareType(x, that) }

func NewMapT(keys Type, values Type, addressability theory.Addressability) *MapT {
	return &MapT{prettyTypeMarker:newSourcePrettyTypeMarker(),Keys: keys, Values: values, Addressability: addressability}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *MapT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case MapT(otherKeys, otherValues, _) => keys.equalsWithoutMod(otherKeys) && values.equalsWithoutMod(otherValues) case _ => false }`.
func (x *MapT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*MapT)
	return ok && x.Keys.EqualsWithoutMod(o.Keys) && x.Values.EqualsWithoutMod(o.Values)
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): MapT = MapT(keys.withAddressability(Addressability.mapKey), values.withAddressability(Addressability.mapValue), newAddressability)`.
func (x *MapT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewMapT(x.Keys.WithAddressability(theory.MapKey), x.Values.WithAddressability(theory.MapValue), newAddressability)
}

// SequenceT mirrors `case class SequenceT(t: Type, addressability: Addressability) extends PrettyType(s"seq[$t]")`.
type SequenceT struct {
	prettyTypeMarker
	T Type
	Addressability theory.Addressability
	// prettyValue() is translated in types.go from `PrettyType(s"seq[$t]")`.
}

func (x *SequenceT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *SequenceT) Compare(that Type) int { return CompareType(x, that) }

func NewSequenceT(t Type, addressability theory.Addressability) *SequenceT {
	return &SequenceT{prettyTypeMarker:newSourcePrettyTypeMarker(),T: t, Addressability: addressability}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *SequenceT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case SequenceT(otherT, _) => t.equalsWithoutMod(otherT) case _ => false }`.
func (x *SequenceT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*SequenceT)
	return ok && t.EqualsWithoutMod(o.T) // sic: t, as upstream
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): SequenceT = SequenceT(t.withAddressability(Addressability.mathDataStructureElement), newAddressability)`.
func (x *SequenceT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewSequenceT(x.T.WithAddressability(theory.MathDataStructureElement), newAddressability)
}

// SetT mirrors `case class SetT(t: Type, addressability: Addressability) extends PrettyType(s"set[$t]")`.
type SetT struct {
	prettyTypeMarker
	T Type
	Addressability theory.Addressability
	// prettyValue() is translated in types.go from `PrettyType(s"set[$t]")`.
}

func (x *SetT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *SetT) Compare(that Type) int { return CompareType(x, that) }

func NewSetT(t Type, addressability theory.Addressability) *SetT {
	return &SetT{prettyTypeMarker:newSourcePrettyTypeMarker(),T: t, Addressability: addressability}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *SetT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case SetT(otherT, _) => t.equalsWithoutMod(otherT) case _ => false }`.
func (x *SetT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*SetT)
	return ok && t.EqualsWithoutMod(o.T) // sic: t, as upstream
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): SetT = SetT(t.withAddressability(Addressability.mathDataStructureElement), newAddressability)`.
func (x *SetT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewSetT(x.T.WithAddressability(theory.MathDataStructureElement), newAddressability)
}

// MultisetT mirrors `case class MultisetT(t: Type, addressability: Addressability) extends PrettyType(s"mset[$t]")`.
type MultisetT struct {
	prettyTypeMarker
	T Type
	Addressability theory.Addressability
	// prettyValue() is translated in types.go from `PrettyType(s"mset[$t]")`.
}

func (x *MultisetT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *MultisetT) Compare(that Type) int { return CompareType(x, that) }

func NewMultisetT(t Type, addressability theory.Addressability) *MultisetT {
	return &MultisetT{prettyTypeMarker:newSourcePrettyTypeMarker(),T: t, Addressability: addressability}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *MultisetT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case MultisetT(otherT, _) => t.equalsWithoutMod(otherT) case _ => false }`.
func (x *MultisetT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*MultisetT)
	return ok && t.EqualsWithoutMod(o.T) // sic: t, as upstream
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): MultisetT = MultisetT(t.withAddressability(Addressability.mathDataStructureElement), newAddressability)`.
func (x *MultisetT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewMultisetT(x.T.WithAddressability(theory.MathDataStructureElement), newAddressability)
}

// MathMapT mirrors `case class MathMapT(keys: Type, values: Type, addressability: Addressability) extends PrettyType(s"dict[$keys]$values")`.
type MathMapT struct {
	prettyTypeMarker
	Keys Type
	Values Type
	Addressability theory.Addressability
	// prettyValue() is translated in types.go from `PrettyType(s"dict[$keys]$values")`.
}

func (x *MathMapT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *MathMapT) Compare(that Type) int { return CompareType(x, that) }

func NewMathMapT(keys Type, values Type, addressability theory.Addressability) *MathMapT {
	return &MathMapT{prettyTypeMarker:newSourcePrettyTypeMarker(),Keys: keys, Values: values, Addressability: addressability}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *MathMapT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case MathMapT(otherKeys, otherValues, _) => keys.equalsWithoutMod(otherKeys) && values.equalsWithoutMod(otherValues) case _ => false }`.
func (x *MathMapT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*MathMapT)
	return ok && x.Keys.EqualsWithoutMod(o.Keys) && x.Values.EqualsWithoutMod(o.Values)
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): MathMapT = MathMapT(keys.withAddressability(Addressability.mathDataStructureElement), values.withAddressability(Addressability.mathDataStructureElement), newAddressability)`.
func (x *MathMapT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewMathMapT(x.Keys.WithAddressability(theory.MathDataStructureElement), x.Values.WithAddressability(theory.MathDataStructureElement), newAddressability)
}

// OptionT mirrors `case class OptionT(t: Type, addressability: Addressability) extends PrettyType(s"option[$t]")`.
type OptionT struct {
	prettyTypeMarker
	T Type
	Addressability theory.Addressability
	// prettyValue() is translated in types.go from `PrettyType(s"option[$t]")`.
}

func (x *OptionT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *OptionT) Compare(that Type) int { return CompareType(x, that) }

func NewOptionT(t Type, addressability theory.Addressability) *OptionT {
	return &OptionT{prettyTypeMarker:newSourcePrettyTypeMarker(),T: t, Addressability: addressability}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *OptionT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case OptionT(otherT, _) => t.equalsWithoutMod(otherT) case _ => false }`.
func (x *OptionT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*OptionT)
	return ok && t.EqualsWithoutMod(o.T) // sic: t, as upstream
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): OptionT = OptionT(t.withAddressability(Addressability.mathDataStructureElement), newAddressability)`.
func (x *OptionT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewOptionT(x.T.WithAddressability(theory.MathDataStructureElement), newAddressability)
}

// DefinedT mirrors `case class DefinedT(name: String, addressability: Addressability) extends PrettyType(name) with TopType`.
type DefinedT struct {
	prettyTypeMarker
	topTypeMarker
	Name string
	Addressability theory.Addressability
	// prettyValue() is translated in types.go from `PrettyType(name)`.
}

func (x *DefinedT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *DefinedT) Compare(that Type) int { return CompareType(x, that) }

func NewDefinedT(name string, addressability theory.Addressability) *DefinedT {
	return &DefinedT{prettyTypeMarker:newSourcePrettyTypeMarker(),Name: name, Addressability: addressability}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *DefinedT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case DefinedT(otherName, _) => name == otherName case _ => false }`.
func (x *DefinedT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*DefinedT)
	return ok && x.Name == o.Name
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): DefinedT = DefinedT(name, newAddressability)`.
func (x *DefinedT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewDefinedT(x.Name, newAddressability)
}

// PointerT mirrors `case class PointerT(t: Type, addressability: Addressability) extends PrettyType(s"*$t") with TopType`.
type PointerT struct {
	prettyTypeMarker
	topTypeMarker
	T Type
	Addressability theory.Addressability
	// prettyValue() is translated in types.go from `PrettyType(s"*$t")`.
}

func (x *PointerT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *PointerT) Compare(that Type) int { return CompareType(x, that) }

func NewPointerT(t Type, addressability theory.Addressability) *PointerT {
	if !(t.GetAddressability().IsShared()) {
		panic("require failed: t.addressability.isShared")
	}
	return &PointerT{prettyTypeMarker:newSourcePrettyTypeMarker(),T: t, Addressability: addressability}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *PointerT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case PointerT(otherT, _) => t.equalsWithoutMod(otherT) case _ => false }`.
func (x *PointerT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*PointerT)
	return ok && t.EqualsWithoutMod(o.T) // sic: t, as upstream
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): PointerT = PointerT(t.withAddressability(Addressability.pointerBase), newAddressability)`.
func (x *PointerT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewPointerT(x.T.WithAddressability(theory.PointerBase), newAddressability)
}

// TupleT mirrors `case class TupleT(ts: Vector[Type], addressability: Addressability) extends PrettyType(ts.mkString("(", ", ", ")")) with TopType`.
type TupleT struct {
	prettyTypeMarker
	topTypeMarker
	Ts []Type
	Addressability theory.Addressability
	// prettyValue() is translated in types.go from `PrettyType(ts.mkString("(", ", ", ")"))`.
    sourceTypeVector *sourceSingleTypeVectorOwner
}

func (x *TupleT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *TupleT) Compare(that Type) int { return CompareType(x, that) }

func NewTupleT(ts []Type, addressability theory.Addressability) *TupleT {
	return &TupleT{prettyTypeMarker:newSourcePrettyTypeMarker(),Ts: ts, Addressability: addressability}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *TupleT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case TupleT(otherTs, _) => ts.zip(otherTs).forall{ case (l,r) => l.equalsWithoutMod(r) } case _ => false }`.
func (x *TupleT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*TupleT)
    if !ok{return false}
    if x.sourceTypeVector!=nil||o.sourceTypeVector!=nil{
        own,known:=x.ScopedSourceTypeVector();if !known{panic(sourceDesugarResultVectorUnavailable{})}
        other,known:=o.ScopedSourceTypeVector();if !known{panic(sourceDesugarResultVectorUnavailable{})}
        return sourceTypeZipForall(own,other)
    }
	return zipForall(x.Ts, o.Ts, Type.EqualsWithoutMod)
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): TupleT = TupleT(ts.map(_.withAddressability(Addressability.mathDataStructureElement)), newAddressability)`.
func (x *TupleT) WithAddressability(newAddressability theory.Addressability) Type {
    if x.sourceTypeVector!=nil{
        original,known:=x.ScopedSourceTypeVector();if !known{panic(sourceDesugarResultVectorUnavailable{})}
        return NewSourceTupleT(sourceMathAddressabilityMap(original),newAddressability)
    }
	return NewTupleT(withAddressabilityAll(x.Ts, theory.MathDataStructureElement), newAddressability)
}

// PredT mirrors `case class PredT(args: Vector[Type], addressability: Addressability) extends PrettyType(args.mkString("pred(", ", ", ")")) with TopType`.
type PredT struct {
	prettyTypeMarker
	topTypeMarker
	Args []Type
	Addressability theory.Addressability
	// prettyValue() is translated in types.go from `PrettyType(args.mkString("pred(", ", ", ")"))`.
    sourceTypeVector *sourceSingleTypeVectorOwner
}

func (x *PredT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *PredT) Compare(that Type) int { return CompareType(x, that) }

func NewPredT(args []Type, addressability theory.Addressability) *PredT {
	return &PredT{prettyTypeMarker:newSourcePrettyTypeMarker(),Args: args, Addressability: addressability}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *PredT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case PredT(otherTs, _) => args.zip(otherTs).forall{ case (l,r) => l.equalsWithoutMod(r) } case _ => false }`.
func (x *PredT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*PredT)
    if !ok{return false}
    if x.sourceTypeVector!=nil||o.sourceTypeVector!=nil{
        own,known:=x.ScopedSourceTypeVector();if !known{panic(sourceDesugarResultVectorUnavailable{})}
        other,known:=o.ScopedSourceTypeVector();if !known{panic(sourceDesugarResultVectorUnavailable{})}
        return sourceTypeZipForall(own,other)
    }
	return zipForall(x.Args, o.Args, Type.EqualsWithoutMod)
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): PredT = PredT(args.map(_.withAddressability(Addressability.mathDataStructureElement)), newAddressability)`.
func (x *PredT) WithAddressability(newAddressability theory.Addressability) Type {
    if x.sourceTypeVector!=nil{
        original,known:=x.ScopedSourceTypeVector();if !known{panic(sourceDesugarResultVectorUnavailable{})}
        return NewSourcePredT(sourceMathAddressabilityMap(original),newAddressability)
    }
	return NewPredT(withAddressabilityAll(x.Args, theory.MathDataStructureElement), newAddressability)
}

// StructT mirrors `case class StructT(fields: Vector[Field], ghost: Boolean, addressability: Addressability) extends PrettyType(fields.mkString(if (ghost) "ghost " else "" + "struct{", ", ", "}")) with TopType`.
type StructT struct {
	prettyTypeMarker
	topTypeMarker
	Fields SourceStructFieldsVector
	Ghost bool
	Addressability theory.Addressability
	// prettyValue() is translated in types.go from `PrettyType(fields.mkString(if (ghost) "ghost " else "" + "struct{", ", ", "}"))`.
}

func (x *StructT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *StructT) Compare(that Type) int { return CompareType(x, that) }

func NewStructT(fields SourceStructFieldsVector, ghost bool, addressability theory.Addressability) *StructT {
	return &StructT{prettyTypeMarker:newSourcePrettyTypeMarker(),Fields: fields, Ghost: ghost, Addressability: addressability}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *StructT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case StructT(otherFields, otherGhost, _) => ghost == otherGhost && fields.zip(otherFields).forall{ case (l, r) => l.name == r.name && l.ghost == r.ghost && l.typ.equalsWithoutMod(r.typ) } case _ => false }`.
func (x *StructT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*StructT)
	return ok && x.Ghost == o.Ghost && zipForall(x.Fields.Values(), o.Fields.Values(), func(l, r *Field) bool {
		return l.Name == r.Name && l.Ghost == r.Ghost && l.Typ.EqualsWithoutMod(r.Typ)
	})
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): StructT = StructT(fields.map(f => Field(f.name, f.typ.withAddressability(Addressability.field(newAddressability)), f.ghost)(f.info)), ghost = ghost, newAddressability)`.
func (x *StructT) WithAddressability(newAddressability theory.Addressability) Type {
	fields := make([]*Field, x.Fields.Len())
	for i, f := range x.Fields.Values() {
		fields[i] = NewField(f.Name, f.Typ.WithAddressability(theory.Field(newAddressability)), f.Ghost, f.Info)
	}
	return NewStructT(NewSourceStructFieldsVectorFromMappedResult(fields), x.Ghost, newAddressability)
}

// InterfaceT mirrors `case class InterfaceT(name: String, addressability: Addressability) extends PrettyType(s"interface{ name is $name }") with TopType`.
type InterfaceT struct {
	prettyTypeMarker
	topTypeMarker
	Name string
	Addressability theory.Addressability
	// prettyValue() is translated in types.go from `PrettyType(s"interface{ name is $name }")`.
}

func (x *InterfaceT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *InterfaceT) Compare(that Type) int { return CompareType(x, that) }

func NewInterfaceT(name string, addressability theory.Addressability) *InterfaceT {
	return &InterfaceT{prettyTypeMarker:newSourcePrettyTypeMarker(),Name: name, Addressability: addressability}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *InterfaceT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case o: InterfaceT => name == o.name case _ => false }`.
func (x *InterfaceT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*InterfaceT)
	return ok && x.Name == o.Name
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): InterfaceT = InterfaceT(name, newAddressability)`.
func (x *InterfaceT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewInterfaceT(x.Name, newAddressability)
}
// IsEmpty mirrors `def isEmpty: Boolean = name == Names.emptyInterface`.
func (x *InterfaceT) IsEmpty() bool {
	return x.Name == emptyInterfaceName
}

// DomainT mirrors `case class DomainT(name: String, addressability: Addressability) extends PrettyType(s"domain{ name is $name }") with TopType`.
type DomainT struct {
	prettyTypeMarker
	topTypeMarker
	Name string
	Addressability theory.Addressability
	// prettyValue() is translated in types.go from `PrettyType(s"domain{ name is $name }")`.
}

func (x *DomainT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *DomainT) Compare(that Type) int { return CompareType(x, that) }

func NewDomainT(name string, addressability theory.Addressability) *DomainT {
	return &DomainT{prettyTypeMarker:newSourcePrettyTypeMarker(),Name: name, Addressability: addressability}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *DomainT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case o: DomainT => name == o.name case _ => false }`.
func (x *DomainT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*DomainT)
	return ok && x.Name == o.Name
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): DomainT = DomainT(name, newAddressability)`.
func (x *DomainT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewDomainT(x.Name, newAddressability)
}

// AdtT mirrors `case class AdtT(name: String, definedName: String, addressability: Addressability) extends PrettyType(s"adt{ name is $name }") with TopType`.
type AdtT struct {
	prettyTypeMarker
	topTypeMarker
	Name string
	DefinedName string
	Addressability theory.Addressability
    definedType *DefinedT
	// prettyValue() is translated in types.go from `PrettyType(s"adt{ name is $name }")`.
}

func (x *AdtT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *AdtT) Compare(that Type) int { return CompareType(x, that) }

func NewAdtT(name string, definedName string, addressability theory.Addressability) *AdtT {
	return &AdtT{prettyTypeMarker:newSourcePrettyTypeMarker(),Name:name,DefinedName:definedName,Addressability:addressability,definedType:NewDefinedT(definedName,addressability)}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *AdtT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case o: AdtT => name == o.name case _ => false }`.
func (x *AdtT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*AdtT)
	return ok && x.Name == o.Name
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): Type = AdtT(name, definedName, newAddressability)`.
func (x *AdtT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewAdtT(x.Name, x.DefinedName, newAddressability)
}
// DefinedType mirrors `val definedType: DefinedT = DefinedT(definedName, addressability)`.
func (x *AdtT) DefinedType() *DefinedT {return x.definedType}

// AdtClauseT mirrors `case class AdtClauseT(name: String, adtT: AdtT, fields: Vector[Field], addressability: Addressability) extends PrettyType(fields.mkString(s"$name{", ", ", "}"))`.
type AdtClauseT struct {
	prettyTypeMarker
    sourceFields *sourceAdtClauseFieldOwner
	Name string
	AdtT *AdtT
	Fields []*Field
	Addressability theory.Addressability
	// prettyValue() is translated in types.go from `PrettyType(fields.mkString(s"$name{", ", ", "}"))`.
}

func (x *AdtClauseT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *AdtClauseT) Compare(that Type) int { return CompareType(x, that) }

func NewAdtClauseT(name string, adtT *AdtT, fields []*Field, addressability theory.Addressability) *AdtClauseT {
	return &AdtClauseT{prettyTypeMarker:newSourcePrettyTypeMarker(),Name: name, AdtT: adtT, Fields: fields, Addressability: addressability}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *AdtClauseT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case o: AdtClauseT => name == o.name && adtT == o.adtT case _ => false }`.
func (x *AdtClauseT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*AdtClauseT)
	return ok && x.Name == o.Name && EqualTypes(x.AdtT, o.AdtT)
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): Type = AdtClauseT(name, adtT, fields, newAddressability)`.
func (x *AdtClauseT) WithAddressability(newAddressability theory.Addressability) Type {
    if x.sourceFields!=nil{
        v,known:=x.SourceAdtClauseFields()
        if !known{panic(sourceStructFieldsVectorUnavailable{})}
        return NewSourceAdtClauseT(x.Name,x.AdtT,v,newAddressability)
    }
	return NewAdtClauseT(x.Name, x.AdtT, x.Fields, newAddressability)
}

// ChannelT mirrors `case class ChannelT(elem: Type, addressability: Addressability) extends PrettyType(s"chan $elem")`.
type ChannelT struct {
	prettyTypeMarker
	Elem Type
	Addressability theory.Addressability
	// prettyValue() is translated in types.go from `PrettyType(s"chan $elem")`.
}

func (x *ChannelT) GetAddressability() theory.Addressability { return x.Addressability }
func (x *ChannelT) Compare(that Type) int { return CompareType(x, that) }

func NewChannelT(elem Type, addressability theory.Addressability) *ChannelT {
	return &ChannelT{prettyTypeMarker:newSourcePrettyTypeMarker(),Elem: elem, Addressability: addressability}
}

// String mirrors PrettyType.toString = s"$pretty${addressability.pretty}".
func (x *ChannelT) String() string {return x.sourcePrettyString(x)}
// EqualsWithoutMod mirrors `override def equalsWithoutMod(t: Type): Boolean = t match { case o: ChannelT => elem == o.elem case _ => false }`.
func (x *ChannelT) EqualsWithoutMod(t Type) bool {
	o, ok := t.(*ChannelT)
	return ok && EqualTypes(x.Elem, o.Elem)
}
// WithAddressability mirrors `override def withAddressability(newAddressability: Addressability): ChannelT = ChannelT(elem, newAddressability)`.
func (x *ChannelT) WithAddressability(newAddressability theory.Addressability) Type {
	return NewChannelT(x.Elem, newAddressability)
}

// FunctionProxy mirrors `case class FunctionProxy(name: String)(val info) extends FunctionMemberOrLitProxy with CallProxy`.
type FunctionProxy struct {
	functionMemberOrLitProxyMarker
	callProxyMarker
	Name string
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *FunctionProxy) GetInfo() reporting.ParserInfo { return x.Info }
func (x *FunctionProxy) GetName() string { return x.Name }
func (x *FunctionProxy) Compare(that Proxy) int { return compareProxy(x, that) }
func (x *FunctionProxy) String() string { return formatted(x) }
func (*FunctionProxy) isNode() {}
func (*FunctionProxy) isProxy() {}

func NewFunctionProxy(name string, info reporting.ParserInfo) *FunctionProxy {
	return &FunctionProxy{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Info: info}
}


// MethodProxy mirrors `case class MethodProxy(name: String, uniqueName: String)(val info) extends MemberProxy with CallProxy`.
type MethodProxy struct {
	memberProxyMarker
	callProxyMarker
	Name string
	UniqueName string
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MethodProxy) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MethodProxy) GetName() string { return x.Name }
func (x *MethodProxy) GetUniqueName() string { return x.UniqueName }
func (x *MethodProxy) Compare(that Proxy) int { return compareMemberProxy(x, that) }
func (x *MethodProxy) String() string { return formatted(x) }
func (*MethodProxy) isNode() {}
func (*MethodProxy) isProxy() {}

func NewMethodProxy(name string, uniqueName string, info reporting.ParserInfo) *MethodProxy {
	return &MethodProxy{sourceLazy:new(sourceSelectedNodeLazy),Name: name, UniqueName: uniqueName, Info: info}
}


// DomainFuncProxy mirrors `case class DomainFuncProxy(name: String, domainName: String)(val info) extends Proxy`.
type DomainFuncProxy struct {
	proxyMarker
	Name string
	DomainName string
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *DomainFuncProxy) GetInfo() reporting.ParserInfo { return x.Info }
func (x *DomainFuncProxy) GetName() string { return x.Name }
func (x *DomainFuncProxy) Compare(that Proxy) int { return compareProxy(x, that) }
func (x *DomainFuncProxy) String() string { return formatted(x) }

func NewDomainFuncProxy(name string, domainName string, info reporting.ParserInfo) *DomainFuncProxy {
	return &DomainFuncProxy{sourceLazy:new(sourceSelectedNodeLazy),Name: name, DomainName: domainName, Info: info}
}


// AdtClauseProxy mirrors `case class AdtClauseProxy(name: String, adtName: String)(val info) extends Proxy`.
type AdtClauseProxy struct {
	proxyMarker
	Name string
	AdtName string
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *AdtClauseProxy) GetInfo() reporting.ParserInfo { return x.Info }
func (x *AdtClauseProxy) GetName() string { return x.Name }
func (x *AdtClauseProxy) Compare(that Proxy) int { return compareProxy(x, that) }
func (x *AdtClauseProxy) String() string { return formatted(x) }

func NewAdtClauseProxy(name string, adtName string, info reporting.ParserInfo) *AdtClauseProxy {
	return &AdtClauseProxy{sourceLazy:new(sourceSelectedNodeLazy),Name: name, AdtName: adtName, Info: info}
}


// FunctionLitProxy mirrors `case class FunctionLitProxy(name: String)(val info) extends FunctionMemberOrLitProxy`.
type FunctionLitProxy struct {
	functionMemberOrLitProxyMarker
	Name string
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *FunctionLitProxy) GetInfo() reporting.ParserInfo { return x.Info }
func (x *FunctionLitProxy) GetName() string { return x.Name }
func (x *FunctionLitProxy) Compare(that Proxy) int { return compareProxy(x, that) }
func (x *FunctionLitProxy) String() string { return formatted(x) }

func NewFunctionLitProxy(name string, info reporting.ParserInfo) *FunctionLitProxy {
	return &FunctionLitProxy{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Info: info}
}


// FPredicateProxy mirrors `case class FPredicateProxy(name: String)(val info) extends PredicateProxy`.
type FPredicateProxy struct {
	predicateProxyMarker
	Name string
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *FPredicateProxy) GetInfo() reporting.ParserInfo { return x.Info }
func (x *FPredicateProxy) GetName() string { return x.Name }
func (x *FPredicateProxy) Compare(that Proxy) int { return compareProxy(x, that) }
func (x *FPredicateProxy) String() string { return formatted(x) }

func NewFPredicateProxy(name string, info reporting.ParserInfo) *FPredicateProxy {
	return &FPredicateProxy{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Info: info}
}


// MPredicateProxy mirrors `case class MPredicateProxy(name: String, uniqueName: String)(val info) extends PredicateProxy with MemberProxy`.
type MPredicateProxy struct {
	predicateProxyMarker
	memberProxyMarker
	Name string
	UniqueName string
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *MPredicateProxy) GetInfo() reporting.ParserInfo { return x.Info }
func (x *MPredicateProxy) GetName() string { return x.Name }
func (x *MPredicateProxy) GetUniqueName() string { return x.UniqueName }
func (x *MPredicateProxy) Compare(that Proxy) int { return compareMemberProxy(x, that) }
func (x *MPredicateProxy) String() string { return formatted(x) }
func (*MPredicateProxy) isNode() {}
func (*MPredicateProxy) isProxy() {}

func NewMPredicateProxy(name string, uniqueName string, info reporting.ParserInfo) *MPredicateProxy {
	return &MPredicateProxy{sourceLazy:new(sourceSelectedNodeLazy),Name: name, UniqueName: uniqueName, Info: info}
}


// LabelProxy mirrors `case class LabelProxy(name: String)(val info) extends Proxy with BlockDeclaration`.
type LabelProxy struct {
	proxyMarker
	blockDeclarationMarker
	Name string
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *LabelProxy) GetInfo() reporting.ParserInfo { return x.Info }
func (x *LabelProxy) GetName() string { return x.Name }
func (x *LabelProxy) Compare(that Proxy) int { return compareProxy(x, that) }
func (x *LabelProxy) String() string { return formatted(x) }

func NewLabelProxy(name string, info reporting.ParserInfo) *LabelProxy {
	return &LabelProxy{sourceLazy:new(sourceSelectedNodeLazy),Name: name, Info: info}
}


// GlobalVarProxy mirrors `case class GlobalVarProxy(name: String, uniqueName: String)(val info) extends Proxy`.
type GlobalVarProxy struct {
	proxyMarker
	Name string
	UniqueName string
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func (x *GlobalVarProxy) GetInfo() reporting.ParserInfo { return x.Info }
func (x *GlobalVarProxy) GetName() string { return x.Name }
func (x *GlobalVarProxy) Compare(that Proxy) int { return compareProxy(x, that) }
func (x *GlobalVarProxy) String() string { return formatted(x) }

func NewGlobalVarProxy(name string, uniqueName string, info reporting.ParserInfo) *GlobalVarProxy {
	node := &GlobalVarProxy{sourceLazy:new(sourceSelectedNodeLazy),Name: name, UniqueName: uniqueName, Info: info}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}


// ---- members of the classes nested in companion objects (declared in companions.go) ----

// GetInfo mirrors `override def info: Parser.Info = op.info`.
func (x *AssigneeVar) GetInfo() reporting.ParserInfo { return AssigneeInfo(x) }
func (x *AssigneeVar) String() string { return formatted(x) }

// GetInfo mirrors `override def info: Parser.Info = op.info`.
func (x *AssigneePointer) GetInfo() reporting.ParserInfo { return AssigneeInfo(x) }
func (x *AssigneePointer) String() string { return formatted(x) }

// GetInfo mirrors `override def info: Parser.Info = op.info`.
func (x *AssigneeField) GetInfo() reporting.ParserInfo { return AssigneeInfo(x) }
func (x *AssigneeField) String() string { return formatted(x) }

// GetInfo mirrors `override def info: Parser.Info = op.info`.
func (x *AssigneeIndex) GetInfo() reporting.ParserInfo { return AssigneeInfo(x) }
func (x *AssigneeIndex) String() string { return formatted(x) }

// GetInfo mirrors `override def info: Parser.Info = op.info`.
func (x *AccessiblePredicate) GetInfo() reporting.ParserInfo { return AccessibleInfo(x) }
func (x *AccessiblePredicate) String() string { return formatted(x) }
func (*AccessiblePredicate) isNode() {}

// GetInfo mirrors `override def info: Parser.Info = op.info`.
func (x *AccessibleExprAccess) GetInfo() reporting.ParserInfo { return AccessibleInfo(x) }
func (x *AccessibleExprAccess) String() string { return formatted(x) }

// GetInfo mirrors `override def info: Parser.Info = op.info`.
func (x *AccessibleAddress) GetInfo() reporting.ParserInfo { return AccessibleInfo(x) }
func (x *AccessibleAddress) String() string { return formatted(x) }

// GetInfo mirrors `override def info: Parser.Info = op.info`.
func (x *AccessiblePredExpr) GetInfo() reporting.ParserInfo { return AccessibleInfo(x) }
func (x *AccessiblePredExpr) String() string { return formatted(x) }

// GetInfo mirrors `override def info: Parser.Info = op.info`.
func (x *AddressableVar) GetInfo() reporting.ParserInfo { return AddressableInfo(x) }
func (x *AddressableVar) String() string { return formatted(x) }

// GetInfo mirrors `override def info: Parser.Info = op.info`.
func (x *AddressableGlobalVar) GetInfo() reporting.ParserInfo { return AddressableInfo(x) }
func (x *AddressableGlobalVar) String() string { return formatted(x) }

// GetInfo mirrors `override def info: Parser.Info = op.info`.
func (x *AddressablePointer) GetInfo() reporting.ParserInfo { return AddressableInfo(x) }
func (x *AddressablePointer) String() string { return formatted(x) }

// GetInfo mirrors `override def info: Parser.Info = op.info`.
func (x *AddressableField) GetInfo() reporting.ParserInfo { return AddressableInfo(x) }
func (x *AddressableField) String() string { return formatted(x) }

// GetInfo mirrors `override def info: Parser.Info = op.info`.
func (x *AddressableIndex) GetInfo() reporting.ParserInfo { return AddressableInfo(x) }
func (x *AddressableIndex) String() string { return formatted(x) }

func (x *ParameterIn) String() string { return formatted(x) }

func (x *ParameterOut) String() string { return formatted(x) }

func (x *GlobalConstVal) String() string { return formatted(x) }

// isAccess mirrors `x.isInstanceOf[Access]`.
func isAccess(x any) bool { _, ok := x.(*Access); return ok }

// isAccessiblePredicate mirrors `x.isInstanceOf[AccessiblePredicate]`.
func isAccessiblePredicate(x any) bool { _, ok := x.(*AccessiblePredicate); return ok }

// isChannelT mirrors `x.isInstanceOf[ChannelT]`.
func isChannelT(x any) bool { _, ok := x.(*ChannelT); return ok }

// isPermissionT mirrors `x.isInstanceOf[PermissionT]`.
func isPermissionT(x any) bool { _, ok := x.(*PermissionT); return ok }

// isPointerT mirrors `x.isInstanceOf[PointerT]`.
func isPointerT(x any) bool { _, ok := x.(*PointerT); return ok }

// EqualTypes mirrors `==` on Type: case-class equality over the constructor arguments,
// including addressability; a Field is compared without its info (second parameter list).
func EqualTypes(left, right Type) bool {
	switch l := left.(type) {
	case *BoolT:
		r, ok := right.(*BoolT)
		return ok && l.Addressability == r.Addressability
	case *IntT:
		r, ok := right.(*IntT)
		return ok && l.Addressability == r.Addressability && util.EqualIntegerKinds(l.Kind, r.Kind)
	case *Float32T:
		r, ok := right.(*Float32T)
		return ok && l.Addressability == r.Addressability
	case *Float64T:
		r, ok := right.(*Float64T)
		return ok && l.Addressability == r.Addressability
	case *StringT:
		r, ok := right.(*StringT)
		return ok && l.Addressability == r.Addressability
	case *VoidT:
		_, ok := right.(*VoidT)
		return ok
	case *FunctionT:
		r, ok := right.(*FunctionT)
		return ok && equalAll(l.Args, r.Args, EqualTypes) && equalAll(l.Res, r.Res, EqualTypes) && l.Addressability == r.Addressability
	case *PermissionT:
		r, ok := right.(*PermissionT)
		return ok && l.Addressability == r.Addressability
	case *SortT:
		_, ok := right.(*SortT)
		return ok
	case *ArrayT:
		r, ok := right.(*ArrayT)
		return ok && l.Length.Cmp(r.Length) == 0 && EqualTypes(l.Elems, r.Elems) && l.Addressability == r.Addressability
	case *SliceT:
		r, ok := right.(*SliceT)
		return ok && EqualTypes(l.Elems, r.Elems) && l.Addressability == r.Addressability
	case *MapT:
		r, ok := right.(*MapT)
		return ok && EqualTypes(l.Keys, r.Keys) && EqualTypes(l.Values, r.Values) && l.Addressability == r.Addressability
	case *SequenceT:
		r, ok := right.(*SequenceT)
		return ok && EqualTypes(l.T, r.T) && l.Addressability == r.Addressability
	case *SetT:
		r, ok := right.(*SetT)
		return ok && EqualTypes(l.T, r.T) && l.Addressability == r.Addressability
	case *MultisetT:
		r, ok := right.(*MultisetT)
		return ok && EqualTypes(l.T, r.T) && l.Addressability == r.Addressability
	case *MathMapT:
		r, ok := right.(*MathMapT)
		return ok && EqualTypes(l.Keys, r.Keys) && EqualTypes(l.Values, r.Values) && l.Addressability == r.Addressability
	case *OptionT:
		r, ok := right.(*OptionT)
		return ok && EqualTypes(l.T, r.T) && l.Addressability == r.Addressability
	case *DefinedT:
		r, ok := right.(*DefinedT)
		return ok && l.Name == r.Name && l.Addressability == r.Addressability
	case *PointerT:
		r, ok := right.(*PointerT)
		return ok && EqualTypes(l.T, r.T) && l.Addressability == r.Addressability
	case *TupleT:
		r, ok := right.(*TupleT)
		return ok && equalAll(l.Ts, r.Ts, EqualTypes) && l.Addressability == r.Addressability
	case *PredT:
		r, ok := right.(*PredT)
		return ok && equalAll(l.Args, r.Args, EqualTypes) && l.Addressability == r.Addressability
	case *StructT:
		r, ok := right.(*StructT)
		return ok && equalAll(l.Fields.Values(), r.Fields.Values(), equalFields) && l.Ghost == r.Ghost && l.Addressability == r.Addressability
	case *InterfaceT:
		r, ok := right.(*InterfaceT)
		return ok && l.Name == r.Name && l.Addressability == r.Addressability
	case *DomainT:
		r, ok := right.(*DomainT)
		return ok && l.Name == r.Name && l.Addressability == r.Addressability
	case *AdtT:
		r, ok := right.(*AdtT)
		return ok && l.Name == r.Name && l.DefinedName == r.DefinedName && l.Addressability == r.Addressability
	case *AdtClauseT:
		r, ok := right.(*AdtClauseT)
		return ok && l.Name == r.Name && EqualTypes(l.AdtT, r.AdtT) && equalAll(l.Fields, r.Fields, equalFields) && l.Addressability == r.Addressability
	case *ChannelT:
		r, ok := right.(*ChannelT)
		return ok && EqualTypes(l.Elem, r.Elem) && l.Addressability == r.Addressability
	}
	panic("EqualTypes: unmatched type")
}

// equalFields mirrors `==` on Field.
func equalFields(l, r *Field) bool {
	return l.Name == r.Name && EqualTypes(l.Typ, r.Typ) && l.Ghost == r.Ghost
}


func zeroBigInt() *big.Int { return new(big.Int) }

// allExclusive mirrors `xs.forall(_.addressability == Addressability.Exclusive)`.
func allExclusive(xs []Type) bool {
	for _, x := range xs {
		if x.GetAddressability() != theory.Exclusive { return false }
	}
	return true
}

// allExprOrAccess mirrors `tuple.forall(x => x.isInstanceOf[Expr] || x.isInstanceOf[Access])`.
func allExprOrAccess(tuple []Node) bool {
	for _, x := range tuple {
		if _, ok := x.(Expr); !ok && !isAccess(x) { return false }
	}
	return true
}

// binaryIntExprTyp mirrors BinaryIntExpr's `override def typ`. The result is always exclusive:
// a binary expression is not addressable. As upstream, a defined type merged with an unbounded
// integer is taken without checking that its underlying type is an integer type.
func binaryIntExprTyp(x BinaryIntExpr) Type {
	l, r := x.GetLeft().GetTyp(), x.GetRight().GetTyp()
	lInt, lIsInt := l.(*IntT)
	rInt, rIsInt := r.(*IntT)
	if lIsInt && rIsInt {
		return NewIntT(theory.Exclusive, util.MergeIntegerKinds(lInt.Kind, rInt.Kind))
	}
	if _, ok := l.(*DefinedT); ok && rIsInt && util.EqualIntegerKinds(util.UnboundedInteger, rInt.Kind) {
		return l.WithAddressability(theory.Exclusive)
	}
	if _, ok := r.(*DefinedT); ok && lIsInt && util.EqualIntegerKinds(util.UnboundedInteger, lInt.Kind) {
		return r.WithAddressability(theory.Exclusive)
	}
	if l.EqualsWithoutMod(r) {
		return l.WithAddressability(theory.Exclusive)
	}
	util.Violation("cannot merge types " + l.String() + " and " + r.String())
	return nil
}

// compareProxy mirrors Proxy's `override def compare(that: Proxy): Int = name.compare(that.name)`.
func compareProxy(x, that Proxy) int { return compareStrings(x.GetName(), that.GetName()) }

// compareMemberProxy mirrors MemberProxy's `override def compare`: member proxies are ordered by
// uniqueName, and against any other proxy by name.
func compareMemberProxy(x MemberProxy, that Proxy) int {
	if m, ok := that.(MemberProxy); ok {
		return compareStrings(x.GetUniqueName(), m.GetUniqueName())
	}
	return compareProxy(x, that)
}

// compareStrings orders like java.lang.String.compareTo, i.e. by UTF-16 code units.
func compareStrings(a, b string) int { return slices.Compare(utf16.Encode([]rune(a)), utf16.Encode([]rune(b))) }

// emptyInterfaceName is Names.emptyInterface (translator/Names.scala:124); translator imports
// this package, so the constant is repeated here.
const emptyInterfaceName = "empty_interface"

// formatted mirrors Node's `lazy val formatted: String = pretty()` with the default printer.
func formatted(n Node) string {
    if state,ok:=selectedSourceNodeLazy(n);ok{
        return state.formatted.get(&state.monitor,func()string{return sourceInternalPrinters().normal.FormatNode(n)})
    }
    return sourceInternalPrinters().normal.FormatNode(n)
}

// typesOf mirrors `xs.map(_.typ)`.
func typesOf[E Typed](xs []E) []Type {
	out := make([]Type, len(xs))
	for i, x := range xs {
		out[i] = x.GetTyp()
	}
	return out
}

// withAddressabilityAll mirrors `ts.map(_.withAddressability(addressability))`.
func withAddressabilityAll(ts []Type, addressability theory.Addressability) []Type {
	out := make([]Type, len(ts))
	for i, t := range ts {
		out[i] = t.WithAddressability(addressability)
	}
	return out
}

// zipForall mirrors `xs.zip(ys).forall(f)`: the longer side's surplus is ignored.
func zipForall[E any](xs, ys []E, f func(l, r E) bool) bool {
	for i := 0; i < len(xs) && i < len(ys); i++ {
		if !f(xs[i], ys[i]) { return false }
	}
	return true
}

// equalAll mirrors `==` on Vector.
func equalAll[E any](xs, ys []E, f func(l, r E) bool) bool { return len(xs) == len(ys) && zipForall(xs, ys, f) }
