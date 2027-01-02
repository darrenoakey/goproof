// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/ast/frontend/Ast.scala.
package frontend

import (
	"gobra-direct/util"
	"gobra-direct/viper/rt"
	"math/big"
)

func (b *PBlock) NonEmptyStmts() SourceStatementVector {
    return b.Stmts.FilterNot(func(stmt PStatement) bool {
        switch s:=stmt.(type) {
        case *PEmptyStmt: return true
        case *PSeq: return s.NonEmptyStmts().Len()==0
        case *PBlock: return s.NonEmptyStmts().Len()==0
        default: return false
        }
    })
}
func (seq *PSeq) NonEmptyStmts() SourceStatementVector {
    return seq.Stmts.FilterNot(func(stmt PStatement) bool {
        switch s:=stmt.(type) {
        case *PEmptyStmt: return true
        case *PSeq: return s.NonEmptyStmts().Len()==0
        case *PBlock: return s.NonEmptyStmts().Len()==0
        default: return false
        }
    })
}

func (n *POutline) NonGhostChildren() []PNode          { return []PNode{n.Body} }
func (n *PClosureImplProof) NonGhostChildren() []PNode { return []PNode{n.Block} }

// The literal constructors mirror object PLiteral in src/main/scala/viper/gobra/ast/frontend/Ast.scala. Init binds each new
// node to itself, as Scala construction does.
func NewPLiteralArray(typ PType, exprs []PExpression) *PCompositeLit {
	literalType := Init(&PArrayType{Len: Init(&PIntLit{Lit: big.NewInt(int64(len(exprs))), Base: util.Decimal}), Elem: typ})
	elems := make([]*PKeyedElement, len(exprs))
	for i, e := range exprs {
		elems[i] = Init(&PKeyedElement{Key: NewSourceAstNone[PCompositeKey](), Exp: Init(&PExpCompositeVal{Exp: e})})
	}
	return Init(&PCompositeLit{Typ: literalType, Lit: Init(&PLiteralValue{Elems: NewSourceLiteralElemsVectorFromMapped(elems)})})
}
func NewPLiteralSequence(typ PType, exprs []PExpression) *PCompositeLit {
	literalType := Init(&PSequenceType{Elem: typ})
	elems := make([]*PKeyedElement, len(exprs))
	for i, e := range exprs {
		elems[i] = Init(&PKeyedElement{Key: NewSourceAstNone[PCompositeKey](), Exp: Init(&PExpCompositeVal{Exp: e})})
	}
	return Init(&PCompositeLit{Typ: literalType, Lit: Init(&PLiteralValue{Elems: NewSourceLiteralElemsVectorFromMapped(elems)})})
}
func NewPLiteralSet(typ PType, exprs []PExpression) *PCompositeLit {
	literalType := Init(&PSetType{Elem: typ})
	elems := make([]*PKeyedElement, len(exprs))
	for i, e := range exprs {
		elems[i] = Init(&PKeyedElement{Key: NewSourceAstNone[PCompositeKey](), Exp: Init(&PExpCompositeVal{Exp: e})})
	}
	return Init(&PCompositeLit{Typ: literalType, Lit: Init(&PLiteralValue{Elems: NewSourceLiteralElemsVectorFromMapped(elems)})})
}
func NewPLiteralMultiset(typ PType, exprs []PExpression) *PCompositeLit {
	literalType := Init(&PMultisetType{Elem: typ})
	elems := make([]*PKeyedElement, len(exprs))
	for i, e := range exprs {
		elems[i] = Init(&PKeyedElement{Key: NewSourceAstNone[PCompositeKey](), Exp: Init(&PExpCompositeVal{Exp: e})})
	}
	return Init(&PCompositeLit{Typ: literalType, Lit: Init(&PLiteralValue{Elems: NewSourceLiteralElemsVectorFromMapped(elems)})})
}

func NewPFunctionLit(id SourceAstOption[*PIdnDef], decl *PClosureDecl) *PFunctionLit {
	// Ast.scala's body vals capture decl's four fields eagerly, in order.
	// The derived val args = decl.args keeps the same immutable Vector.
	args := decl.Args
	result := decl.Result
	spec := decl.Spec
	body := decl.Body
	return Init(&PFunctionLit{
		Id: id, Decl: decl,
		pFunctionLitDerived: pFunctionLitDerived{args: args, result: result, spec: spec, body: body},
	})
}
// RetainedArgs projects the source body val without allocating a new Vector.
func (n *PFunctionLit) RetainedArgs() SourceParameterVector { return n.args }
func (n *PFunctionLit) GetArgs() []PParameter { return n.args.Values() }
func (n *PFunctionLit) GetResult() *PResult { return n.result }
func (n *PFunctionLit) GetSpec() *PFunctionSpec { return n.spec }
func (n *PFunctionLit) GetBody() SourceAstOption[*SourceBodyPair] { return n.body }

func NewPClosureSpecInstance(fn PNameOrDot, params SourceClosureSpecParamsVector) *PClosureSpecInstance {
	for _, p := range params.Values() {
		v, ok := p.Exp.(*PExpCompositeVal)
		rt.Require(ok && v != nil, nil)
	}
	for _, p := range params.Values() {
		if p.Key.IsDefined() {
			key, ok := p.Key.Get().(*PIdentifierKey)
			rt.Require(ok && key != nil, nil)
		}
	}
	// The source initializes these two vals after both require scans, in
	// separate collection passes. They are not lazy projections of Params.
	var keys []string
	for _, p := range params.Values() {
		if p.Key.IsDefined() {
			if key, ok := p.Key.Get().(*PIdentifierKey); ok {
				keys = append(keys, key.Id.Name)
			}
		}
	}
	keyVector := NewSourceBackendAnnotationValuesVectorFromBuilderResult(keys)
	var exprs []PExpression
	for _, p := range params.Values() {
		if v, ok := p.Exp.(*PExpCompositeVal); ok {
			exprs = append(exprs, v.Exp)
		}
	}
	return Init(&PClosureSpecInstance{
		Func: fn, Params: params,
		pClosureSpecDerived: pClosureSpecDerived{paramKeys: keyVector, paramExprs: NewSourceMeasureTupleVectorFromBuilderResult(exprs)},
	})
}
func (n *PClosureSpecInstance) ParamKeys() SourceBackendAnnotationValuesVector { return n.paramKeys }
func (n *PClosureSpecInstance) ParamExprs() SourceMeasureTupleVector { return n.paramExprs }

func NewPInvoke(base PExpressionOrType, args SourceInvokeArgsVector, spec SourceAstOption[*PClosureSpecInstance], reveal bool) *PInvoke {
	_, isExpression := base.(PExpression)
	rt.Require(isExpression || spec.IsEmpty(), nil)
	return Init(&PInvoke{Base: base, Args: args, Spec: spec, Reveal: reveal})
}

func (n *PFunctionSpec) Pres() []PExpression {
	var pres []PExpression
	for _, clause := range n.Clauses.Values() {
		switch c := clause.(type) {
		case *PRequires:
			pres = append(pres, c.Exp)
		case *PPreserves:
			pres = append(pres, c.Exp)
		}
	}
	return pres
}

func (n *PFunctionSpec) Posts() []PExpression {
	var posts []PExpression
	for _, clause := range n.Clauses.Values() {
		switch c := clause.(type) {
		case *PPreserves:
			posts = append(posts, c.Exp)
		case *PEnsures:
			posts = append(posts, c.Exp)
		}
	}
	return posts
}

func NewPMatchExp(exp PExpression, clauses SourceMatchExpClausesVector) *PMatchExp {
	// The original eager vals collect the two subclasses in separate
	// source passes, then derive hasDefault from exactly one default.
	var cases []*PMatchExpCase
	for _, c := range clauses.Values() {
		if c, ok := c.(*PMatchExpCase); ok && c != nil {
			cases = append(cases, c)
		}
	}
	caseVector := NewSourceMatchExpCasesVectorFromBuilderResult(cases)
	var defaults []*PMatchExpDefault
	for _, c := range clauses.Values() {
		if c, ok := c.(*PMatchExpDefault); ok && c != nil {
			defaults = append(defaults, c)
		}
	}
	defaultVector := NewSourceMatchExpDefaultsVectorFromBuilderResult(defaults)
	return Init(&PMatchExp{
		Exp: exp, Clauses: clauses,
		pMatchExpDerived: pMatchExpDerived{
			caseClauses: caseVector, defaultClauses: defaultVector, hasDefault: defaultVector.Len() == 1,
		},
	})
}
func (n *PMatchExp) CaseClauses() SourceMatchExpCasesVector { return n.caseClauses }
func (n *PMatchExp) DefaultClauses() SourceMatchExpDefaultsVector { return n.defaultClauses }
func (n *PMatchExp) HasDefault() bool { return n.hasDefault }

func NewSingleGhostCollectionUpdate(seq, left, right PExpression) *PGhostCollectionUpdate {
	return Init(&PGhostCollectionUpdate{Col: seq, Clauses: NewSourceGhostCollectionUpdateClausesVectorFromMapped([]*PGhostCollectionUpdateClause{Init(&PGhostCollectionUpdateClause{Left: left, Right: right})})})
}

func (n *PUnfolding) NonGhostChildren() []PNode { return []PNode{n.Op} }
func (n *PAsserting) NonGhostChildren() []PNode { return []PNode{n.Op} }
func (n *PLet) NonGhostChildren() []PNode       { return []PNode{n.Op} }

// PStructType.embedded is a source lazy val. Its state is not a case-class field.
// The private cell starts empty on each fresh product (including Duplicator copies).
type pStructTypeDerived struct {
	embedded rt.Lazy[SourceStructEmbeddedVector]
}

func (n *PStructType) Embedded() SourceStructEmbeddedVector {
	return n.embedded.Get(func() SourceStructEmbeddedVector {
		var out []*PEmbeddedDecl
		for _, c := range n.Clauses.Values() {
			switch c := c.(type) {
			case *PEmbeddedDecl:
				if c != nil { out = append(out, c) }
			case *PExplicitGhostStructClause:
				if c != nil {
					if x, ok := c.Actual.(*PEmbeddedDecl); ok && x != nil {
						out = append(out, x)
					}
				}
			}
		}
		return NewSourceStructEmbeddedVectorFromBuilderResult(out)
	})
}
func (n *PStructType) Fields() SourceFieldDeclsVector {
    var groups []SourceFieldDeclsVector
    for _,c:=range n.Clauses.Values() {
        switch c:=c.(type) {
        case *PFieldDecls:
            if c!=nil { groups=append(groups,c.Fields) }
        case *PExplicitGhostStructClause:
            if c!=nil {
                if x,ok:=c.Actual.(*PFieldDecls); ok && x!=nil { groups=append(groups,x.Fields) }
            }
        }
    }
    collected:=sourceStructFieldGroupsCollectResult(groups)
    return collected.flatten()
}

func NewPEmbeddedDecl(typ PEmbeddedType, id *PIdnDef) *PEmbeddedDecl {
	rt.Require(id.Name == typ.GetName(), nil)
	return Init(&PEmbeddedDecl{Typ: typ, Id: id})
}

func (n *PClosureSpecDecl) GetBody() SourceAstOption[*SourceBodyPair] {
	return NewSourceAstNone[*SourceBodyPair]()
}
func (n *PImplementationProof) NonGhostChildren() []PNode {
	out := make([]PNode, 0, n.MemberProofs.Len())
	for _, p := range n.MemberProofs.Values() {
		out = append(out, p)
	}
	return out
}
func (n *PMethodImplementationProof) NonGhostChildren() []PNode {
	out := []PNode{n.Receiver, n.Result}
	for _, a := range n.Args.Values() {
		out = append(out, a)
	}
	if n.Body.IsDefined() {
		out = append(out, n.Body.Get().Second())
	}
	return out
}

const LHSLabel = "#lhs"

func (*PWildcard) GetName() string { return "_" }

func (n *PEmbeddedName) GetName() string          { return n.Typ.GetName() }
func (n *PEmbeddedPointer) GetName() string       { return n.Typ.GetName() }
func (n *PNamedParameter) GetType() PType         { return n.Typ }
func (n *PUnnamedParameter) GetType() PType       { return n.Typ }
func (n *PExplicitGhostParameter) GetType() PType { return n.Actual.GetType() }
// Ast.scala:660–661. PTypeName.name is an eager trait val, not a product field.
type pTypeNameDerived struct { name string }

func NewPNamedOperand(id *PIdnUse) *PNamedOperand {
	return Init(&PNamedOperand{Id: id, pTypeNameDerived: pTypeNameDerived{name: id.Name}})
}
func NewPDot(base PExpressionOrType, id *PIdnUse) *PDot {
	return Init(&PDot{Base: base, Id: id, pTypeNameDerived: pTypeNameDerived{name: id.Name}})
}
func (n *PNamedOperand) GetName() string          { return n.name }
func (n *PDot) GetName() string                   { return n.name }
func UnapplyPUnqualifiedTypeName(n PUnqualifiedTypeName) AstOption[string] {
	return NewAstSome(n.GetName())
}
func (n *PIdnDef) GetName() string                     { return n.Name }
func (n *PIdnUse) GetName() string                     { return n.Name }
func (n *PIdnUnk) GetName() string                     { return n.Name }
func (n *PLabelDef) GetName() string                   { return n.Name }
func (n *PLabelUse) GetName() string                   { return n.Name }
func (n *PPkgDef) GetName() string                     { return n.Name }
func (n *PPkgUse) GetName() string                     { return n.Name }
func (*PBoolType) GetName() string                     { return "bool" }
func (n *PBoolType) GetIdentifier() PUseLikeId         { return n }
func (*PStringType) GetName() string                   { return "string" }
func (n *PStringType) GetIdentifier() PUseLikeId       { return n }
func (*PPermissionType) GetName() string               { return "perm" }
func (n *PPermissionType) GetIdentifier() PUseLikeId   { return n }
func (*PIntegerGhostType) GetName() string             { return "integer" }
func (n *PIntegerGhostType) GetIdentifier() PUseLikeId { return n }
func (*PIntType) GetName() string                      { return "int" }
func (n *PIntType) GetIdentifier() PUseLikeId          { return n }
func (*PInt8Type) GetName() string                     { return "int8" }
func (n *PInt8Type) GetIdentifier() PUseLikeId         { return n }
func (*PInt16Type) GetName() string                    { return "int16" }
func (n *PInt16Type) GetIdentifier() PUseLikeId        { return n }
func (*PInt32Type) GetName() string                    { return "int32" }
func (n *PInt32Type) GetIdentifier() PUseLikeId        { return n }
func (*PInt64Type) GetName() string                    { return "int64" }
func (n *PInt64Type) GetIdentifier() PUseLikeId        { return n }
func (*PRune) GetName() string                         { return "rune" }
func (n *PRune) GetIdentifier() PUseLikeId             { return n }
func (*PUIntType) GetName() string                     { return "uint" }
func (n *PUIntType) GetIdentifier() PUseLikeId         { return n }
func (*PUInt8Type) GetName() string                    { return "uint8" }
func (n *PUInt8Type) GetIdentifier() PUseLikeId        { return n }
func (*PUInt16Type) GetName() string                   { return "uint16" }
func (n *PUInt16Type) GetIdentifier() PUseLikeId       { return n }
func (*PUInt32Type) GetName() string                   { return "uint32" }
func (n *PUInt32Type) GetIdentifier() PUseLikeId       { return n }
func (*PUInt64Type) GetName() string                   { return "uint64" }
func (n *PUInt64Type) GetIdentifier() PUseLikeId       { return n }
func (*PByte) GetName() string                         { return "byte" }
func (n *PByte) GetIdentifier() PUseLikeId             { return n }
func (*PUIntPtr) GetName() string                      { return "uintptr" }
func (n *PUIntPtr) GetIdentifier() PUseLikeId          { return n }
func (*PFloat32) GetName() string                      { return "float32" }
func (n *PFloat32) GetIdentifier() PUseLikeId          { return n }
func (*PFloat64) GetName() string                      { return "float64" }
func (n *PFloat64) GetIdentifier() PUseLikeId          { return n }

// Original PFunctionSpec.posts is a def: each call collects all matching
// clause expressions, returning the canonical empty or a fresh retained
// source expression Vector. Ordinary native Posts projection is unchanged.
func(n *PFunctionSpec)ScopedSourcePosts()SourceMeasureTupleVector{
    var posts []PExpression
    for _,clause:=range n.Clauses.Values(){
        switch c:=clause.(type){
        case *PPreserves:posts=append(posts,c.Exp)
        case *PEnsures:posts=append(posts,c.Exp)
        }
    }
    return NewSourceMeasureTupleVectorFromBuilderResult(posts)
}

// Actual PFunctionSpec pres/posts are independent clauses.collect
// source Vector results, not a cached or combined projection.
func(n *PFunctionSpec)SourcePresExpressions()util.SourceWriterEffectVector[PExpression]{
    clauses:=n.Clauses
    var out []PExpression
    for i:=0;i<clauses.Len();i++{
        switch c:=clauses.At(i).(type){
        case *PRequires:if c!=nil{out=append(out,c.Exp)}
        case *PPreserves:if c!=nil{out=append(out,c.Exp)}
        }
    }
    return util.SourceWriterVectorFromMappedResult(SourceCanonicalVector0Reference(),out)
}
func(n *PFunctionSpec)SourcePostsExpressions()util.SourceWriterEffectVector[PExpression]{
    clauses:=n.Clauses
    var out []PExpression
    for i:=0;i<clauses.Len();i++{
        switch c:=clauses.At(i).(type){
        case *PPreserves:if c!=nil{out=append(out,c.Exp)}
        case *PEnsures:if c!=nil{out=append(out,c.Exp)}
        }
    }
    return util.SourceWriterVectorFromMappedResult(SourceCanonicalVector0Reference(),out)
}
