// Source: resolution/NameResolution.scala and property/Addressability.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
	"fmt"
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

type scopedDefEntity struct {
	c st.ContextualTypeContext
	parent scopedNodeRelation
	enclosing *scopedMayInit
	ghost *sourcebase.ScopedCachedAttribute[ast.PNode,bool]
	param *sourcebase.ScopedCachedAttribute[ast.PParameter,bool]
	receiver *sourcebase.ScopedCachedAttribute[ast.PReceiver,bool]
	def *sourcebase.ScopedCachedAttribute[ast.PDefLikeId,st.Entity]
}

func newScopedDefEntity(c st.ContextualTypeContext,d *sourcebase.Decorators[ast.PNode],parent scopedNodeRelation,enclosing *scopedMayInit) *scopedDefEntity {
	t:=&scopedDefEntity{c:c,parent:parent,enclosing:enclosing}
	t.ghost=sourcebase.ScopedDown("isEnclosingGhost",d,nodeReceiver[ast.PNode],
		func(*sourcebase.AttributeScope,ast.PNode) bool { return false },
		func(_ *sourcebase.AttributeScope,n ast.PNode) (bool,bool) {
			switch n.(type) { case ast.PGhostifier,ast.PGhostNode: return true,true }
			return false,false
		})
	t.param=&sourcebase.ScopedCachedAttribute[ast.PParameter,bool]{
		Name:"canParameterBeUsedAsShared",Node:nodeReceiver[ast.PParameter],Compute:t.parameterSharedIn,
	}
	t.receiver=&sourcebase.ScopedCachedAttribute[ast.PReceiver,bool]{
		Name:"canReceiverBeUsedAsShared",Node:nodeReceiver[ast.PReceiver],Compute:t.receiverSharedIn,
	}
	t.def=&sourcebase.ScopedCachedAttribute[ast.PDefLikeId,st.Entity]{
		Name:"defEntity",Node:nodeReceiver[ast.PDefLikeId],Compute:t.compute,
	}
	return t
}
func (t *scopedDefEntity) EnclosingGhostIn(s *sourcebase.AttributeScope,n ast.PNode) bool { return t.ghost.ApplyIn(s,n) }
func (t *scopedDefEntity) DefIn(s *sourcebase.AttributeScope,n ast.PDefLikeId) st.Entity { return t.def.ApplyIn(s,n) }
func (t *scopedDefEntity) up(n ast.PNode) ast.PNode {
	p:=t.parent.Apply(n)
	if len(p)==1 { return p[0] }
	return nil
}
func scopedBodyShared(b ast.SourceAstOption[*ast.SourceBodyPair],name string) bool {
	return b.IsDefined() && containsName(b.Get().First().ShareableParameters.Values(),name)
}
func (t *scopedDefEntity) parameterSharedIn(s *sourcebase.AttributeScope,n ast.PParameter) bool {
	switch x:=n.(type) {
	case *ast.PNamedParameter:
		switch root:=t.enclosing.codeRoot.ApplyIn(s,x).(type) {
		case *ast.PMethodDecl: return scopedBodyShared(root.Body,x.Id.Name)
		case *ast.PFunctionDecl: return scopedBodyShared(root.Body,x.Id.Name)
		case *ast.PClosureDecl: return scopedBodyShared(root.Body,x.Id.Name)
		}
		return false
	case *ast.PUnnamedParameter: return false
	case *ast.PExplicitGhostParameter: return t.param.ApplyIn(s,x.Actual)
	}
	util.Violation(fmt.Sprintf("unmatched parameter %v",n)); return false
}
func (t *scopedDefEntity) receiverSharedIn(s *sourcebase.AttributeScope,n ast.PReceiver) bool {
	switch x:=n.(type) {
	case *ast.PNamedReceiver:
		switch root:=t.enclosing.codeRoot.ApplyIn(s,x).(type) {
		case *ast.PMethodDecl: return scopedBodyShared(root.Body,x.Id.Name)
		case *ast.PFunctionDecl: return scopedBodyShared(root.Body,x.Id.Name)
		}
		return false
	case *ast.PUnnamedReceiver: return false
	}
	util.Violation(fmt.Sprintf("unmatched receiver %v",n)); return false
}
func (t *scopedDefEntity) compute(s *sourcebase.AttributeScope,id ast.PDefLikeId) st.Entity {
	if w,ok:=id.(*ast.PWildcard); ok { return st.NewWildcard(w,t.c) }
	p:=t.up(id)
	if p==nil { util.Violation("Only the root has no parent, but got "+id.String()) }
	ghost:=t.EnclosingGhostIn(s,id)
	switch x:=p.(type) {
	case *ast.PConstSpec:
		i:=indexWhereId(x.Left.Values(),id)
		if property.StrictAssignMode(x.Left.Len(),x.Right.Len())==property.Single {
			switch n:=x.Left.At(i).(type) {
			case *ast.PIdnDef: return st.NewSingleConstant(x,n,x.Right.At(i),x.Typ,ghost,t.c)
			case *ast.PWildcard: return st.NewWildcard(n,t.c)
			}
		}
		return st.NewUnknownEntity()
	case *ast.PVarDecl:
		j:=indexWhereId(x.Left.Values(),id)
		_,global:=t.enclosing.codeRoot.ApplyIn(s,x).(*ast.PPackage)
		switch property.StrictAssignMode(x.Left.Len(),x.Right.Len()) {
		case property.Single:
			if global { return st.NewGlobalVariable(x,j,ast.NewSourceAstSome(x.Right.At(j)),x.Typ,ghost,x.Addressable.At(j),true,t.c) }
			return st.NewSingleLocalVariable(ast.NewSourceAstSome(x.Right.At(j)),x.Typ,x,ghost,x.Addressable.At(j),t.c)
		case property.Multi:
			if global {
				value:=vectorHeadAstOption(x.Right.Values())
				return st.NewGlobalVariable(x,j,value,x.Typ,ghost,x.Addressable.At(j),false,t.c)
			}
			return st.NewMultiLocalVariable(j,x.Right.At(0),ghost,x.Addressable.At(j),t.c)
		default:
			if x.Right.Len()==0 {
				if global { return st.NewGlobalVariable(x,j,ast.NewSourceAstNone[ast.PExpression](),x.Typ,ghost,x.Addressable.At(j),true,t.c) }
				return st.NewSingleLocalVariable(ast.NewSourceAstNone[ast.PExpression](),x.Typ,x,ghost,x.Addressable.At(j),t.c)
			}
		}
		return st.NewUnknownEntity()
	case *ast.PAssignSuchThat: return st.NewSingleLocalVariable(ast.NewSourceAstNone[ast.PExpression](),ast.NewSourceAstSome(x.Typ),x,true,false,t.c)
	case *ast.PTypeDef: return st.NewNamedType(x,ghost,t.c)
	case *ast.PTypeAlias: return st.NewTypeAlias(x,ghost,t.c)
	case *ast.PFunctionDecl: return st.NewScopedSourceFunction(x,ghost,t.c)
	case *ast.PMethodDecl: return st.NewScopedSourceMethodImpl(x,ghost,t.c)
	case *ast.PMethodSig:
		if itf,ok:=t.up(x).(*ast.PInterfaceType); ok { return st.NewScopedSourceMethodSpec(x,itf,x.IsGhost,t.c) }
	case *ast.PFieldDecl:
		if ds,ok:=t.up(x).(*ast.PFieldDecls); ok {
			if _,ex:=t.up(ds).(*ast.PExplicitGhostStructClause); ex { return st.NewField(x,true,t.c) }
		}
		return st.NewField(x,false,t.c)
	case *ast.PEmbeddedDecl:
		_,explicit:=t.up(x).(*ast.PExplicitGhostStructClause)
		return st.NewEmbbed(x,explicit,t.c)
	case *ast.PNamedParameter:
		if _,result:=t.up(x).(*ast.PResult); result { return st.NewOutParameter(x,ghost,t.param.ApplyIn(s,x),t.c) }
		return st.NewInParameter(x,ghost,t.param.ApplyIn(s,x),t.c)
	case *ast.PNamedReceiver: return st.NewReceiverParameter(x,ghost,t.receiver.ApplyIn(s,x),t.c)
	case *ast.PTypeSwitchStmt: return st.NewTypeSwitchVariable(x,ghost,false,t.c)
	case ast.PImport: return st.NewImport(x,t.c)
	case *ast.PFunctionLit: return st.NewScopedSourceClosure(x,ghost,t.c)
	case *ast.PBoundVariable: return st.NewBoundVariable(x,t.c)
	case *ast.PFPredicateDecl: return st.NewScopedSourceFPredicate(x,t.c)
	case *ast.PClosureSpecDecl: return st.NewScopedSourceClosureSpec(x,t.c)
	case *ast.PMPredicateDecl: return st.NewScopedSourceMPredicateImpl(x,t.c)
	case *ast.PMPredicateSig:
		if itf,ok:=t.up(x).(*ast.PInterfaceType); ok { return st.NewScopedSourceMPredicateSpec(x,itf,t.c) }
	case *ast.PDomainFunction:
		if domain,ok:=t.up(x).(*ast.PDomainType); ok { return st.NewScopedSourceDomainFunction(x,domain,t.c) }
	case *ast.PAdtClause:
		if adt,ok:=t.up(x).(*ast.PAdtType); ok {
			if def,ok:=t.up(adt).(*ast.PTypeDef); ok { return st.NewAdtClause(x,def,t.c) }
		}
	case *ast.PMatchBindVar:
		switch q:=t.up(x).(type) {
		case *ast.PMatchExpCase:
			if m,ok:=t.up(q).(*ast.PMatchExp); ok { return st.NewMatchVariable(x,m.Exp,t.c) }
		case *ast.PMatchStmtCase:
			if m,ok:=t.up(q).(*ast.PMatchStatement); ok { return st.NewMatchVariable(x,m.Exp,t.c) }
		case *ast.PMatchAdt: return st.NewMatchVariable(x,q,t.c)
		}
	}
	util.Violation(fmt.Sprintf("This case should be unreachable, but got %v",p))
	return nil
}
