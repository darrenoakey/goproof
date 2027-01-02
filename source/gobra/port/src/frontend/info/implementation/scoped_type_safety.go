// Pinned TypeTyping.scala / ExprTyping.scala conjunction and leaf safety.
package implementation

import (
	"fmt"
	"math/big"
	ast "gobra-direct/ast/frontend"
 st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

type scopedTypeSafetyFrontier struct {
	// Concrete Map/Struct/Interface checks are separate unresolved producers.
	mapType sourcebase.ScopedEval[*ast.PMapType,[]sourcebase.Message]
	structType func(*sourcebase.AttributeScope,*ast.PStructType,bool) []sourcebase.Message
	iface sourcebase.ScopedEval[*ast.PInterfaceType,[]sourcebase.Message]
	adtMemberErrors func(*sourcebase.AttributeScope,*st.AdtT,*ast.PAdtType) []sourcebase.Message
}

type scopedTypeSafety struct {
	parent scopedNodeRelation
	children *scopedChildValidity
	ambiguity *scopedAmbiguity
	constantInt func(*sourcebase.AttributeScope,ast.PExpression) (*big.Int,bool)
	adt sourcebase.ScopedEval[*ast.PAdtType,*st.AdtT]
	adtConstructorErrors func(*sourcebase.AttributeScope,*st.AdtT,*ast.PAdtType) []sourcebase.Message
	exprDef ScopedWellDefinedness[ast.PExpression]
	exprAndTypeDef ScopedWellDefinedness[ast.PExpressionAndType]
	scopedTypeSafetyFrontier
	isType ScopedWellDefinedness[ast.PExpressionOrType]
	isExpr ScopedWellDefinedness[ast.PExpressionOrType]
	wellDef ScopedWellDefinedness[ast.PType]
	andType ScopedWellDefinedness[ast.PType]
	andExpr ScopedWellDefinedness[ast.PExpression]
}
func scopedAppendMessages(l,r []sourcebase.Message) []sourcebase.Message {
	out:=make([]sourcebase.Message,0,len(l)+len(r))
	out=append(out,l...)
	return append(out,r...)
}
func newScopedTypeSafety(t *scopedTypeSafety) *scopedTypeSafety {
	t.isType=ScopedWellDef("isType",func(s *sourcebase.AttributeScope,n ast.PExpressionOrType) bool {
		return t.children.visitChildren(s,n)
	},func(s *sourcebase.AttributeScope,n ast.PExpressionOrType) []sourcebase.Message {
		_,ty:=t.ambiguity.ExprOrTypeIn(s,n)
		return sourceGhostError(n,"expected type, but got "+n.String(),ty==nil).values()
	})
	t.isExpr=ScopedWellDef("isExpr",func(s *sourcebase.AttributeScope,n ast.PExpressionOrType) bool {
		return t.children.visitChildren(s,n)
	},func(s *sourcebase.AttributeScope,n ast.PExpressionOrType) []sourcebase.Message {
		e,_:=t.ambiguity.ExprOrTypeIn(s,n)
		return sourceGhostError(n,"expected expression, but got "+n.String(),e==nil).values()
	})
	t.wellDef=newScopedTypeWellDef(t.children,t.actualIn,t.ghostIn)
	t.andType=ScopedWellDef("wellDefAndType",func(s *sourcebase.AttributeScope,n ast.PType) bool { return t.children.visitChildren(s,n) },
		func(s *sourcebase.AttributeScope,n ast.PType) []sourcebase.Message {
			return scopedAppendMessages(t.wellDef.OutIn(s,n),t.isType.OutIn(s,n))
		})
	t.andExpr=ScopedWellDef("wellDefAndExpr",func(s *sourcebase.AttributeScope,n ast.PExpression) bool { return t.children.visitChildren(s,n) },
		func(s *sourcebase.AttributeScope,n ast.PExpression) []sourcebase.Message {
			return scopedAppendMessages(t.exprDef.OutIn(s,n),t.isExpr.OutIn(s,n))
		})
	return t
}
func (t *scopedTypeSafety) actualIn(s *sourcebase.AttributeScope,n ast.PActualType) []sourcebase.Message {
	switch x:=n.(type) {
	case *ast.PArrayType:
		first:=t.isType.OutIn(s,x.Elem)
		if v,ok:=t.constantInt(s,x.Len); ok {
			return scopedAppendMessages(first,sourceGhostError(x.Len,fmt.Sprintf("array length should be positive, but got %v",v),v.Sign()<0).values())
		}
		return scopedAppendMessages(first,sourceGhostError(x,"expected constant array length, but got "+x.Len.String(),true).values())
	case *ast.PVariadicType: return t.isType.OutIn(s,x.Elem)
	case *ast.PSliceType: return t.isType.OutIn(s,x.Elem)
	case *ast.PBiChannelType: return t.isType.OutIn(s,x.Elem)
	case *ast.PSendChannelType: return t.isType.OutIn(s,x.Elem)
	case *ast.PRecvChannelType: return t.isType.OutIn(s,x.Elem)
	case *ast.PMethodReceiveName: return t.isType.OutIn(s,x.Typ)
	case *ast.PMethodReceiveActualPointer: return t.isType.OutIn(s,x.Typ)
	case *ast.PFunctionType: return sourcebase.NoMessages()
	case *ast.PMapType: return t.mapType(s,x)
	case *ast.PStructType:
		if parents:=t.parent.Apply(x); len(parents)==1 {
			if _,ghost:=parents[0].(*ast.PExplicitGhostStructType); ghost { return sourcebase.NoMessages() }
		}
		return t.structType(s,x,false)
	case *ast.PInterfaceType: return t.iface(s,x)
	case ast.PExpressionAndType: return scopedAppendMessages(t.exprAndTypeDef.OutIn(s,x),t.isType.OutIn(s,x))
	}
	util.Violation(fmt.Sprintf("unmatched actual type %v",n)); return nil
}

func (t *scopedTypeSafety) ghostIn(s *sourcebase.AttributeScope,n ast.PGhostType) []sourcebase.Message {
    switch x:=n.(type) {
    case *ast.PPermissionType,*ast.PIntegerGhostType,*ast.PDomainType,*ast.PPredType:
        return sourcebase.NoMessages()
    case *ast.PSequenceType: return t.isType.OutIn(s,x.Elem)
    case *ast.PSetType: return t.isType.OutIn(s,x.Elem)
    case *ast.PMultisetType: return t.isType.OutIn(s,x.Elem)
    case *ast.PMathematicalMapType: return scopedAppendMessages(t.isType.OutIn(s,x.Keys),t.isType.OutIn(s,x.Values))
    case *ast.POptionType: return t.isType.OutIn(s,x.Elem)
    case *ast.PGhostPointerType: return t.isType.OutIn(s,x.Elem)
    case *ast.PGhostSliceType: return t.isType.OutIn(s,x.Elem)
    case *ast.PMethodReceiveGhostPointer: return t.isType.OutIn(s,x.Typ)
    case *ast.PExplicitGhostStructType: return t.structType(s,x.Actual,true)
    case *ast.PAdtType:
        if parents:=t.parent.Apply(x); len(parents)==1 {
            if _,ok:=parents[0].(*ast.PTypeDef); ok {
                typ:=t.adt(s,x)
                return scopedAppendMessages(t.adtConstructorErrors(s,typ,x),t.adtMemberErrors(s,typ,x))
            }
        }
        return sourceGhostError(x,"Adt types are only allowed within type declarations.",true).values()
    }
    util.Violation(fmt.Sprintf("unmatched ghost type %v",n)); return nil
}
