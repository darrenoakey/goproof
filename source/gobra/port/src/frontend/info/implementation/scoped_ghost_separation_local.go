// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostWellDef.scala memberGhostSeparation, typeGhostSeparation and miscGhostSeparation.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/sourcebase"
)

// All edges receive the same scope from the enclosing separation gate.
type scopedGhostLocalRules struct {
	isGhostType sourcebase.ScopedEval[ast.PType, bool]
	enclosing   sourcebase.ScopedEval[ast.PNode, bool]
	nonGhost    sourcebase.ScopedEval[ast.PNode, bool]
}

func (g scopedGhostLocalRules) memberIn(s *sourcebase.AttributeScope, n ast.PMember) []sourcebase.Message {
	switch x := n.(type) {
	case *ast.PExplicitGhostMember, ast.PGhostMember:
		return sourcebase.NoMessages()
	case *ast.PVarDecl:
		if x.Typ.IsDefined() {
			return g.actualTypeIn(s, x, x.Typ.Get())
		}
		return sourcebase.NoMessages()
	case *ast.PTypeDef:
		return g.typeDeclIn(s,x)
	case *ast.PTypeAlias:
		return g.typeDeclIn(s,x)
	}
	if g.enclosing(s, n) {
		return sourcebase.NoMessages()
	}
	if m, ok := n.(*ast.PMethodDecl); ok {
		var typ ast.PType
		switch recv := m.Receiver.(type) {
		case *ast.PNamedReceiver:
			typ = recv.Typ
		case *ast.PUnnamedReceiver:
			typ = recv.Typ
		default:
			panic(fmt.Sprintf("unmatched method receiver %T", recv))
		}
		return sourceGhostError(m, "ghost error: expected an actual receiver type", g.isGhostType(s, typ) && !g.enclosing(s, m)).values()
	}
	return sourcebase.NoMessages()
}

func (g scopedGhostLocalRules) typeDeclIn(s *sourcebase.AttributeScope, decl ast.PTypeDecl) []sourcebase.Message {
    out:=g.actualTypeDemandIn(s,decl,decl.GetRight)
    label:=fmt.Sprintf("ghost error: expected a ghost type but found %v",decl.GetRight())
    return sourceGhostMessageConcat(out,sourceGhostError(decl,label,!g.isGhostType(s,decl.GetRight())&&g.enclosing(s,decl))).values()
}

func (g scopedGhostLocalRules) actualTypeDemandIn(s *sourcebase.AttributeScope,n ast.PNode,typ func()ast.PType)sourceGhostMessagesVector{
    label:=fmt.Sprintf("ghost error: expected an actual type but found %v",typ())
    return sourceGhostError(n,label,g.isGhostType(s,typ())&&!g.enclosing(s,n))
}

func (g scopedGhostLocalRules) actualTypeIn(s *sourcebase.AttributeScope,n ast.PNode,typ ast.PType)[]sourcebase.Message {
    return g.actualTypeDemandIn(s,n,func()ast.PType{return typ}).values()
}

func (g scopedGhostLocalRules) typeIn(s *sourcebase.AttributeScope, n ast.PType) []sourcebase.Message {
	switch x := n.(type) {
	case ast.PGhostType:
		return sourcebase.NoMessages()
	case *ast.PStructType:
		out:=newSourceGhostMessagesBuilder()
        for _,f:=range x.Fields().Values(){
            out.addAll(g.actualTypeDemandIn(s,f,func()ast.PType{return f.Typ}))
        }
        return out.result().values()
	case *ast.PInterfaceType:
		return sourcebase.NoMessages()
	default:
		return sourceGhostError(n, "ghost error: Found ghost child expression, but expected none",
			!g.enclosing(s, n) && !g.nonGhost(s, n)).values()
	}
}

func (g scopedGhostLocalRules) miscIn(s *sourcebase.AttributeScope, n ast.PMisc) []sourcebase.Message {
	switch x := n.(type) {
	case ast.PGhostMisc:
		return sourcebase.NoMessages()
	case ast.PActualParameter:
		return g.actualTypeDemandIn(s,x,x.GetType).values()
	default:
		return sourcebase.NoMessages()
	}
}
