// Source: Enclosing.scala:166–255 at Gobra
// baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/util"
)

// NilType is contextual inference for nil at desugaring, not expression
// typing's intrinsic NilType. A nil result is reserved for pinned None cases.
func (t *TypeInfoImpl) NilType(lit *ast.PNilLit) (st.Type, bool) {
	parent := t.tree.Parent()
	compared := func(n ast.PExpressionOrType) (st.Type, bool) {
		typ, ok := st.Single.Unapply(t.ExprOrTypeType(n))
		if !ok || typ == st.NilType {
			return nil, false
		}
		return typ, true
	}
	symbol := func(opt ast.SourceAstOption[ast.PType]) (st.Type, bool) {
		if !opt.IsDefined() {
			return nil, false
		}
		return t.TypeSymbType(opt.Get()), true
	}
	for n := ast.PNode(lit); ; {
		ps := parent.Apply(n)
		if len(ps) == 0 {
			util.Violation(fmt.Sprintf("Only the root has no parent, but got %v", n))
		}
		switch p := ps[0].(type) {
		case *ast.PConstSpec:
			return symbol(p.Typ)
		case *ast.PVarDecl:
			return symbol(p.Typ)
		case *ast.PExpressionStmt, *ast.PExprSwitchStmt:
			return nil, false
		case *ast.PSendStmt:
			if p.Msg == n {
				return t.ExprType(p.Channel).(*st.ChannelT).Elem(), true
			}
		case *ast.PAssignment:
			return t.ExprType(p.Left.At(nilTypeIdentityIndex(p.Right.Values(), n))), true
		case *ast.PShortVarDecl:
			return t.IdType(p.Left.At(nilTypeIdentityIndex(p.Right.Values(), n))), true
		case *ast.PTypeSwitchCase:
			gps := parent.Apply(p)
			if len(gps) != 0 {
				if parentSwitch, ok := gps[0].(*ast.PTypeSwitchStmt); ok {
					return t.ExprType(parentSwitch.Exp), true
				}
				util.Violation(fmt.Sprintf("The parent of a type-switch case should always be a switch statement, but got %v", gps[0]))
			}
			util.Violation(fmt.Sprintf("The parent of a type-switch case should always be a switch statement, but got %v", p))
		case *ast.PReturn:
			result := t.EnclosingCodeRootWithResult(p).GetResult()
			return t.MiscType(result.Outs.At(nilTypeIdentityIndex(p.Exps.Values(), n))), true
		case *ast.PExpCompositeVal:
			return t.ExpectedMiscType(p), true
		case *ast.PInvoke:
			expr, typ := t.ExprOrType(p.Base)
			call, _ := t.Resolve(p)
			switch c := call.(type) {
			case *ap.Conversion:
				if typ != nil {
					return t.TypeSymbType(typ), true
				}
			case *ap.FunctionCall:
				if expr != nil {
					return nilTypeArgument(t.ExprType(expr).(*st.FunctionT).Args(), nilTypeIdentityIndex(c.Args(), n))
				}
			case *ap.PredicateCall:
				if expr != nil {
					return nilTypeArgument(t.ExprType(expr).(*st.FunctionT).Args(), nilTypeIdentityIndex(c.Args, n))
				}
			}
			util.Violation(fmt.Sprintf("This case should be unreachable, but got %v", call))
		case *ast.PIndexedExp:
			if p.Index == n {
				return t.ExprType(p.Base).(*st.MapT).Key(), true
			}
		case *ast.PEquals:
			if p.Left == n {
				return compared(p.Right)
			}
			if p.Right == n {
				return compared(p.Left)
			}
		case *ast.PUnequals:
			if p.Left == n {
				return compared(p.Right)
			}
			if p.Right == n {
				return compared(p.Left)
			}
		case *ast.PUnfolding, *ast.PAsserting, *ast.POld, *ast.PLabeledOld, *ast.PBefore:
			n = ps[0]
			continue
		case *ast.PConditional:
			return compared(p)
		case *ast.PElem:
			if p.Left == n {
				return t.ExprType(p.Right).(st.GhostCollectionType).Elem(), true
			}
		case *ast.PMultiplicity:
			if p.Left == n {
				return t.ExprType(p.Right).(st.GhostCollectionType).Elem(), true
			}
		case *ast.PGhostCollectionUpdateClause:
			if p.Right == n {
				gps := parent.Apply(p)
				if len(gps) != 0 {
					if update, ok := gps[0].(*ast.PGhostCollectionUpdate); ok {
						return t.ExprType(update.Col).(*st.SequenceT).Elem(), true
					}
					util.Violation(fmt.Sprintf("Only the root has not parent, but got %v", gps[0]))
				}
				util.Violation(fmt.Sprintf("Only the root has not parent, but got %v", p))
			}
		}
		util.Violation(fmt.Sprintf("Encountered unexpected parent of nil: %v", ps[0]))
	}
}

func nilTypeIdentityIndex(nodes []ast.PExpression, wanted ast.PNode) int {
	for i, n := range nodes {
		if n == wanted {
			return i
		}
	}
	return -1
}

func nilTypeArgument(params []st.Type, index int) (st.Type, bool) {
	if len(params) != 0 && index >= len(params)-1 {
		if variadic, ok := params[len(params)-1].(*st.VariadicT); ok {
			return variadic.Elem(), true
		}
	}
	if index < 0 || index >= len(params) {
		return nil, false
	}
	return params[index], true
}
