// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostTyping.scala:172–189,236–238.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	"gobra-direct/frontend/sourcebase"
)

// Construct with the same deferred separation gate and ambiguity owner as
// sibling ghost classifiers. No callback is evaluated at construction time.
func newScopedGhostType(
	wellSeparated sourcebase.ScopedEval[ast.PNode, bool],
	resolve func(*sourcebase.AttributeScope, ast.PExpressionOrType) (ap.Pattern, bool),
) sourcebase.ScopedEval[ast.PType, bool] {
	var classify sourcebase.ScopedEval[ast.PType, bool]
	memo := scopedGhostInference("ghostTypeClassification", wellSeparated,
		func(s *sourcebase.AttributeScope, typ ast.PType) bool {
			switch t := typ.(type) {
			case ast.PGhostType:
				return true
			case *ast.PBoolType, ast.PIntegerType, ast.PFloatType, *ast.PStringType, *ast.PFunctionType, *ast.PInterfaceType:
				return false
			case *ast.PArrayType:
				return classify(s, t.Elem)
			case *ast.PSliceType:
				return classify(s, t.Elem)
			case *ast.PMapType:
				return classify(s, t.Key) || classify(s, t.Elem)
			case *ast.PBiChannelType:
				return classify(s, t.Elem)
			case *ast.PSendChannelType:
				return classify(s, t.Elem)
			case *ast.PRecvChannelType:
				return classify(s, t.Elem)
			case *ast.PMethodReceiveName:
				return classify(s, t.Typ)
			case *ast.PMethodReceiveActualPointer:
				return classify(s, t.Typ)
			case *ast.PStructType:
				return false // An explicit ghost struct matched PGhostType above.
			case *ast.PVariadicType:
				return classify(s, t.Elem)
			case *ast.PNamedOperand, *ast.PDeref, *ast.PDot:
				p, found := resolve(s, typ)
				pt, isType := p.(ap.Type)
				if !found || !isType {
					return false
				}
				switch x := pt.(type) {
				case ap.Symbolic:
					// The declaring entity, local or imported, owns this flag.
					// Do not infer it from the RHS or caller's ghost context.
					return x.GetSymb().Ghost()
				case *ap.PointerType:
					return classify(s, x.Base)
				default:
					panic(fmt.Sprintf("scala.MatchError: %T", pt))
				}
			default:
				panic(fmt.Sprintf("scala.MatchError: %T", typ))
			}
		})
	classify = func(s *sourcebase.AttributeScope, typ ast.PType) bool {
		return scopedGhostValue(memo.ApplyIn(s, typ), "ghost classification on unsafe node")
	}
	return classify
}
