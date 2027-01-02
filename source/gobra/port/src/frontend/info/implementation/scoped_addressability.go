// Source: property/Addressability.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// MPL-2.0; Copyright (c) 2011-2020 ETH Zurich.
package implementation

import (
    "fmt"
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/resolution"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/theory"
    "gobra-direct/util"
)

type scopedAddressability struct {
    scopedGoAddressability
    modifier *sourcebase.ScopedCachedAttribute[ast.PExpression,theory.Addressability]
    variable *sourcebase.ScopedCachedAttribute[ast.PIdnNode,theory.Addressability]
}
func newScopedAddressability(a scopedGoAddressability) *scopedAddressability {
    t:=&scopedAddressability{scopedGoAddressability:a}
    t.modifier=&sourcebase.ScopedCachedAttribute[ast.PExpression,theory.Addressability]{
        Name:"addressabilityAttr",Node:func(n ast.PExpression) *sourcebase.AttributeNode { return n.AttributeNode() },
        Compute:t.modifierIn,
    }
    t.variable=&sourcebase.ScopedCachedAttribute[ast.PIdnNode,theory.Addressability]{
        Name:"addressableVarAttr",Node:func(n ast.PIdnNode) *sourcebase.AttributeNode { return n.AttributeNode() },
        Compute:t.variableIn,
    }
    return t
}
func (t *scopedAddressability) ModifierIn(s *sourcebase.AttributeScope,n ast.PExpression) theory.Addressability {
    return t.modifier.ApplyIn(s,n)
}
func (t *scopedAddressability) VariableIn(s *sourcebase.AttributeScope,n ast.PIdnNode) theory.Addressability {
    return t.variable.ApplyIn(s,n)
}
func (t *scopedAddressability) sourceAddressableResultIn(s *sourcebase.AttributeScope,n ast.PExpression)property.ScopedSourcePropertyResult{
    return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: got %v that is not addressable",n)},t.ModifierIn(s,n)!=theory.Shared)
}
func (t *scopedAddressability) AddressableIn(s *sourcebase.AttributeScope,n ast.PExpression) bool {
    return t.sourceAddressableResultIn(s,n).Holds()
}
func(t *scopedAddressability)sourceEffAddressableResultIn(s *sourcebase.AttributeScope,n ast.PExpression)property.ScopedSourcePropertyResult{
    holds:=scopedEffAddressable(s,n,t.AddressableIn)
    return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: got %v that is not effective addressable",n)},!holds)
}
func (t *scopedAddressability) EffIn(s *sourcebase.AttributeScope,n ast.PExpression) bool {
    return t.sourceEffAddressableResultIn(s,n).Holds()
}
func (t *scopedAddressability) variableIn(s *sourcebase.AttributeScope,n ast.PIdnNode) theory.Addressability {
    r,ok:=t.entity(s,n).(st.Regular)
    if !ok { util.Violation("found non-regular entity") }
    switch g:=r.(type) {
    case *st.GlobalVariable:
        if g.Addressable() { return theory.SharedVariable }
        return theory.ExclusiveVariable
    case st.Variable:
        if g.Addressable() { return theory.SharedVariable }
        return theory.ExclusiveVariable
    case st.Constant: return theory.Constant
    case *st.Wildcard: return theory.DefaultValue
    default: util.Violation(fmt.Sprintf("Expected variable, but got %v",r))
    }
    return theory.RValue
}
func (t *scopedAddressability) modifierIn(s *sourcebase.AttributeScope,n ast.PExpression) theory.Addressability {
	switch x := n.(type) {
	case *ast.PNamedOperand:
		return t.VariableIn(s,x.Id)
	case *ast.PBlankIdentifier:
		return theory.DefaultValue
	case *ast.PCompositeLitOrPredConstructor:
		// resolved into PCompositeLit/PPredConstructor before type-checking; unreachable here
		util.Violation("unresolved literal/predicate-constructor ambiguity: " + n.String())
	case *ast.PTypeExpr:
		return theory.DefaultValue
	case *ast.PDeref:
		return theory.Dereference
	case *ast.PIndexedExp:
		baseType := t.underlying(s,t.expr(s,x.Base))
		if p,ok:=baseType.(st.PointerT); ok {
            if _,ok:=p.Elem().(*st.ArrayT); ok { return theory.SliceLookup }
        }
        switch bt := baseType.(type) {
		case *st.SliceT, *st.GhostSliceT:
			return theory.SliceLookup
		case *st.VariadicT:
			return theory.VariadicLookup
		case *st.ArrayT:
			return theory.ArrayLookup(t.ModifierIn(s,x.Base))
		case *st.SequenceT,*st.MathMapT:
			return theory.MathDataStructureLookup
		case *st.MapT:
			return theory.MapLookup
		default:
			util.Violation("Expected slice, array, map, or sequence, but got " + bt.String())
		}
	case *ast.PDot:
		if p, ok := t.ambiguity.ResolveIn(s,x); ok {
			switch s := p.(type) {
			case *ap.FieldSelection:
				return theory.FieldLookup(scopedAddressabilityMemberPath(t.ModifierIn(s,s.Base), s.Path))
			case *ap.Constant:
				return theory.Constant
			case *ap.ReceivedMethod, *ap.MethodExpr, *ap.ReceivedPredicate, *ap.PredicateExpr, *ap.AdtField:
				return theory.RValue
			case *ap.NamedType, *ap.BuiltInType, *ap.Function, *ap.Predicate, *ap.DomainFunction:
				return theory.RValue
			case *ap.ImplicitlyReceivedInterfaceMethod, *ap.ImplicitlyReceivedInterfacePredicate:
				return theory.RValue
			case *ap.GlobalVariable:
				if s.Symb.Addressable() {
					return theory.Shared
				}
				return theory.Exclusive
			default:
				util.Violation(fmt.Sprintf("Unexpected dot resolve, got Some(%v)",p))
			}
		}
		util.Violation("Unexpected dot resolve, got None")
	case ast.PLiteral:
		return theory.Literal
	case *ast.PIota:
		return theory.Iota
	case *ast.PInvoke:
		if p, ok := t.ambiguity.ResolveIn(s,x); ok {
			switch p.(type) {
			case *ap.Conversion:
				return theory.ConversionResult
			case *ap.FunctionCall, *ap.ClosureCall:
				return theory.CallResult
			case *ap.PredicateCall:
				return theory.RValue
			default:
				util.Violation(fmt.Sprintf("Unexpected invoke resolve, got Some(%v)",p))
			}
		}
		util.Violation("Unexpected invoke resolve, got None")
	case *ast.PLength, *ast.PCapacity:
		return theory.CallResult
	case *ast.PSliceExp:
		return theory.SliceExpr
	case *ast.PTypeAssertion:
		return theory.TypeAssertionResult
	case *ast.PReceive:
		return theory.Receive
	case *ast.PReference:
		return theory.Reference
	case *ast.PNegation, *ast.PBitNegation:
		return theory.RValue
	case ast.PBinaryExp:
		return theory.RValue
	case *ast.PGhostEquals, *ast.PGhostUnequals:
		return theory.RValue
	case ast.PPermission:
		return theory.RValue
	case *ast.PPredConstructor:
		return theory.RValue
	case *ast.PUnfolding:
		return theory.Unfolding(t.ModifierIn(s,x.Op))
	case *ast.PAsserting:
		return theory.Asserting(t.ModifierIn(s,x.Op))
	case *ast.PLet:
		return theory.Let(t.ModifierIn(s,x.Op))
	case *ast.POld, *ast.PLabeledOld, *ast.PBefore:
		return theory.Old
	case *ast.PConditional, *ast.PImplication, *ast.PForall, *ast.PExists:
		return theory.RValue
	case *ast.PAccess, *ast.PPredicateAccess, *ast.PMagicWand:
		return theory.RValue
	case *ast.PClosureImplements:
		return theory.RValue
	case *ast.PTypeOf, *ast.PIsComparable, *ast.PLow, *ast.PLowContext, *ast.PRel:
		return theory.RValue
	case *ast.PElem, *ast.PMultiplicity, *ast.PSequenceAppend, ast.PGhostCollectionExp, *ast.PRangeSequence, *ast.PUnion, *ast.PIntersection, *ast.PSetMinus, *ast.PSubset, *ast.PMapKeys, *ast.PMapValues:
		return theory.RValue
	case *ast.POptionNone, *ast.POptionSome, *ast.POptionGet:
		return theory.RValue
	case *ast.PMatchExp:
		return theory.RValue
	case *ast.PMake, *ast.PNew:
		return theory.Make
	case *ast.PUnpackSlice:
		return theory.RValue
	}
	util.Violation("addressabilityAttr: unmatched expression " + n.String())
	return theory.RValue
}

func scopedAddressabilityMemberPath(base theory.Addressability, path []resolution.MemberPath) theory.Addressability {
	b := base
	for _, p := range path {
		switch p.(type) {
		case *resolution.Underlying:
			// b
		case *resolution.Next:
			b = theory.FieldLookup(b)
		case *resolution.EmbeddedInterface:
			// b
		case *resolution.Deref:
			b = theory.Dereference
		case *resolution.Ref:
			b = theory.Reference
		default: util.Violation(fmt.Sprintf("unmatched member path %v",p))
		}
	}
	return b
}

