// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/property/Addressability.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Trait with self type TypeInfoImpl. AddrMod is theory.Addressability (a two-value
// modifier in the Scala: Shared "@", Exclusive "°"; every other member is an alias).
package implementation

import (
	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/theory"
	"gobra-direct/util"
)

type addressabilityAttrs struct {
	effAddressable  property.Property[ast.PExpression]
	goEffAddressable property.Property[ast.PExpression]
	addressable     property.Property[ast.PExpression]
	goAddressable   property.Property[ast.PExpression]
	addressabilityAttr *sourcebase.CachedAttribute[ast.PExpression, theory.Addressability]
	addressableVarAttr *sourcebase.CachedAttribute[ast.PIdnNode, theory.Addressability]
	canParameterBeUsedAsShared *sourcebase.CachedAttribute[ast.PParameter, bool]
	canReceiverBeUsedAsShared  *sourcebase.CachedAttribute[ast.PReceiver, bool]
}

// EffAddressable mirrors `lazy val effAddressable: Property[PExpression] = createBinaryProperty("effective addressable") {...}`.
func (t *TypeInfoImpl) EffAddressable() property.Property[ast.PExpression] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.addr.effAddressable == nil {
		t.addr.effAddressable = property.CreateBinaryProperty[ast.PExpression]("effective addressable", func(e ast.PExpression) bool {
			switch e.(type) {
			case ast.PCompositeLit:
				return true
			}
			return t.Addressable().Apply(e)
		})
	}
	return t.addr.effAddressable
}

// GoEffAddressable mirrors `lazy val goEffAddressable`.
func (t *TypeInfoImpl) GoEffAddressable() property.Property[ast.PExpression] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.addr.goEffAddressable == nil {
		t.addr.goEffAddressable = property.CreateBinaryProperty[ast.PExpression]("effective addressable", func(e ast.PExpression) bool {
			switch e.(type) {
			case ast.PCompositeLit:
				return true
			}
			return t.GoAddressable().Apply(e)
		})
	}
	return t.addr.goEffAddressable
}

// Addressable mirrors `lazy val addressable = createBinaryProperty("addressable") { n => addressability(n) == AddrMod.Shared }`.
func (t *TypeInfoImpl) Addressable() property.Property[ast.PExpression] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.addr.addressable == nil {
		t.addr.addressable = property.CreateBinaryProperty[ast.PExpression]("addressable", func(n ast.PExpression) bool {
			return t.Addressability(n) == theory.Shared
		})
	}
	return t.addr.addressable
}

// GoAddressable mirrors `lazy val goAddressable`.
func (t *TypeInfoImpl) GoAddressable() property.Property[ast.PExpression] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.addr.goAddressable == nil {
		t.addr.goAddressable = property.CreateBinaryProperty[ast.PExpression]("addressable", func(n ast.PExpression) bool {
			switch x := n.(type) {
			case *ast.PNamedOperand:
				_, isVar := t.Entity().Apply(x.Id).(st.Variable)
				return isVar
			case *ast.PDeref:
				if p, ok := t.Resolve(x); ok {
					_, isDeref := p.(*ap.Deref)
					return isDeref
				}
				return false
			case *ast.PIndexedExp:
				bt := t.UnderlyingType().Apply(t.ExprType(x.Base))
				switch bt.(type) {
				case *st.SliceT, *st.GhostSliceT:
					return true
				case *st.ArrayT:
					return t.GoAddressable().Apply(x.Base)
				}
				return false
			case *ast.PDot:
				if p, ok := t.Resolve(x); ok {
					switch r := p.(type) {
					case *ap.FieldSelection:
						return t.GoAddressable().Apply(r.Base)
					case *ap.GlobalVariable:
						return true
					}
				}
				return false
			}
			return false
		})
	}
	return t.addr.goAddressable
}

// Addressability mirrors `override def addressability(expr): AddrMod = addressabilityAttr(expr)`.
func (t *TypeInfoImpl) Addressability(expr ast.PExpression) theory.Addressability {
	t.lazyMu.Lock()
	if t.addr.addressabilityAttr == nil {
		var attr *sourcebase.CachedAttribute[ast.PExpression, theory.Addressability]
		attr = sourcebase.AttrWithName[ast.PExpression]("addressabilityAttr", func(n ast.PExpression) theory.Addressability {
			switch x := n.(type) {
			case *ast.PNamedOperand:
				return t.AddressableVar(x.Id)
			case *ast.PBlankIdentifier:
				return theory.DefaultValue
			case ast.PCompositeLitOrPredConstructor:
				// resolved into PCompositeLit/PPredConstructor before type-checking; unreachable here
				util.Violation("unresolved literal/predicate-constructor ambiguity: " + n.String())
			case ast.PTypeExpr:
				return theory.DefaultValue
			case *ast.PDeref:
				return theory.Dereference
			case *ast.PIndexedExp:
				baseType := t.UnderlyingType().Apply(t.ExprType(x.Base))
				switch bt := baseType.(type) {
				case *st.SliceT, *st.GhostSliceT:
					return theory.SliceLookup
				case *st.VariadicT:
					return theory.VariadicLookup
				case *st.ArrayT:
					return theory.ArrayLookup(t.Addressability(x.Base))
				case *st.SequenceT:
					return theory.RValue
				case *st.MathMapT:
					return theory.MathDataStructureLookup
				case *st.MapT:
					return theory.MapLookup
				default:
					util.Violation("Expected slice, array, map, or sequence, but got " + bt.String())
				}
			case *ast.PDot:
				if p, ok := t.Resolve(x); ok {
					switch s := p.(type) {
					case *ap.FieldSelection:
						return theory.FieldLookup(t.AddressabilityMemberPath(t.Addressability(s.Base), s.Path))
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
						util.Violation("Unexpected dot resolve, got " + p.String())
					}
				}
				util.Violation("Unexpected dot resolve")
			case ast.PLiteral:
				return theory.Literal
			case *ast.PIota:
				return theory.Iota
			case *ast.PInvoke:
				if p, ok := t.Resolve(x); ok {
					switch p.(type) {
					case *ap.Conversion:
						return theory.ConversionResult
					case *ap.FunctionCall, *ap.ClosureCall:
						return theory.CallResult
					case *ap.PredicateCall:
						return theory.RValue
					default:
						util.Violation("Unexpected invoke resolve, got " + p.String())
					}
				}
				util.Violation("Unexpected invoke resolve")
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
				return theory.Unfolding(t.Addressability(x.Op))
			case *ast.PAsserting:
				return theory.Asserting(t.Addressability(x.Op))
			case *ast.PLet:
				return theory.Let(t.Addressability(x.Op))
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
		})
		t.addr.addressabilityAttr = attr
	}
	t.lazyMu.Unlock()
	return t.addr.addressabilityAttr.Apply(expr)
}

// AddressabilityMemberPath mirrors `def addressabilityMemberPath(base, path): AddrMod`.
func (t *TypeInfoImpl) AddressabilityMemberPath(base theory.Addressability, path []resolution.MemberPath) theory.Addressability {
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
		}
	}
	return b
}

// AddressableVar mirrors `override def addressableVar(id): AddrMod = addressableVarAttr(id)`.
func (t *TypeInfoImpl) AddressableVar(id ast.PIdnNode) theory.Addressability {
	t.lazyMu.Lock()
	if t.addr.addressableVarAttr == nil {
		t.addr.addressableVarAttr = sourcebase.AttrWithName[ast.PIdnNode]("addressableVarAttr", func(n ast.PIdnNode) theory.Addressability {
			switch g := t.Regular(n).(type) {
			case *st.GlobalVariable:
				if g.Addressable() {
					return theory.SharedVariable
				}
				return theory.ExclusiveVariable
			case st.Variable:
				if g.Addressable() {
					return theory.SharedVariable
				}
				return theory.ExclusiveVariable
			case st.Constant:
				return theory.Constant
			case *st.Wildcard:
				return theory.DefaultValue
			default:
				util.Violation("Expected variable, but got " + g.String())
			}
			return theory.RValue
		})
	}
	t.lazyMu.Unlock()
	return t.addr.addressableVarAttr.Apply(id)
}

func containsName(xs []*ast.PIdnUse, name string) bool {
	for _, x := range xs {
		if x.Name == name {
			return true
		}
	}
	return false
}

// CanParameterBeUsedAsShared mirrors `lazy val canParameterBeUsedAsShared: PParameter => Boolean`.
func (t *TypeInfoImpl) CanParameterBeUsedAsShared(n ast.PParameter) bool {
	t.lazyMu.Lock()
	if t.addr.canParameterBeUsedAsShared == nil {
		t.addr.canParameterBeUsedAsShared = sourcebase.AttrWithName[ast.PParameter]("canParameterBeUsedAsShared", func(p ast.PParameter) bool {
			switch x := p.(type) {
			case *ast.PNamedParameter:
				switch c := t.EnclosingCodeRoot().Apply(x).(type) {
				case *ast.PMethodDecl:
					return c.Body.IsDefined() && containsName(c.Body.Get().First().ShareableParameters.Values(), x.Id.Name)
				case *ast.PFunctionDecl:
					return c.Body.IsDefined() && containsName(c.Body.Get().First().ShareableParameters.Values(), x.Id.Name)
				case *ast.PClosureDecl:
					return c.Body.IsDefined() && containsName(c.Body.Get().First().ShareableParameters.Values(), x.Id.Name)
				}
				return false
			case *ast.PUnnamedParameter:
				return false
			case *ast.PExplicitGhostParameter:
				return t.CanParameterBeUsedAsShared(x.Actual)
			}
			return false
		})
	}
	t.lazyMu.Unlock()
	return t.addr.canParameterBeUsedAsShared.Apply(n)
}

// CanReceiverBeUsedAsShared mirrors `lazy val canReceiverBeUsedAsShared: PReceiver => Boolean`.
func (t *TypeInfoImpl) CanReceiverBeUsedAsShared(n ast.PReceiver) bool {
	t.lazyMu.Lock()
	if t.addr.canReceiverBeUsedAsShared == nil {
		t.addr.canReceiverBeUsedAsShared = sourcebase.AttrWithName[ast.PReceiver]("canReceiverBeUsedAsShared", func(p ast.PReceiver) bool {
			switch x := p.(type) {
			case *ast.PNamedReceiver:
				switch c := t.EnclosingCodeRoot().Apply(x).(type) {
				case *ast.PMethodDecl:
					return c.Body.IsDefined() && containsName(c.Body.Get().First().ShareableParameters.Values(), x.Id.Name)
				case *ast.PFunctionDecl:
					return c.Body.IsDefined() && containsName(c.Body.Get().First().ShareableParameters.Values(), x.Id.Name)
				}
				return false
			case *ast.PUnnamedReceiver:
				return false
			}
			return false
		})
	}
	t.lazyMu.Unlock()
	return t.addr.canReceiverBeUsedAsShared.Apply(n)
}
