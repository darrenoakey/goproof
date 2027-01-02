// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/property/Assignability.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Trait with self type TypeInfoImpl. Property[A] is property.Property[A]; match case order
// is preserved. assignTriple is (Type, Type, Boolean); multiAssignTriple is (Vector[Type],
// Vector[Type], Boolean); declarableTriple is (Vector[Type], Option[Type], Vector[Type], Boolean).
package implementation

import (
	"math/big"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/util"
)

type assignabilityAttrs struct {
	declarableTo            property.Property[declarableTriple]
	assignableToIfInit      property.Property[typePair]
	multiAssignableTo       property.Property[multiAssignTriple]
	variadicAssignableTo    property.Property[multiAssignTriple]
	assignableTo            property.Property[assignTriple]
	assignable              property.Property[ast.PExpression]
	compatibleWithAssOp     property.Property[assOpPair]
	compositeKeyAssignableTo property.Property[compositeKeyTriple]
	compositeValAssignableTo property.Property[compositeValTriple]
	literalAssignableTo     property.Property[literalTriple]
	isMutable               property.Property[ast.PExpression]
}

// assignTriple is Scala's (Type, Type, Boolean) of assignableTo.
type assignTriple struct {
	Right, Left st.Type
	MayInit     bool
}

// multiAssignTriple is (Vector[Type], Vector[Type], Boolean).
type multiAssignTriple struct {
	Right, Left []st.Type
	MayInit     bool
}

// declarableTriple is (Vector[Type], Option[Type], Vector[Type], Boolean).
type declarableTriple struct {
	Right          []st.Type
	Opt            st.Type // nil = None
	HasOpt         bool
	Left           []st.Type
	MayInit        bool
}

// assOpPair is (Type, PAssOp).
type assOpPair struct {
	Typ st.Type
	Op  ast.PAssOp
}

// compositeKeyTriple is (PCompositeKey, Type, Boolean).
type compositeKeyTriple struct {
	Key     ast.PCompositeKey
	Typ     st.Type
	MayInit bool
}

// compositeValTriple is (PCompositeVal, Type, Boolean).
type compositeValTriple struct {
	Val     ast.PCompositeVal
	Typ     st.Type
	MayInit bool
}

// literalTriple is (PLiteralValue, Type, Boolean).
type literalTriple struct {
	Lit     *ast.PLiteralValue
	Typ     st.Type
	MayInit bool
}

// DeclarableTo mirrors `lazy val declarableTo`.
func (t *TypeInfoImpl) DeclarableTo() property.Property[declarableTriple] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.assign.declarableTo == nil {
		t.assign.declarableTo = property.CreateProperty[declarableTriple](func(d declarableTriple) property.PropertyResult {
			if !d.HasOpt {
				return t.MultiAssignableTo().Result(multiAssignTriple{d.Right, d.Left, d.MayInit})
			}
			return property.PropForall(d.Right, property.PropertyBefore(t.AssignableTo(), func(l st.Type) assignTriple { return assignTriple{l, d.Opt, d.MayInit} }))
		})
	}
	return t.assign.declarableTo
}

// IsImportedContextualType mirrors `def isImportedContextualType(t)`.
func (t *TypeInfoImpl) IsImportedContextualType(typ st.Type) bool {
	switch tt := typ.(type) {
	case st.PointerT:
		return t.IsImportedContextualType(tt.Elem())
	case st.ContextualType:
		return tt.Context() != st.ExternalTypeInfo(t)
	}
	return false
}

// IsLocallyDefinedContextualType mirrors `def isLocallyDefinedContextualType(t)`.
func (t *TypeInfoImpl) IsLocallyDefinedContextualType(typ st.Type) bool {
	switch tt := typ.(type) {
	case st.PointerT:
		return t.IsLocallyDefinedContextualType(tt.Elem())
	case st.ContextualType:
		return tt.Context() == st.ExternalTypeInfo(t)
	}
	return false
}

func (t *TypeInfoImpl) assignableToIfInit() property.Property[typePair] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.assign.assignableToIfInit == nil {
		t.assign.assignableToIfInit = property.CreateProperty[typePair](func(p typePair) property.PropertyResult {
			if t.IsLocallyDefinedContextualType(p.L) && t.IsImportedContextualType(p.R) {
				return property.FailedProp(func() string {
					return "Assigning values of types defined in the current package to locations of an interface type that is defined in imported packages is disallowed in code that may run during package initialization."
				}, true)
			}
			return property.SuccessProp()
		})
	}
	return t.assign.assignableToIfInit
}

// MultiAssignableTo mirrors `lazy val multiAssignableTo`.
func (t *TypeInfoImpl) MultiAssignableTo() property.Property[multiAssignTriple] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.assign.multiAssignableTo == nil {
		t.assign.multiAssignableTo = property.CreateProperty[multiAssignTriple](func(m multiAssignTriple) property.PropertyResult {
			right, left, mayInit := m.Right, m.Left, m.MayInit
			switch property.StrictAssignMode(len(left), len(right)) {
			case property.Single:
				if len(right) == 1 {
					if tup, ok := right[0].(*st.InternalTupleT); ok && len(left) > 0 {
						if _, isVar := left[len(left)-1].(*st.VariadicT); isVar {
							return t.MultiAssignableTo().Result(multiAssignTriple{tup.Ts(), left, mayInit})
						}
					}
				}
				pairs := make([]typePair, 0, len(right))
				for i := range right {
					if i < len(left) {
						pairs = append(pairs, typePair{right[i], left[i]})
					}
				}
				return property.PropForall(pairs, property.CreateProperty[typePair](func(p typePair) property.PropertyResult {
					return t.AssignableTo().Result(assignTriple{p.L, p.R, mayInit})
				}))
			case property.Multi:
				if len(right) > 0 {
					// `case Assign(InternalTupleT(ts))` matches an Assign-free type equal to a tuple; the
					// port's expression typing represents it directly as InternalTupleT.
					if ts, ok := right[0].(*st.InternalTupleT); ok {
						return t.MultiAssignableTo().Result(multiAssignTriple{ts.Ts(), left, mayInit})
					}
					if len(left) == len(right)+1 {
						if _, isVar := left[len(left)-1].(*st.VariadicT); isVar {
							return t.MultiAssignableTo().Result(multiAssignTriple{right, left[:len(left)-1], mayInit})
						}
					}
					return property.FailedProp(func() string {
						return "got " + right[0].String() + " but expected tuple type of size " + itoa(len(left))
					}, true)
				}
				return property.FailedProp(func() string { return "got but expected tuple type of size " + itoa(len(left)) }, true)
			case property.Variadic:
				return t.VariadicAssignableTo().Result(multiAssignTriple{right, left, mayInit})
			default: // AssignMode.Error
				return property.FailedProp(func() string {
					return "cannot assign " + itoa(len(right)) + " to " + itoa(len(left)) + " elements"
				}, true)
			}
		})
	}
	return t.assign.multiAssignableTo
}

func itoa(n int) string {
	if n == 0 {
		return "0"
	}
	neg := n < 0
	if neg {
		n = -n
	}
	var b []byte
	for n > 0 {
		b = append([]byte{byte('0' + n%10)}, b...)
		n /= 10
	}
	if neg {
		return "-" + string(b)
	}
	return string(b)
}

// VariadicAssignableTo mirrors `lazy val variadicAssignableTo`.
func (t *TypeInfoImpl) VariadicAssignableTo() property.Property[multiAssignTriple] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.assign.variadicAssignableTo == nil {
		t.assign.variadicAssignableTo = property.CreateProperty[multiAssignTriple](func(m multiAssignTriple) property.PropertyResult {
			right, left, mayInit := m.Right, m.Left, m.MayInit
			if property.StrictAssignMode(len(left), len(right)) != property.Variadic {
				return property.FailedProp(func() string { return "cannot assign to these elements" }, true)
			}
			if len(left) == 0 {
				return property.FailedProp(func() string { return "expected the last element to be a variadic type" }, true)
			}
			if ve, ok := left[len(left)-1].(*st.VariadicT); ok {
				elem := ve.Elem()
				dummyFill := st.UnknownType
				// right.zipAll(left.init, dummyFill, elem)
				var pairs []typePair
				n := len(right)
				if len(left)-1 > n {
					n = len(left) - 1
				}
				for i := 0; i < n; i++ {
					var l, r st.Type
					if i < len(right) {
						l = right[i]
					} else {
						l = dummyFill
					}
					if i < len(left)-1 {
						r = left[i]
					} else {
						r = elem
					}
					pairs = append(pairs, typePair{l, r})
				}
				return property.PropForall(pairs, property.CreateProperty[typePair](func(p typePair) property.PropertyResult {
					return t.AssignableTo().Result(assignTriple{p.L, p.R, mayInit})
				}))
			}
			return property.FailedProp(func() string { return "expected the last element to be a variadic type" }, true)
		})
	}
	return t.assign.variadicAssignableTo
}

// AssignableTo mirrors `lazy val assignableTo: Property[(Type, Type, Boolean)]`.
func (t *TypeInfoImpl) AssignableTo() property.Property[assignTriple] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.assign.assignableTo == nil {
		t.assign.assignableTo = property.CreateFlatPropertyWithReason[assignTriple](
			func(a assignTriple) string { return a.Right.String() + " is not assignable to " + a.Left.String() },
			func(a assignTriple) property.PropertyResult {
				lst, lok := t.single(a.Right)
				rst, rok := t.single(a.Left)
				if !(lok && rok) {
					return property.ErrorProp(nil)
				}
				mayInit := a.MayInit
				identical := func(l, r st.Type) bool { return t.IdenticalTypes().Apply(typePair{l, r}) }
				under := func(x st.Type) st.Type { return t.UnderlyingType().Apply(x) }
				rec := func(l, r st.Type) property.PropertyResult { return t.AssignableTo().Result(assignTriple{l, r, mayInit}) }
				l, r := lst, rst
				switch {
				case mayInit && !t.assignableToIfInit().Apply(typePair{lst, rst}):
					return t.assignableToIfInit().Result(typePair{lst, rst})
				case t.isUntypedIntConst(l) && isIntT(under(r)):
					return property.SuccessProp()
				case isIntT(under(l)) && t.isUntypedIntConst(r):
					return property.SuccessProp()
				case t.isUntypedIntConst(l) && isFloatT(under(r)):
					return property.SuccessProp()
				case l == st.UnboundedFloatT && isFloatT(under(r)):
					return property.SuccessProp()
				case identical(l, r):
					return property.SuccessProp()
				case !(t.IsDefinedType(l) && t.IsDefinedType(r)) && identical(under(l), under(r)):
					return property.SuccessProp()
				}
				if _, ok := under(r).(*st.InterfaceT); ok {
					return t.Implements(l, r)
				}
				if lc, ok := l.(*st.ChannelT); ok && lc.Mod() == st.Bi {
					if rc, ok := r.(*st.ChannelT); ok && identical(lc.Elem(), rc.Elem()) {
						return property.SuccessProp()
					}
				}
				if l == st.NilType && t.IsPointerType().Apply(r) {
					return property.SuccessProp()
				}
				if lv, ok := l.(*st.VariadicT); ok {
					if rv, ok := r.(*st.VariadicT); ok {
						return rec(lv.Elem(), rv.Elem())
					}
					if rs, ok := r.(*st.SliceT); ok && identical(lv.Elem(), rs.Elem()) {
						return property.SuccessProp()
					}
				}
				if _, ok := r.(*st.VariadicT); ok {
					if rv, ok := r.(*st.VariadicT); ok {
						return rec(l, rv.Elem())
					}
				}
				_, lb := l.(*st.BooleanT)
				_, ra := r.(*st.AssertionT)
				if lb && ra {
					return property.SuccessProp()
				}
				if ls, ok := l.(*st.SequenceT); ok {
					if rs, ok := r.(*st.SequenceT); ok {
						return rec(ls.Elem(), rs.Elem()) // implies that Sequences are covariant
					}
				}
				if ls, ok := l.(*st.SetT); ok {
					if rs, ok := r.(*st.SetT); ok {
						return rec(ls.Elem(), rs.Elem())
					}
				}
				if ls, ok := l.(*st.MultisetT); ok {
					if rs, ok := r.(*st.MultisetT); ok {
						return rec(ls.Elem(), rs.Elem())
					}
				}
				if ls, ok := l.(*st.OptionT); ok {
					if rs, ok := r.(*st.OptionT); ok {
						return rec(ls.Elem(), rs.Elem())
					}
				}
				if isIntT(l) && st.IsPermissionT(r) {
					return property.SuccessProp()
				}
				return property.ErrorProp(nil)
			})
	}
	return t.assign.assignableTo
}

// Assignable mirrors `lazy val assignable: Property[PExpression]`.
func (t *TypeInfoImpl) Assignable() property.Property[ast.PExpression] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.assign.assignable == nil {
		t.assign.assignable = property.CreateBinaryProperty[ast.PExpression]("assignable", func(e ast.PExpression) bool {
			if !t.IsMutable().Apply(e) {
				return false
			}
			switch x := e.(type) {
			case *ast.PIndexedExp:
				switch u := t.UnderlyingType().Apply(t.ExprType(x.Base)).(type) {
				case *st.ArrayT:
					return t.Assignable().Apply(x.Base)
				case *st.SliceT, *st.GhostSliceT:
					return t.Assignable().Apply(x.Base)
				case *st.PointerT:
					if _, isArray := u.Elem().(*st.ArrayT); isArray {
						return t.Assignable().Apply(x.Base)
					}
					return false
				case *st.VariadicT:
					return t.Assignable().Apply(x.Base)
				case *st.MapT:
					return t.Assignable().Apply(x.Base)
				case *st.SequenceT:
					return true
				case *st.MathMapT:
					return true
				}
				return false
			case *ast.PBlankIdentifier:
				return true
			}
			return t.GoAddressable(e)
		})
	}
	return t.assign.assignable
}

// CompatibleWithAssOp mirrors `lazy val compatibleWithAssOp: Property[(Type, PAssOp)]`.
func (t *TypeInfoImpl) CompatibleWithAssOp() property.Property[assOpPair] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.assign.compatibleWithAssOp == nil {
		t.assign.compatibleWithAssOp = property.CreateFlatProperty[assOpPair](
			func(p assOpPair) string { return "type error: got " + p.Typ.String() + ", but expected type compatible with " + opString(p.Op) },
			func(p assOpPair) bool {
				typ, ok := t.single(p.Typ)
				if !ok {
					return false
				}
				switch p.Op.(type) {
				case *ast.PAddOp, *ast.PSubOp, *ast.PMulOp, *ast.PDivOp, *ast.PModOp, *ast.PBitAndOp, *ast.PBitOrOp, *ast.PBitXorOp, *ast.PBitClearOp, *ast.PShiftLeftOp, *ast.PShiftRightOp:
					if isIntT(t.UnderlyingType().Apply(typ)) {
						return true
					}
				}
				if _, isAdd := p.Op.(*ast.PAddOp); isAdd && t.UnderlyingType().Apply(typ) == st.StringT {
					return true
				}
				return false
			})
	}
	return t.assign.compatibleWithAssOp
}

func opString(op ast.PAssOp) string { return op.String() }

// CompositeKeyAssignableTo mirrors `lazy val compositeKeyAssignableTo`.
func (t *TypeInfoImpl) CompositeKeyAssignableTo() property.Property[compositeKeyTriple] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.assign.compositeKeyAssignableTo == nil {
		t.assign.compositeKeyAssignableTo = property.CreateProperty[compositeKeyTriple](func(c compositeKeyTriple) property.PropertyResult {
			switch k := c.Key.(type) {
			case *ast.PIdentifierKey:
				return t.AssignableTo().Result(assignTriple{t.IdType(k.Id), c.Typ, c.MayInit})
			case ast.PCompositeVal:
				return t.CompositeValAssignableTo().Result(compositeValTriple{k, c.Typ, c.MayInit})
			}
			return property.ErrorProp(nil)
		})
	}
	return t.assign.compositeKeyAssignableTo
}

// CompositeValAssignableTo mirrors `lazy val compositeValAssignableTo`.
func (t *TypeInfoImpl) CompositeValAssignableTo() property.Property[compositeValTriple] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.assign.compositeValAssignableTo == nil {
		t.assign.compositeValAssignableTo = property.CreateProperty[compositeValTriple](func(c compositeValTriple) property.PropertyResult {
			switch v := c.Val.(type) {
			case *ast.PExpCompositeVal:
				return t.AssignableTo().Result(assignTriple{t.ExprType(v.Exp), c.Typ, c.MayInit})
			case *ast.PLitCompositeVal:
				return t.LiteralAssignableTo().Result(literalTriple{v.Lit, c.Typ, c.MayInit})
			}
			return property.ErrorProp(nil)
		})
	}
	return t.assign.compositeValAssignableTo
}

// LiteralAssignableTo mirrors `lazy val literalAssignableTo: Property[(PLiteralValue, Type, Boolean)]`.
func (t *TypeInfoImpl) LiteralAssignableTo() property.Property[literalTriple] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.assign.literalAssignableTo == nil {
		t.assign.literalAssignableTo = property.CreateProperty[literalTriple](func(lt literalTriple) property.PropertyResult {
			typ, ok := t.single(lt.Typ)
			if !ok {
				return property.FailedProp(func() string { return "cannot assign literal to " + lt.Typ.String() }, true)
			}
			elems := lt.Lit.Elems.Values()
			mayInit := lt.MayInit
			switch s := t.UnderlyingType().Apply(typ).(type) {
			case *st.StructT:
				if len(elems) == 0 {
					return property.SuccessProp()
				}
				if anyKeyed(elems) {
					tmap := map[string]st.Type{}
					for _, e := range s.Embedded() {
						tmap[e.Name] = e.Typ
					}
					for _, f := range s.Fields() {
						tmap[f.Name] = f.Typ
					}
					return t.failedPropMsg("for struct literals either all or none elements must be keyed", !allKeyed(elems)).And(
						property.PropForall(elems, property.CreateProperty[*ast.PKeyedElement](func(e *ast.PKeyedElement) property.PropertyResult {
							if !e.Key.IsDefined() {
								return property.SuccessProp()
							}
							if id, ok := e.Key.Get().(*ast.PIdentifierKey); ok {
								if ft, has := tmap[id.Id.Name]; has {
									return t.CompositeValAssignableTo().Result(compositeValTriple{&ast.PExpCompositeVal{Exp: e.Exp}, ft, mayInit})
								}
							}
							return property.FailedProp(func() string { return "got " + e.Key.Get().String() + " but expected field name" }, true)
						})))
				}
				if len(elems) == len(s.Embedded())+len(s.Fields()) {
					fe := s.FieldsAndEmbedded()
					pairs := make([]compositeValTriple, 0, len(elems))
					for i := range elems {
						pairs = append(pairs, compositeValTriple{&ast.PExpCompositeVal{Exp: elems[i].Exp}, fe[i].Typ, mayInit})
					}
					return property.PropForall(pairs, t.CompositeValAssignableTo())
				}
				return property.FailedProp(func() string { return "number of arguments does not match structure" }, true)

			case *st.AdtClauseT: // analogous to struct
				if len(elems) == 0 {
					return property.SuccessProp()
				}
				if anyKeyed(elems) {
					tmap := s.TypeMap()
					return t.failedPropMsg("for adt literals either all or none elements must be keyed", !allKeyed(elems)).And(
						property.PropForall(elems, property.CreateProperty[*ast.PKeyedElement](func(e *ast.PKeyedElement) property.PropertyResult {
							if !e.Key.IsDefined() {
								return property.SuccessProp()
							}
							if id, ok := e.Key.Get().(*ast.PIdentifierKey); ok {
								if ft, has := tmap[id.Id.Name]; has {
									return t.CompositeValAssignableTo().Result(compositeValTriple{&ast.PExpCompositeVal{Exp: e.Exp}, ft, mayInit})
								}
							}
							return property.FailedProp(func() string { return "got " + e.Key.Get().String() + " but expected field name" }, true)
						})))
				}
				if len(elems) == len(s.Fields()) {
					fl := s.Fields()
					pairs := make([]compositeValTriple, 0, len(elems))
					for i := range elems {
						pairs = append(pairs, compositeValTriple{&ast.PExpCompositeVal{Exp: elems[i].Exp}, fl[i].Type, mayInit})
					}
					return property.PropForall(pairs, t.CompositeValAssignableTo())
				}
				return property.FailedProp(func() string { return "number of arguments does not match adt constructor" }, true)

			case *st.ArrayT:
				return t.areAllKeysConstant(elems).And(t.areAllKeysDisjoint(elems)).And(t.areAllKeysNonNegative(elems)).And(t.areAllKeysWithinBounds(elems, s.Length())).And(t.areAllElementsAssignable(elems, s.Elem(), mayInit))
			case *st.SliceT:
				return t.areAllKeysConstant(elems).And(t.areAllKeysDisjoint(elems)).And(t.areAllKeysNonNegative(elems)).And(t.areAllElementsAssignable(elems, s.Elem(), mayInit))
			case *st.GhostSliceT:
				return t.areAllKeysConstant(elems).And(t.areAllKeysDisjoint(elems)).And(t.areAllKeysNonNegative(elems)).And(t.areAllElementsAssignable(elems, s.Elem(), mayInit))
			case *st.MapT:
				return t.areAllElementsKeyed(elems).And(t.areAllKeysAssignable(elems, s.Key(), mayInit)).And(t.areAllElementsAssignable(elems, s.Elem(), mayInit)).And(t.areAllConstantKeysDifferent(elems, s.Key()))
			case *st.SequenceT:
				return t.areAllKeysConstant(elems).And(t.areAllKeysDisjoint(elems)).And(t.areAllKeysNonNegative(elems)).And(t.areAllElementsAssignable(elems, s.Elem(), mayInit))
			case *st.SetT:
				return t.areNoElementsKeyed(elems).And(t.areAllElementsAssignable(elems, s.Elem(), mayInit))
			case *st.MultisetT:
				return t.areNoElementsKeyed(elems).And(t.areAllElementsAssignable(elems, s.Elem(), mayInit))
			case *st.MathMapT:
				return t.areAllElementsKeyed(elems).And(t.areAllKeysAssignable(elems, s.Key(), mayInit)).And(t.areAllElementsAssignable(elems, s.Elem(), mayInit)).And(t.areAllConstantKeysDifferent(elems, s.Key()))
			}
			return property.FailedProp(func() string { return "cannot assign literal to " + typ.String() }, true)
		})
	}
	return t.assign.literalAssignableTo
}

func (t *TypeInfoImpl) failedPropMsg(msg string, cond bool) property.PropertyResult {
	return property.FailedProp(func() string { return msg }, cond)
}

func anyKeyed(elems []*ast.PKeyedElement) bool {
	for _, e := range elems {
		if e.Key.IsDefined() {
			return true
		}
	}
	return false
}
func allKeyed(elems []*ast.PKeyedElement) bool {
	for _, e := range elems {
		if !e.Key.IsDefined() {
			return false
		}
	}
	return true
}

// AssignableWithinBounds mirrors `def assignableWithinBounds: Property[(Type, PExpression)]`.
type typeExprPair struct {
	Typ  st.Type
	Expr ast.PExpression
}

func (t *TypeInfoImpl) AssignableWithinBounds() property.Property[typeExprPair] {
	return property.CreateFlatProperty[typeExprPair](
		func(p typeExprPair) string { return "constant expression " + p.Expr.String() + " overflows " + p.Typ.String() },
		func(p typeExprPair) bool {
			v, ok := t.IntConstantEval(p.Expr)
			return !ok || t.intValInBounds(v, p.Typ)
		})
}

// intValInBounds mirrors `private def intValInBounds(value, typ)`.
func (t *TypeInfoImpl) intValInBounds(value *big.Int, typ st.Type) bool {
	if it, ok := t.UnderlyingType().Apply(typ).(*st.IntT); ok {
		if bk, isBounded := it.Kind().(util.BoundedIntegerKind); isBounded {
			return bk.Lower().Cmp(value) <= 0 && value.Cmp(bk.Upper()) <= 0
		}
		return true
	}
	util.Violation("Expected an integer type but instead received " + typ.String() + ".")
	return false
}

func (t *TypeInfoImpl) areAllKeysConstant(elems []*ast.PKeyedElement) property.PropertyResult {
	condition := false
	for _, e := range elems {
		if !e.Key.IsDefined() {
			continue
		}
		switch k := e.Key.Get().(type) {
		case *ast.PExpCompositeVal:
			if _, ok := t.IntConstantEval(k.Exp); !ok {
				condition = true
			}
		case *ast.PIdentifierKey:
			if _, ok := t.IntConstantEval(ast.NewPNamedOperand(k.Id)); !ok {
				condition = true
			}
		default:
			condition = true
		}
	}
	return property.FailedProp(func() string { return "expected integers as keys in the literal" }, condition)
}

func (t *TypeInfoImpl) areNoElementsKeyed(elems []*ast.PKeyedElement) property.PropertyResult {
	return property.FailedProp(func() string { return "no elements in the literal must be keyed" }, anyKeyed(elems))
}

func (t *TypeInfoImpl) areAllElementsKeyed(elems []*ast.PKeyedElement) property.PropertyResult {
	return property.FailedProp(func() string { return "all elements in the literal must be keyed" }, !allKeyed(elems))
}

func (t *TypeInfoImpl) areAllKeysDisjoint(elems []*ast.PKeyedElement) property.PropertyResult {
	indices := t.KeyElementIndices(elems)
	seen := map[string]bool{}
	for _, i := range indices {
		seen[i.String()] = true
	}
	return property.FailedProp(func() string { return "found overlapping keys" }, len(seen) != len(indices))
}

func (t *TypeInfoImpl) areAllKeysNonNegative(elems []*ast.PKeyedElement) property.PropertyResult {
	for _, i := range t.KeyElementIndices(elems) {
		if i.Sign() < 0 {
			return property.FailedProp(func() string { return "found negative keys" }, true)
		}
	}
	return property.FailedProp(func() string { return "found negative keys" }, false)
}

func (t *TypeInfoImpl) areAllKeysWithinBounds(elems []*ast.PKeyedElement, length *big.Int) property.PropertyResult {
	for _, i := range t.KeyElementIndices(elems) {
		if length.Cmp(i) <= 0 {
			return property.FailedProp(func() string { return "found out-of-bound keys" }, true)
		}
	}
	return property.FailedProp(func() string { return "found out-of-bound keys" }, false)
}

func (t *TypeInfoImpl) areAllKeysAssignable(elems []*ast.PKeyedElement, typ st.Type, mayInit bool) property.PropertyResult {
	var keys []ast.PCompositeKey
	for _, e := range elems {
		if e.Key.IsDefined() {
			keys = append(keys, e.Key.Get())
		}
	}
	return property.PropForall(keys, property.PropertyBefore(t.CompositeKeyAssignableTo(), func(c ast.PCompositeKey) compositeKeyTriple { return compositeKeyTriple{c, typ, mayInit} }))
}

func (t *TypeInfoImpl) areAllElementsAssignable(elems []*ast.PKeyedElement, typ st.Type, mayInit bool) property.PropertyResult {
	vals := make([]ast.PCompositeVal, 0, len(elems))
	for _, e := range elems {
		vals = append(vals, &ast.PExpCompositeVal{Exp: e.Exp})
	}
	return property.PropForall(vals, property.PropertyBefore(t.CompositeValAssignableTo(), func(c ast.PCompositeVal) compositeValTriple { return compositeValTriple{c, typ, mayInit} }))
}

func (t *TypeInfoImpl) areAllConstantKeysDifferent(elems []*ast.PKeyedElement, typ st.Type) property.PropertyResult {
	constVal := func(eval func(ast.PExpression) (string, bool), keyed *ast.PKeyedElement) (string, bool) {
		if keyed.Key.IsDefined() {
			if e, ok := keyed.Key.Get().(*ast.PExpCompositeVal); ok {
				return eval(e.Exp)
			}
		}
		return "", false
	}
	var eval func(ast.PExpression) (string, bool)
	switch t.UnderlyingType().Apply(typ).(type) {
	case *st.IntT:
		eval = func(e ast.PExpression) (string, bool) { v, ok := t.IntConstantEval(e); return v.String(), ok }
	case *st.BooleanT:
		eval = func(e ast.PExpression) (string, bool) { v, ok := t.BoolConstantEval(e); return itoaBool(v), ok }
	case *st.StringT:
		eval = func(e ast.PExpression) (string, bool) { v, ok := t.StringConstantEval(e); return v.String(), ok }
	default:
		eval = func(ast.PExpression) (string, bool) { return "", false }
	}
	var constKeys []string
	for _, e := range elems {
		if v, ok := constVal(eval, e); ok {
			constKeys = append(constKeys, v)
		}
	}
	seen := map[string]bool{}
	for _, k := range constKeys {
		seen[k] = true
	}
	return property.FailedProp(func() string { return "key appears twice in map literal" }, len(seen) != len(constKeys))
}

func itoaBool(b bool) string { return itoa(map[bool]int{false: 0, true: 1}[b]) }

// KeyElementIndices mirrors `def keyElementIndices(elems): Vector[BigInt]`.
func (t *TypeInfoImpl) KeyElementIndices(elems []*ast.PKeyedElement) []*big.Int {
	out := make([]*big.Int, 0, len(elems))
	for i, e := range elems {
		switch {
		case e.Key.IsDefined():
			if k, ok := e.Key.Get().(*ast.PExpCompositeVal); ok {
				if v, ok := t.IntConstantEval(k.Exp); ok {
					out = append(out, v)
					continue
				}
			} else if k, ok := e.Key.Get().(*ast.PIdentifierKey); ok {
				if v, ok := t.IntConstantEval(ast.NewPNamedOperand(k.Id)); ok {
					out = append(out, v)
					continue
				}
			}
		}
		out = append(out, big.NewInt(int64(i)))
	}
	return out
}

// IsMutable mirrors `private def isMutable: Property[PExpression] = createBinaryProperty("mutable") {...}`.
func (t *TypeInfoImpl) IsMutable() property.Property[ast.PExpression] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.assign.isMutable == nil {
		t.assign.isMutable = property.CreateBinaryProperty[ast.PExpression]("mutable", func(e ast.PExpression) bool {
			p, ok := t.Resolve(e)
			if !ok {
				return true
			}
			switch r := p.(type) {
			case *ap.GlobalVariable:
				return r.Symb.Addressable()
			case *ap.IndexedExp:
				return t.IsMutable().Apply(r.Base)
			case *ap.FieldSelection:
				return t.IsMutable().Apply(r.Base)
			}
			return true
		})
	}
	return t.assign.isMutable
}
