// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: the property traits TypeIdentity.scala, TypeMerging.scala, Comparability.scala and
// Convertibility.scala of viper.gobra.frontend.info.implementation.property at
// baa53cceb32035d0edf36bad9f132a92a16d8d06. Each is `trait X extends BaseProperty { this:
// TypeInfoImpl => }`; members are methods on *TypeInfoImpl. Property[A] is
// property.Property[A]; match case order is preserved.
package implementation

import (
	"strings"

	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/util"
)

type typeIdentityAttrs struct {
	identicalTypes    *property.Property[typePair]
	typeMergeAll      func([]st.Type) (st.Type, bool)
	mergeableTypes    *property.Property[typePair]
	allMergeableTypes *property.Property[[]st.Type]
	comparableTypes   *property.Property[typePair]
	ghostComparableTypes *property.Property[typePair]
	comparableType    *property.Property[st.Type]
	convertibleTo     *property.Property[convTriple]
}

// typePair is Scala's (Type, Type).
type typePair struct{ L, R st.Type }

// convTriple is Scala's (Type, Type, Boolean).
type convTriple struct {
	L, R   st.Type
	MayInit bool
}

func (t *TypeInfoImpl) single(x st.Type) (st.Type, bool) { return st.Single.Unapply(x) }

func isIntT(x st.Type) bool { _, ok := x.(*st.IntT); return ok }

func isFloatT(x st.Type) bool { _, ok := x.(st.FloatT); return ok }

func isDecl(x st.Type) bool { _, ok := x.(*st.DeclaredT); return ok }

func isPointerT(x st.Type) bool { _, ok := x.(st.PointerT); return ok }

// Scala interpolates the Type's toString. The native sealed carrier's concrete
// values provide String, but the Type interface itself exposes only its marker.
func typeIdentityRender(t st.Type) string {
	if t == nil { return "null" }
	return t.(interface{ String() string }).String()
}

// IdenticalTypes mirrors `lazy val identicalTypes: Property[(Type, Type)]`.
func (t *TypeInfoImpl) IdenticalTypes() property.Property[typePair] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.typeId.identicalTypes == nil {
		var prop property.Property[typePair]
		var identical func(l, r st.Type) bool
		identical = func(l, r st.Type) bool { return prop.Apply(typePair{l, r}) }
		prop = property.CreateFlatProperty[typePair](
			func(p typePair) string { return typeIdentityRender(p.L) + " is not identical to " + typeIdentityRender(p.R) },
			func(p typePair) bool {
				lst, lok := t.single(p.L)
				rst, rok := t.single(p.R)
				if !(lok && rok) {
					// case (InternalTupleT(lv), InternalTupleT(rv)) / (VoidType, InternalTupleT(Vector())) / (InternalTupleT(Vector()), VoidType)
					if lv, ok := p.L.(*st.InternalTupleT); ok {
						if rv, ok := p.R.(*st.InternalTupleT); ok {
							return identicalAll(lv.Ts(), rv.Ts(), identical)
						}
						if p.R == st.VoidType && len(lv.Ts()) == 0 {
							return true
						}
					}
					if p.L == st.VoidType {
						if rv, ok := p.R.(*st.InternalTupleT); ok && len(rv.Ts()) == 0 {
							return true
						}
					}
					return false
				}
				// Stable Scala case-object patterns bind the actual native singleton values,
				// whose concrete Go struct types are private to the base package.
				switch lst {
				case st.BooleanT, st.AssertionT, st.StringT, st.PermissionT, st.Float32T, st.Float64T, st.SortT, st.VoidType:
					return rst == lst
				}
				switch l := lst.(type) {
				case *st.IntT:
					if y, ok := rst.(*st.IntT); ok {
						x, yk := l.Kind(), y.Kind()
						if util.EqualIntegerKinds(x, yk) {
							return true
						}
						// Set(x,y).subsetOf the two Scala alias sets, using the
						// same IntegerKind case-class equality as x == y.
						inAliasSet := func(k, a, b util.IntegerKind) bool {
							return util.EqualIntegerKinds(k, a) || util.EqualIntegerKinds(k, b)
						}
						return (inAliasSet(x, util.SignedInteger32, util.Rune) && inAliasSet(yk, util.SignedInteger32, util.Rune)) ||
							(inAliasSet(x, util.UnsignedInteger8, util.Byte) && inAliasSet(yk, util.UnsignedInteger8, util.Byte))
					}
				case *st.DeclaredT:
					if r, ok := rst.(*st.DeclaredT); ok {
						return l.Decl() == r.Decl() && l.Context() == r.Context()
					}
				case *st.ArrayT:
					if r, ok := rst.(*st.ArrayT); ok {
						return l.Length().Cmp(r.Length()) == 0 && identical(l.Elem(), r.Elem())
					}
				case *st.SliceT:
					if r, ok := rst.(*st.SliceT); ok {
						return identical(l.Elem(), r.Elem())
					}
				case *st.GhostSliceT:
					if r, ok := rst.(*st.GhostSliceT); ok {
						return identical(l.Elem(), r.Elem())
					}
				case *st.MapT:
					if r, ok := rst.(*st.MapT); ok {
						return identical(l.Key(), r.Key()) && identical(l.Elem(), r.Elem())
					}
				case *st.SequenceT:
					if r, ok := rst.(*st.SequenceT); ok {
						return identical(l.Elem(), r.Elem())
					}
				case *st.SetT:
					if r, ok := rst.(*st.SetT); ok {
						return identical(l.Elem(), r.Elem())
					}
				case *st.MultisetT:
					if r, ok := rst.(*st.MultisetT); ok {
						return identical(l.Elem(), r.Elem())
					}
				case *st.MathMapT:
					if r, ok := rst.(*st.MathMapT); ok {
						return identical(l.Key(), r.Key()) && identical(l.Elem(), r.Elem())
					}
				case *st.OptionT:
					if r, ok := rst.(*st.OptionT); ok {
						return identical(l.Elem(), r.Elem())
					}
				case *st.DomainT:
					_, ok := rst.(*st.DomainT)
					return ok && l == rst
				case *st.AdtT:
					_, ok := rst.(*st.AdtT)
					return ok && l == rst
				case *st.StructT:
					if r, ok := rst.(*st.StructT); ok {
						if !(l.IsGhost() == r.IsGhost() && l.Context() == r.Context() && len(l.Clauses().Entries()) == len(r.Clauses().Entries())) {
							return false
						}
						le, re := l.Clauses().Entries(), r.Clauses().Entries()
						for i := range le {
							lc, rc := le[i].Clause, re[i].Clause
							_, lf := lc.(*st.StructFieldT)
							_, rf := rc.(*st.StructFieldT)
							_, lemb := lc.(*st.StructEmbeddedT)
							_, remb := rc.(*st.StructEmbeddedT)
							if !(le[i].Name == re[i].Name && lc.IsGhost() == rc.IsGhost() && identical(lc.Typ(), rc.Typ()) && ((lf && rf) || (lemb && remb))) {
								return false
							}
						}
						return true
					}
				case *st.InterfaceT:
					if r, ok := rst.(*st.InterfaceT); ok {
						lm := t.InterfaceMethodSet(l).ToMap()
						rm := t.InterfaceMethodSet(r).ToMap()
						for k, lv := range lm {
							rv, ok := rm[k]
							if !ok || !identical(t.MemberType(lv), t.MemberType(rv)) {
								return false
							}
						}
						for k, rv := range rm {
							lv, ok := lm[k]
							if !ok || !identical(t.MemberType(rv), t.MemberType(lv)) {
								return false
							}
						}
						return true
					}
				case *st.ActualPointerT:
					if r, ok := rst.(*st.ActualPointerT); ok {
						return identical(l.Elem(), r.Elem())
					}
				case *st.GhostPointerT:
					if r, ok := rst.(*st.GhostPointerT); ok {
						return identical(l.Elem(), r.Elem())
					}
				case *st.FunctionT:
					if r, ok := rst.(*st.FunctionT); ok {
						return len(l.Args()) == len(r.Args()) && identicalAll(l.Args(), r.Args(), identical) && identical(l.Result(), r.Result())
					}
				case *st.VariadicT:
					if r, ok := rst.(*st.VariadicT); ok {
						return identical(l.Elem(), r.Elem())
					}
				case *st.PredT:
					if r, ok := rst.(*st.PredT); ok {
						return len(l.Args()) == len(r.Args()) && identicalAll(l.Args(), r.Args(), identical)
					}
				case *st.ChannelT:
					if r, ok := rst.(*st.ChannelT); ok {
						return identical(l.Elem(), r.Elem()) && l.Mod() == r.Mod()
					}
				}
				return false
			})
		t.typeId.identicalTypes = &prop
	}
	return *t.typeId.identicalTypes
}

func identicalAll(ls, rs []st.Type, identical func(st.Type, st.Type) bool) bool {
	if len(ls) != len(rs) {
		return false
	}
	for i := range ls {
		if !identical(ls[i], rs[i]) {
			return false
		}
	}
	return true
}

// TypeMerge mirrors `def typeMerge(l, r): Option[Type]`.
func (t *TypeInfoImpl) TypeMerge(l, r st.Type) (st.Type, bool) {
	lst, lok := t.single(l)
	rst, rok := t.single(r)
	if lok && rok {
		identical := func(a, b st.Type) bool { return t.IdenticalTypes().Apply(typePair{a, b}) }
		under := func(x st.Type) st.Type { return t.UnderlyingType().Apply(x) }
		a, b := lst, rst
		switch {
		case identical(a, b):
			return a, true
		case identical(under(a), b):
			return a, true
		case identical(a, under(b)):
			return b, true
		}
		if t.isUntypedIntConst(b) && isIntT(under(a)) {
			return a, true
		}
		if t.isUntypedIntConst(a) && isIntT(under(b)) {
			return b, true
		}
		if t.isUntypedIntConst(b) && isFloatT(under(a)) {
			return a, true
		}
		if t.isUntypedIntConst(a) && isFloatT(under(b)) {
			return b, true
		}
		if b == st.UnboundedFloatT && isFloatT(under(a)) {
			return a, true
		}
		if a == st.UnboundedFloatT && isFloatT(under(b)) {
			return b, true
		}
		if a == st.BooleanT && b == st.AssertionT {
			return st.AssertionT, true
		}
		if a == st.AssertionT && b == st.BooleanT {
			return st.AssertionT, true
		}
		if isIntT(a) && st.IsPermissionT(b) {
			return st.PermissionT, true
		}
		if st.IsPermissionT(a) && isIntT(b) {
			return st.PermissionT, true
		}
		if ls, ok := a.(*st.SequenceT); ok {
			if rs, ok := b.(*st.SequenceT); ok {
				if m, ok := t.TypeMerge(ls.Elem(), rs.Elem()); ok {
					return st.NewSequenceT(m), true
				}
				return nil, false
			}
		}
		if ls, ok := a.(*st.SetT); ok {
			if rs, ok := b.(*st.SetT); ok {
				if m, ok := t.TypeMerge(ls.Elem(), rs.Elem()); ok {
					return st.NewSetT(m), true
				}
				return nil, false
			}
		}
		if ls, ok := a.(*st.MultisetT); ok {
			if rs, ok := b.(*st.MultisetT); ok {
				if m, ok := t.TypeMerge(ls.Elem(), rs.Elem()); ok {
					return st.NewMultisetT(m), true
				}
				return nil, false
			}
		}
		if la, ok := a.(*st.ArrayT); ok {
			if ra, ok := b.(*st.ArrayT); ok && la.Length().Cmp(ra.Length()) == 0 {
				if m, ok := t.TypeMerge(la.Elem(), ra.Elem()); ok {
					return st.NewArrayT(la.Length(), m), true
				}
				return nil, false
			}
		}
		if ls, ok := a.(*st.SliceT); ok {
			if rs, ok := b.(*st.SliceT); ok {
				if m, ok := t.TypeMerge(ls.Elem(), rs.Elem()); ok {
					return st.NewSliceT(m), true
				}
				return nil, false
			}
		}
		if ls, ok := a.(*st.GhostSliceT); ok {
			if rs, ok := b.(*st.GhostSliceT); ok {
				if m, ok := t.TypeMerge(ls.Elem(), rs.Elem()); ok {
					return st.NewGhostSliceT(m), true
				}
				return nil, false
			}
		}
		if lm, ok := a.(*st.MapT); ok {
			if rm, ok := b.(*st.MapT); ok {
				k, kok := t.TypeMerge(lm.Key(), rm.Key())
				if !kok {
					return nil, false
				}
				v, vok := t.TypeMerge(lm.Elem(), rm.Elem())
				if vok {
					return st.NewMapT(k, v), true
				}
				return nil, false
			}
		}
		if lp, ok := a.(*st.ActualPointerT); ok {
			if rp, ok := b.(*st.ActualPointerT); ok {
				if m, ok := t.TypeMerge(lp.Elem(), rp.Elem()); ok {
					return st.NewActualPointerT(m), true
				}
				return nil, false
			}
		}
		if lg, ok := a.(*st.GhostPointerT); ok {
			if rg, ok := b.(*st.GhostPointerT); ok {
				if m, ok := t.TypeMerge(lg.Elem(), rg.Elem()); ok {
					return st.NewGhostPointerT(m), true
				}
				return nil, false
			}
		}
		if lc, ok := a.(*st.ChannelT); ok {
			if rc, ok := b.(*st.ChannelT); ok && lc.Mod() == rc.Mod() {
				if m, ok := t.TypeMerge(lc.Elem(), rc.Elem()); ok {
					return st.NewChannelT(m, lc.Mod()), true
				}
				return nil, false
			}
		}
		return nil, false
	}
	if lv, ok := l.(*st.InternalTupleT); ok {
		if rv, ok := r.(*st.InternalTupleT); ok {
			// Scala Vector.zip truncates to the shorter input, and its map
			// evaluates every pair before checking whether any result is None.
			left, right := lv.Ts(), rv.Ts()
			v := make([]st.Type, 0, min(len(left), len(right)))
			allDefined := true
			for i := 0; i < min(len(left), len(right)); i++ {
				m, ok := t.TypeMerge(left[i], right[i])
				allDefined = allDefined && ok
				v = append(v, m)
			}
			if !allDefined {
				return nil, false
			}
			return st.NewInternalTupleT(v), true
		}
	}
	return nil, false
}

// UntypedIntConst mirrors ExprTyping's `val UNTYPED_INT_CONST: Type = IntT(config.typeBounds.UntypedConst)`
// (ExprTyping.scala:26); it depends on the config, so it is a method on the hub.
func (t *TypeInfoImpl) UntypedIntConst() st.Type {
	return st.NewIntT(t.config.TypeBounds().UntypedConst)
}

// isUntypedIntConst is the Scala pattern `case UNTYPED_INT_CONST`: IntT with the config's
// untyped-constant kind (Scala matches the case class by structural equality of the kind).
func (t *TypeInfoImpl) isUntypedIntConst(x st.Type) bool {
	it, ok := x.(*st.IntT)
	return ok && util.EqualIntegerKinds(it.Kind(), t.config.TypeBounds().UntypedConst)
}

// TypeMergeAll mirrors `def typeMergeAll(ts): Option[Type]`.
func (t *TypeInfoImpl) TypeMergeAll(ts []st.Type) (st.Type, bool) {
	if len(ts) == 0 {
		return nil, false
	}
	cur, ok := ts[0], true
	for _, x := range ts[1:] {
		if !ok {
			return nil, false
		}
		cur, ok = t.TypeMerge(cur, x)
	}
	return cur, ok
}

// MergeableTypes mirrors `lazy val mergeableTypes: Property[(Type, Type)]`.
func (t *TypeInfoImpl) MergeableTypes() property.Property[typePair] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.typeId.mergeableTypes == nil {
		prop := property.CreateFlatProperty[typePair](
			func(p typePair) string { return typeIdentityRender(p.L) + " is not mergeable with " + typeIdentityRender(p.R) },
			func(p typePair) bool { _, ok := t.TypeMerge(p.L, p.R); return ok })
		t.typeId.mergeableTypes = &prop
	}
	return *t.typeId.mergeableTypes
}

// AllMergeableTypes mirrors `lazy val allMergeableTypes: Property[Vector[Type]]`.
func (t *TypeInfoImpl) AllMergeableTypes() property.Property[[]st.Type] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.typeId.allMergeableTypes == nil {
		prop := property.CreateFlatProperty[[]st.Type](
			func(xs []st.Type) string {
				parts := make([]string, len(xs))
				for i, x := range xs {
					parts[i] = typeIdentityRender(x)
				}
				return strings.Join(parts, ",") + " are not mergeable"
			},
			func(xs []st.Type) bool { _, ok := t.TypeMergeAll(xs); return ok })
		t.typeId.allMergeableTypes = &prop
	}
	return *t.typeId.allMergeableTypes
}

// ComparableTypes mirrors `lazy val comparableTypes: Property[(Type, Type)]`.
func (t *TypeInfoImpl) ComparableTypes() property.Property[typePair] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.typeId.comparableTypes == nil {
		prop := property.CreateFlatProperty[typePair](
			func(p typePair) string { return typeIdentityRender(p.L) + " is not comparable with " + typeIdentityRender(p.R) },
			func(p typePair) bool {
				left, lok := t.single(p.L)
				right, rok := t.single(p.R)
				if !(lok && rok) {
					return false
				}
				if !(t.AssignableTo().Apply(assignTriple{left, right, false}) || t.AssignableTo().Apply(assignTriple{right, left, false})) {
					return false
				}
				switch {
				case t.ComparableType().Apply(left) && t.ComparableType().Apply(right):
					return true
				case left == st.NilType && t.IsPointerType().Apply(right):
					return true
				case right == st.NilType && t.IsPointerType().Apply(left):
					return true
				}
				return false
			})
		t.typeId.comparableTypes = &prop
	}
	return *t.typeId.comparableTypes
}

// GhostComparableTypes mirrors `lazy val ghostComparableTypes`.
func (t *TypeInfoImpl) GhostComparableTypes() property.Property[typePair] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.typeId.ghostComparableTypes == nil {
		prop := property.CreateFlatProperty[typePair](
			func(p typePair) string { return typeIdentityRender(p.L) + " is not comparable in ghost with " + typeIdentityRender(p.R) },
			func(p typePair) bool {
				left, lok := t.single(p.L)
				right, rok := t.single(p.R)
				if !(lok && rok) {
					return false
				}
				return t.AssignableTo().Apply(assignTriple{left, right, false}) || t.AssignableTo().Apply(assignTriple{right, left, false})
			})
		t.typeId.ghostComparableTypes = &prop
	}
	return *t.typeId.ghostComparableTypes
}

// ComparableType mirrors `lazy val comparableType: Property[Type] = createBinaryProperty("comparable") {...}`.
func (t *TypeInfoImpl) ComparableType() property.Property[st.Type] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.typeId.comparableType == nil {
		prop := property.CreateBinaryProperty[st.Type]("comparable", func(typ st.Type) bool {
			stt, ok := t.single(typ)
			if !ok {
				return false
			}
			switch ut := t.UnderlyingType().Apply(stt).(type) {
			case *st.StructT:
				members := resolution.Collect[st.Type](t.StructMemberSet().Apply(ut), func(_ string, m st.StructMember) (st.Type, bool) {
					switch f := m.(type) {
					case *st.Field:
						return f.Context().(info.ExternalTypeInfo).SymbType(f.Decl.Typ), true
					case *st.Embbed:
						return f.Context().(info.ExternalTypeInfo).TypOfMisc(f.Decl.Typ), true
					}
					var zero st.Type
					return zero, false
				})
				for _, m := range members {
					if !t.ComparableType().Apply(m) {
						return false
					}
				}
				return true
			case *st.SliceT, *st.GhostSliceT, *st.MapT, *st.FunctionT:
				return false
			}
			return true
		})
		t.typeId.comparableType = &prop
	}
	return *t.typeId.comparableType
}

// ConvertibleTo mirrors `lazy val convertibleTo: Property[(Type, Type, Boolean)]`.
func (t *TypeInfoImpl) ConvertibleTo() property.Property[convTriple] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.typeId.convertibleTo == nil {
		prop := property.CreateFlatPropertyWithReason[convTriple](
			func(c convTriple) string { return typeIdentityRender(c.L) + " is not convertible to " + typeIdentityRender(c.R) },
			func(c convTriple) property.PropertyResult {
				lst, lok := t.single(c.L)
				rst, rok := t.single(c.R)
				if !(lok && rok) {
					return property.ErrorProp(nil)
				}
				left, right, mayInit := lst, rst, c.MayInit
				assignable := func(a, b st.Type, mi bool) bool { return t.AssignableTo().Apply(assignTriple{a, b, mi}) }
				switch {
				case assignable(left, right, mayInit):
					return property.SuccessProp()
				case mayInit && assignable(left, right, false):
					return property.FailedProp(func() string {
						return "Type " + typeIdentityRender(right) + " may not be converted to type " + typeIdentityRender(left) + " in code that may run during the initialization of this current package."
					}, true)
				}
				if isIntT(left) && right == st.Float32T {
					return property.SuccessProp()
				}
				if isIntT(left) && right == st.Float64T {
					return property.SuccessProp()
				}
				if isFloatT(left) && isIntT(right) {
					return property.SuccessProp()
				}
				if isIntT(left) && isIntT(right) {
					return property.SuccessProp()
				}
				if ls, ok := left.(*st.SliceT); ok && t.isByteIntT(ls.Elem()) && st.IsStringT(right) {
					return property.SuccessProp()
				}
				if st.IsStringT(left) {
					if rs, ok := right.(*st.SliceT); ok && t.isByteIntT(rs.Elem()) {
						return property.SuccessProp()
					}
				}
				if isIntT(left) && st.IsPermissionT(right) {
					return property.SuccessProp()
				}
				ul, ur := t.UnderlyingType().Apply(left), t.UnderlyingType().Apply(right)
				switch {
				case t.IdenticalTypes().Apply(typePair{ul, ur}):
					return property.SuccessProp()
				case isIntT(ul) && isIntT(ur):
					return property.SuccessProp()
				}
				if lp, ok := ul.(*st.ActualPointerT); ok {
					if rp, ok := ur.(*st.ActualPointerT); ok && t.IdenticalTypes().Apply(typePair{t.UnderlyingType().Apply(lp.Elem()), t.UnderlyingType().Apply(rp.Elem())}) && !(isDecl(left) && isDecl(right)) {
						return property.SuccessProp()
					}
				}
				if lg, ok := ul.(*st.GhostPointerT); ok {
					if rg, ok := ur.(*st.GhostPointerT); ok && t.IdenticalTypes().Apply(typePair{t.UnderlyingType().Apply(lg.Elem()), t.UnderlyingType().Apply(rg.Elem())}) && !(isDecl(left) && isDecl(right)) {
						return property.SuccessProp()
					}
				}
				return property.ErrorProp(nil)
			})
		t.typeId.convertibleTo = &prop
	}
	return *t.typeId.convertibleTo
}

func (t *TypeInfoImpl) isByteIntT(x st.Type) bool {
	if it, ok := x.(*st.IntT); ok {
		return util.EqualIntegerKinds(it.Kind(), t.config.TypeBounds().Byte)
	}
	return false
}
