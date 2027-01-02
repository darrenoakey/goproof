// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/property/UnderlyingType.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Trait with self type TypeInfoImpl; members are methods on *TypeInfoImpl. `attr` values
// are lazily built CachedAttributes. Option[X] is (X, bool); Either[A, B] is two optionals.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/sourcebase"
)

type underlyingAttrs struct {
	underlyingType          *sourcebase.CachedAttribute[st.Type, st.Type]
	underlyingTypeWithCtxP  *sourcebase.CachedAttribute[ast.PType, func() (ast.PType, underlyingTypeCtx, bool)]
	underlyingTypePE        *sourcebase.CachedAttribute[ast.PEmbeddedType, func() (*ast.PEmbeddedPointer, ast.PType, bool)]
	derefType               *sourcebase.CachedAttribute[st.Type, func() (st.Type, bool)]
	derefTypeP              *sourcebase.CachedAttribute[ast.PType, func() (ast.PType, bool)]
	derefTypePE             *sourcebase.CachedAttribute[ast.PEmbeddedType, func() (ast.PType, bool)]
	isClassType             *property.Property[st.Type]
	isClassTypeP            *property.Property[ast.PType]
	isClassTypePE           *property.Property[ast.PEmbeddedType]
	isInterfaceType         *property.Property[st.Type]
	isInterfaceTypeP        *property.Property[ast.PType]
	isInterfaceTypePE       *property.Property[ast.PEmbeddedType]
	isClassOrInterfaceType  *property.Property[st.Type]
	isClassOrInterfaceTypeP *property.Property[ast.PType]
	isClassOrInterfaceTypePE *property.Property[ast.PEmbeddedType]
	isPointerType           *property.Property[st.Type]
	isNotPointerType        *property.Property[st.Type]
	isNotPointerTypeP       *property.Property[ast.PType]
	isNotPointerTypePE      *property.Property[ast.PEmbeddedType]
	isReceiverType          *property.Property[st.Type]
}

// underlyingTypeCtx stands for the `UnderlyingType` trait of the resolving context.
type underlyingTypeCtx interface {
	UnderlyingTypeWithCtxP() *sourcebase.CachedAttribute[ast.PType, func() (ast.PType, underlyingTypeCtx, bool)]
}

// UnderlyingType mirrors `lazy val underlyingType: Type => Type = attr { case Single(DeclaredT(t, context)) => underlyingType(context.symbType(t.right)); case t => t }`.
func (t *TypeInfoImpl) UnderlyingType() *sourcebase.CachedAttribute[st.Type, st.Type] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.underlying.underlyingType == nil {
		var attr *sourcebase.CachedAttribute[st.Type, st.Type]
		attr = sourcebase.AttrWithName[st.Type]("underlyingType", func(typ st.Type) st.Type {
			if single, ok := st.Single.Unapply(typ); ok {
				if d, isDecl := single.(*st.DeclaredT); isDecl {
					return attr.Apply(d.Context().(info.ExternalTypeInfo).SymbType(d.Decl().GetRight()))
				}
			}
			return typ
		})
		t.underlying.underlyingType = attr
	}
	return t.underlying.underlyingType
}

// UnderlyingTypeP mirrors `lazy val underlyingTypeP = t => underlyingTypeWithCtxP(t).map(_._1)`.
func (t *TypeInfoImpl) UnderlyingTypeP(typ ast.PType) (ast.PType, bool) {
	p, _, ok := t.UnderlyingTypeWithCtxP().Apply(typ)()
	return p, ok
}

// UnderlyingTypeWithCtxP mirrors `lazy val underlyingTypeWithCtxP`. Its `inCtx` delegates
// to the context when that context is itself an UnderlyingType (a dependent TypeInfoImpl).
func (t *TypeInfoImpl) UnderlyingTypeWithCtxP() *sourcebase.CachedAttribute[ast.PType, func() (ast.PType, underlyingTypeCtx, bool)] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.underlying.underlyingTypeWithCtxP == nil {
		t.underlying.underlyingTypeWithCtxP = sourcebase.AttrWithName[ast.PType]("underlyingTypeWithCtxP", func(typ ast.PType) func() (ast.PType, underlyingTypeCtx, bool) {
			some := func(p ast.PType, ctx underlyingTypeCtx) func() (ast.PType, underlyingTypeCtx, bool) {
				return func() (ast.PType, underlyingTypeCtx, bool) { return p, ctx, true }
			}
			none := func() (ast.PType, underlyingTypeCtx, bool) { return nil, nil, false }
			inCtx := func(c st.ExternalTypeInfo, rhs ast.PType) func() (ast.PType, underlyingTypeCtx, bool) {
				if uc, ok := c.(underlyingTypeCtx); ok {
					return uc.UnderlyingTypeWithCtxP().Apply(rhs)
				}
				return none
			}
			switch n := typ.(type) {
			case *ast.PNamedOperand:
				switch e := t.Entity().Apply(n.Id).(type) {
				case *st.NamedType:
					return inCtx(e.Context(), e.TypeDecl().(*ast.PTypeDef).Right)
				case *st.TypeAlias:
					return inCtx(e.Context(), e.TypeDecl().(*ast.PTypeAlias).Right)
				case *st.BuiltInType:
					if value, isType := e.Tag().(st.BuiltInTypeTag).Node().(ast.PType); isType {
						return some(value, t)
					}
					return none
				case *st.AdtClause:
					return some(e.TypeDecl.Right, t)
				}
				return none // type not defined
			case *ast.PDot:
				switch e := t.Entity().Apply(n.Id).(type) {
				case *st.NamedType:
					return inCtx(e.Context(), e.TypeDecl().(*ast.PTypeDef).Right)
				case *st.TypeAlias:
					return inCtx(e.Context(), e.TypeDecl().(*ast.PTypeAlias).Right)
				case *st.AdtClause:
					return some(e.TypeDecl.Right, t)
				}
				return none // type not defined
			default:
				return some(typ, t)
			}
		})
	}
	return t.underlying.underlyingTypeWithCtxP
}

// UnderlyingTypePE mirrors `lazy val underlyingTypePE: PEmbeddedType => Either[PEmbeddedPointer, Option[PType]]`:
// Left(t) is (t, nil, true); Right(Some(p)) is (nil, p, true); Right(None) is (nil, nil, false).
func (t *TypeInfoImpl) UnderlyingTypePE() *sourcebase.CachedAttribute[ast.PEmbeddedType, func() (*ast.PEmbeddedPointer, ast.PType, bool)] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.underlying.underlyingTypePE == nil {
		t.underlying.underlyingTypePE = sourcebase.AttrWithName[ast.PEmbeddedType]("underlyingTypePE", func(typ ast.PEmbeddedType) func() (*ast.PEmbeddedPointer, ast.PType, bool) {
			switch n := typ.(type) {
			case *ast.PEmbeddedName:
				return func() (*ast.PEmbeddedPointer, ast.PType, bool) {
					p, ok := t.UnderlyingTypeP(n.Typ)
					return nil, p, ok
				}
			case *ast.PEmbeddedPointer:
				return func() (*ast.PEmbeddedPointer, ast.PType, bool) { return n, nil, true }
			}
			panic("underlyingTypePE: unmatched embedded type")
		})
	}
	return t.underlying.underlyingTypePE
}

// DerefType mirrors `lazy val derefType: Type => Option[Type]`.
func (t *TypeInfoImpl) DerefType() *sourcebase.CachedAttribute[st.Type, func() (st.Type, bool)] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.underlying.derefType == nil {
		var attr *sourcebase.CachedAttribute[st.Type, func() (st.Type, bool)]
		attr = sourcebase.AttrWithName[st.Type]("derefType", func(typ st.Type) func() (st.Type, bool) {
			none := func() (st.Type, bool) { return nil, false }
			single, ok := st.Single.Unapply(typ)
			if !ok {
				return none
			}
			switch s := single.(type) {
			case *st.DeclaredT:
				return attr.Apply(s.Context().(info.ExternalTypeInfo).SymbType(s.Decl().GetRight()))
			case st.PointerT:
				elem := s.Elem()
				return func() (st.Type, bool) { return elem, true }
			}
			return none
		})
		t.underlying.derefType = attr
	}
	return t.underlying.derefType
}

// DerefTypeP mirrors `lazy val derefTypeP = attr { t => underlyingTypeP(t) match { case Some(n: PDeref) => asType(n.base); case _ => None } }`.
func (t *TypeInfoImpl) DerefTypeP() *sourcebase.CachedAttribute[ast.PType, func() (ast.PType, bool)] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.underlying.derefTypeP == nil {
		t.underlying.derefTypeP = sourcebase.AttrWithName[ast.PType]("derefTypeP", func(typ ast.PType) func() (ast.PType, bool) {
			if n, ok := t.UnderlyingTypeP(typ); ok {
				if d, isDeref := n.(*ast.PDeref); isDeref {
					return func() (ast.PType, bool) { return t.AsType(d.Base) }
				}
			}
			return func() (ast.PType, bool) { return nil, false }
		})
	}
	return t.underlying.derefTypeP
}

// DerefTypePE mirrors `lazy val derefTypePE`.
func (t *TypeInfoImpl) DerefTypePE() *sourcebase.CachedAttribute[ast.PEmbeddedType, func() (ast.PType, bool)] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.underlying.derefTypePE == nil {
		t.underlying.derefTypePE = sourcebase.AttrWithName[ast.PEmbeddedType]("derefTypePE", func(typ ast.PEmbeddedType) func() (ast.PType, bool) {
			ptr, p, ok := t.UnderlyingTypePE().Apply(typ)()
			switch {
			case ok && ptr != nil:
				elem := ptr.Typ
				return func() (ast.PType, bool) { return elem, true }
			case ok && p != nil:
				if d, isDeref := p.(*ast.PDeref); isDeref {
					return func() (ast.PType, bool) { return t.AsType(d.Base) }
				}
			}
			return func() (ast.PType, bool) { return nil, false }
		})
	}
	return t.underlying.derefTypePE
}

// IsClassType mirrors `lazy val isClassType: Property[Type] = createBinaryProperty("a class type") { t => ... }`.
func (t *TypeInfoImpl) IsClassType() property.Property[st.Type] {
	return underlyingBinaryProperty(t, &t.underlying.isClassType, "a class type", func(typ st.Type) bool {
		var relevantT st.Type
		if value, ok := t.DerefType().Apply(typ)(); ok {
			relevantT = t.UnderlyingType().Apply(value)
		} else {
			relevantT = t.UnderlyingType().Apply(typ)
		}
		_, isStruct := relevantT.(*st.StructT)
		return isStruct
	})
}

// IsClassTypeP mirrors `lazy val isClassTypeP: Property[PType]`.
func (t *TypeInfoImpl) IsClassTypeP() property.Property[ast.PType] {
	return underlyingBinaryProperty(t, &t.underlying.isClassTypeP, "a class type", func(typ ast.PType) bool {
		var relevantT ast.PType
		var present bool
		if value, ok := t.DerefTypeP().Apply(typ)(); ok {
			relevantT, present = t.UnderlyingTypeP(value)
		} else {
			relevantT, present = t.UnderlyingTypeP(typ)
		}
		_, isStruct := relevantT.(*ast.PStructType)
		return present && isStruct
	})
}

// underlyingBinaryProperty initializes a Scala lazy Property value once. The
// factory captures the check without invoking it; argument evaluation remains
// outside lazyMu on each Property.Apply or Property.Errors.
func underlyingBinaryProperty[A any](t *TypeInfoImpl, cell **property.Property[A], name string, check func(A) bool) property.Property[A] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if *cell == nil {
		p := property.CreateBinaryProperty[A](name, check)
		*cell = &p
	}
	return **cell
}

// IsClassTypePE mirrors isClassTypePE.
func (t *TypeInfoImpl) IsClassTypePE() property.Property[ast.PEmbeddedType] {
	return underlyingBinaryProperty(t, &t.underlying.isClassTypePE, "a class type", func(typ ast.PEmbeddedType) bool {
		var relevantT ast.PType
		var present bool
		if value, ok := t.DerefTypePE().Apply(typ)(); ok {
			relevantT, present = t.UnderlyingTypeP(value)
		} else {
			ptr, p, ok := t.UnderlyingTypePE().Apply(typ)()
			if ptr != nil {
				return false
			}
			relevantT, present = p, ok
		}
		_, isStruct := relevantT.(*ast.PStructType)
		return present && isStruct
	})
}

// IsInterfaceType mirrors isInterfaceType.
func (t *TypeInfoImpl) IsInterfaceType() property.Property[st.Type] {
	return underlyingBinaryProperty(t, &t.underlying.isInterfaceType, "an interface type", func(typ st.Type) bool {
		_, ok := t.UnderlyingType().Apply(typ).(*st.InterfaceT)
		return ok
	})
}

// IsInterfaceTypeP mirrors isInterfaceTypeP.
func (t *TypeInfoImpl) IsInterfaceTypeP() property.Property[ast.PType] {
	return underlyingBinaryProperty(t, &t.underlying.isInterfaceTypeP, "an interface type", func(typ ast.PType) bool {
		p, ok := t.UnderlyingTypeP(typ)
		_, isInterface := p.(*ast.PInterfaceType)
		return ok && isInterface
	})
}

// IsInterfaceTypePE mirrors isInterfaceTypePE.
func (t *TypeInfoImpl) IsInterfaceTypePE() property.Property[ast.PEmbeddedType] {
	return underlyingBinaryProperty(t, &t.underlying.isInterfaceTypePE, "an interface type", func(typ ast.PEmbeddedType) bool {
		ptr, p, ok := t.UnderlyingTypePE().Apply(typ)()
		_, isInterface := p.(*ast.PInterfaceType)
		return ok && ptr == nil && isInterface
	})
}

// IsClassOrInterfaceType mirrors isClassOrInterfaceType.
func (t *TypeInfoImpl) IsClassOrInterfaceType() property.Property[st.Type] {
	return underlyingBinaryProperty(t, &t.underlying.isClassOrInterfaceType, "a class or interface type", func(typ st.Type) bool {
		return t.IsClassType().Apply(typ) || t.IsInterfaceType().Apply(typ)
	})
}

// IsClassOrInterfaceTypeP mirrors isClassOrInterfaceTypeP.
func (t *TypeInfoImpl) IsClassOrInterfaceTypeP() property.Property[ast.PType] {
	return underlyingBinaryProperty(t, &t.underlying.isClassOrInterfaceTypeP, "a class or interface type", func(typ ast.PType) bool {
		return t.IsClassTypeP().Apply(typ) || t.IsInterfaceTypeP().Apply(typ)
	})
}

// IsClassOrInterfaceTypePE mirrors isClassOrInterfaceTypePE.
func (t *TypeInfoImpl) IsClassOrInterfaceTypePE() property.Property[ast.PEmbeddedType] {
	return underlyingBinaryProperty(t, &t.underlying.isClassOrInterfaceTypePE, "a class or interface type", func(typ ast.PEmbeddedType) bool {
		return t.IsClassTypePE().Apply(typ) || t.IsInterfaceTypePE().Apply(typ)
	})
}

// IsPointerType mirrors isPointerType.
func (t *TypeInfoImpl) IsPointerType() property.Property[st.Type] {
	return underlyingBinaryProperty(t, &t.underlying.isPointerType, "is a pointer type", func(typ st.Type) bool {
		underlying := t.UnderlyingType().Apply(typ)
		if underlying == st.NilType {
			return true
		}
		switch underlying.(type) {
		case st.PointerT, *st.SliceT, *st.GhostSliceT, *st.MapT, *st.ChannelT, *st.FunctionT, *st.InterfaceT:
			return true
		default:
			return false
		}
	})
}

// IsNotPointerType mirrors isNotPointerType.
func (t *TypeInfoImpl) IsNotPointerType() property.Property[st.Type] {
	return underlyingBinaryProperty(t, &t.underlying.isNotPointerType, "not a pointer type", func(typ st.Type) bool {
		var relevantT st.Type
		if value, ok := t.DerefType().Apply(typ)(); ok {
			relevantT = t.UnderlyingType().Apply(value)
		} else {
			relevantT = t.UnderlyingType().Apply(typ)
		}
		_, isPointer := relevantT.(st.PointerT)
		return !isPointer
	})
}

// IsNotPointerTypeP mirrors isNotPointerTypeP.
func (t *TypeInfoImpl) IsNotPointerTypeP() property.Property[ast.PType] {
	return underlyingBinaryProperty(t, &t.underlying.isNotPointerTypeP, "not a pointer type", func(typ ast.PType) bool {
		var relevantT ast.PType
		var present bool
		if value, ok := t.DerefTypeP().Apply(typ)(); ok {
			relevantT, present = t.UnderlyingTypeP(value)
		} else {
			relevantT, present = t.UnderlyingTypeP(typ)
		}
		_, isDeref := relevantT.(*ast.PDeref)
		return !present || !isDeref
	})
}

// IsNotPointerTypePE mirrors isNotPointerTypePE.
func (t *TypeInfoImpl) IsNotPointerTypePE() property.Property[ast.PEmbeddedType] {
	return underlyingBinaryProperty(t, &t.underlying.isNotPointerTypePE, "not a pointer type", func(typ ast.PEmbeddedType) bool {
		var relevantT ast.PType
		var present bool
		if value, ok := t.DerefTypePE().Apply(typ)(); ok {
			relevantT, present = t.UnderlyingTypeP(value)
		} else {
			ptr, p, ok := t.UnderlyingTypePE().Apply(typ)()
			if ptr != nil {
				return false
			}
			relevantT, present = p, ok
		}
		_, isDeref := relevantT.(*ast.PDeref)
		return !present || !isDeref
	})
}

// IsReceiverType mirrors isReceiverType, including its original diagnostic name.
func (t *TypeInfoImpl) IsReceiverType() property.Property[st.Type] {
	return underlyingBinaryProperty(t, &t.underlying.isReceiverType, "not a receiver type", func(typ st.Type) bool {
		switch x := typ.(type) {
		case *st.DeclaredT:
			return true
		case st.PointerT:
			_, ok := x.Elem().(*st.DeclaredT)
			return ok
		default:
			return false
		}
	})
}

// IsDefinedType mirrors isDefinedType and its original, deliberately restricted cases.
func (t *TypeInfoImpl) IsDefinedType(typ st.Type) bool {
	switch typ.(type) {
	case *st.IntT, *st.DeclaredT:
		return true
	default:
		return typ == st.BooleanT || typ == st.StringT
	}
}
