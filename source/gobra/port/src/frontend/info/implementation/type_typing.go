// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/TypeTyping.scala
// at baa53cceb32035d0edf36bad9f132a92a16d8d06; blob 2a93c79907166aca5fda5c79a7d33401a1a65496.
//
// PROVISIONAL, source-only: TypeInfoImpl needs the per-context typeTyping field;
// BaseTyping.WellDefType must delegate to typeWellDefinedness. The shared child
// well-definedness, IdTyping, MiscTyping, ghost and cross-context bindings must
// be completed by their owners, as must UnderlyingType.IsNotPointerTypeP/PE.
// Recursive evaluation relies on the shared CachedAttribute and
// CachedParamAttribute. They currently hold locks through callbacks; they must
// permit re-entry on different keys and report actual cycles.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	"gobra-direct/frontend/info"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// TypeInfoImpl owns these attributes; canonical types are scoped to that context.
type typeTypingAttrs struct {
	isType           WellDefinedness[ast.PExpressionOrType]
	wellDefAndType   WellDefinedness[ast.PType]
	typeSymbType     Typing[ast.PType]
	interfaceSymbType *sourcebase.CachedAttribute[*ast.PInterfaceType, *st.InterfaceT]
	structSymbType    *sourcebase.CachedParamAttribute[bool, *ast.PStructType, *st.StructT]
}

func (t *TypeInfoImpl) isTypeAttr() WellDefinedness[ast.PExpressionOrType] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.typeTyping.isType.memo == nil {
		t.typeTyping.isType = CreateWellDef(t, "isType", func(n ast.PExpressionOrType) []sourcebase.Message {
			_, typ := t.ExprOrType(n)
			return sourcebase.ErrorMessage(n, fmt.Sprintf("expected type, but got %v", n), typ == nil)
		})
	}
	return t.typeTyping.isType
}

func (t *TypeInfoImpl) IsType(n ast.PExpressionOrType) ValidityMessages {
	return t.isTypeAttr().Apply(n)
}

// isTypeOut is the message-only spelling used by the ghost typing mixins.
func (t *TypeInfoImpl) isTypeOut(n ast.PExpressionOrType) []sourcebase.Message {
	return t.IsType(n).Out()
}

func (t *TypeInfoImpl) WellDefAndType() WellDefinedness[ast.PType] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.typeTyping.wellDefAndType.memo == nil {
		t.typeTyping.wellDefAndType = CreateWellDef(t, "wellDefAndType", func(n ast.PType) []sourcebase.Message {
			out := append(sourcebase.NoMessages(), t.typeWellDefinedness().Out(n)...)
			return append(out, t.isTypeOut(n)...)
		})
	}
	return t.typeTyping.wellDefAndType
}

// typeWellDefinedness implements the implicit wellDefType attribute. The public
// WellDefType accessor lives in BaseTyping and requires lazy delegation here.
func (t *TypeInfoImpl) typeWellDefinedness() WellDefinedness[ast.PType] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.baseTyping.wellDefType.memo == nil {
		t.baseTyping.wellDefType = CreateWellDef(t, "wellDefType", func(typ ast.PType) []sourcebase.Message {
			switch n := typ.(type) {
			case ast.PActualType:
				return t.wellDefActualType(n)
			case ast.PGhostType:
				return t.wellDefGhostType(n)
			default:
				util.Violation(fmt.Sprintf("unmatched type %v", typ))
				return nil
			}
		})
	}
	return t.baseTyping.wellDefType
}

func (t *TypeInfoImpl) wellDefActualType(typ ast.PActualType) []sourcebase.Message {
	switch n := typ.(type) {
	case *ast.PBoolType, ast.PIntegerType, ast.PFloatType, *ast.PStringType:
		return sourcebase.NoMessages()
	case *ast.PArrayType:
		out := append(sourcebase.NoMessages(), t.isTypeOut(n.Elem)...)
		if value, ok := t.IntConstantEval(n.Len); ok {
			return append(out, sourcebase.ErrorMessage(n.Len, fmt.Sprintf("array length should be positive, but got %v", value), value.Sign() < 0)...)
		}
		return append(out, sourcebase.ErrorMessage(n, fmt.Sprintf("expected constant array length, but got %v", n.Len), true)...)
	case *ast.PVariadicType:
		return t.isTypeOut(n.Elem)
	case *ast.PSliceType:
		return t.isTypeOut(n.Elem)
	case *ast.PBiChannelType:
		return t.isTypeOut(n.Elem)
	case *ast.PSendChannelType:
		return t.isTypeOut(n.Elem)
	case *ast.PRecvChannelType:
		return t.isTypeOut(n.Elem)
	case *ast.PMethodReceiveName:
		return t.isTypeOut(n.Typ)
	case *ast.PMethodReceiveActualPointer:
		return t.isTypeOut(n.Typ)
	case *ast.PFunctionType:
		// Parameters and result are checked by well-definedness of children.
		return sourcebase.NoMessages()
	case *ast.PMapType:
		out := append(sourcebase.NoMessages(), t.isTypeOut(n.Key)...)
		out = append(out, t.isTypeOut(n.Elem)...)
		out = append(out, sourcebase.ErrorMessage(n, fmt.Sprintf("map key %v is not comparable", n.Key), !t.ComparableType().Apply(t.TypeSymbType(n.Key)))...)
		return append(out, sourcebase.ErrorMessage(n, fmt.Sprintf("map key %v can neither be a ghost struct nor contain ghost fields", n.Key), t.IsStructTypeWithGhostFields(t.TypeSymbType(n.Key)))...)
	case *ast.PStructType:
		if parents := t.tree.Parent().Apply(n); len(parents) != 0 {
			if _, ghost := parents[0].(*ast.PExplicitGhostStructType); ghost {
				return sourcebase.NoMessages() // Checked by wellDefGhostType.
			}
		}
		return t.wellDefStructType(n, false)
	case *ast.PInterfaceType:
		if recursive := sourcebase.ErrorMessage(n, "invalid recursive interface", t.CyclicInterfaceDef(n, nil)); len(recursive) != 0 {
			return recursive
		}
		methods := t.AddressableMethodSet().Apply(t.InterfaceSymbType(n))
		containsMayInit := methods.Exists(func(_ string, member st.TypeMember, _ []resolution.MemberPath) bool {
			m, ok := member.(*st.MethodSpec)
			return ok && m.Spec.Spec.MayBeUsedInInit
		})
		out := methods.Errors(n)
		out = append(out, sourcebase.ErrorMessage(n, "Interface declaration contains methods annotated with 'mayInit'.", containsMayInit)...)
		for _, sig := range n.MethSpecs.Values() {
			out = append(out, t.wellDefMethodSig(sig)...)
		}
		return append(out, t.ContainsRedeclarations(n)...)
	case ast.PExpressionAndType:
		out := append(sourcebase.NoMessages(), t.WellDefExprAndType().Out(n)...)
		return append(out, t.isTypeOut(n)...)
	default:
		util.Violation(fmt.Sprintf("unmatched actual type %v", typ))
		return nil
	}
}

func (t *TypeInfoImpl) wellDefStructType(n *ast.PStructType, isGhost bool) []sourcebase.Message {
	var noGhostEmbeddings []sourcebase.Message
	for _, clause := range n.Clauses.Values() {
		if g, ok := clause.(*ast.PExplicitGhostStructClause); ok {
			if _, embedded := g.Actual.(*ast.PEmbeddedDecl); embedded {
				noGhostEmbeddings = sourcebase.ErrorMessage(g, "embeddings cannot be ghost in a non-ghost struct", !isGhost)
				break
			}
		}
	}

	structT := t.structSymbType(n, isGhost)
	out := sourcebase.NoMessages()
	for _, e := range n.Embedded().Values() {
		out = append(out, t.IsNotPointerTypePE().Errors(e.Typ, e)...)
	}
	out = append(out, noGhostEmbeddings...)
	for _, f := range n.Fields().Values() {
		out = append(out, t.isTypeOut(f.Typ)...)
		out = append(out, t.IsNotPointerTypeP().Errors(f.Typ, f)...)
	}
	out = append(out, t.StructMemberSet().Apply(structT).Errors(n)...)
	out = append(out, t.AddressableMethodSet().Apply(structT).Errors(n)...)
	return append(out, sourcebase.ErrorMessage(n, "invalid recursive struct", t.CyclicStructDef(n, nil))...)
}

func (t *TypeInfoImpl) IsStructTypeWithGhostFields(typ st.Type) bool {
	single, ok := st.Single.Unapply(typ)
	if !ok {
		return false
	}
	s, ok := t.UnderlyingType().Apply(single).(*st.StructT)
	if !ok {
		return false
	}
	return t.StructMemberSet().Apply(s).Exists(func(_ string, member st.StructMember, _ []resolution.MemberPath) bool {
		switch m := member.(type) {
		case *st.Field:
			return m.Ghost() || t.IsStructTypeWithGhostFields(m.Context().(info.ExternalTypeInfo).SymbType(m.Decl.Typ))
		case *st.Embbed:
			return m.Ghost() || t.IsStructTypeWithGhostFields(m.Context().(info.ExternalTypeInfo).TypOfMisc(m.Decl.Typ))
		default:
			return false
		}
	})
}

func (t *TypeInfoImpl) typeSymbTypeAttr() Typing[ast.PType] {
	wellDef := t.typeWellDefinedness()
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.typeTyping.typeSymbType.memo == nil {
		t.typeTyping.typeSymbType = CreateTyping("typeSymbType", func(typ ast.PType) st.Type {
			var inferred st.Type
			switch n := typ.(type) {
			case ast.PActualType:
				inferred = t.actualTypeSymbType(n)
			case ast.PGhostType:
				inferred = t.ghostTypeSymbType(n)
			default:
				util.Violation(fmt.Sprintf("unmatched type %v", typ))
			}
			// Resolve aliases using their own context, including imported aliases.
			if d, ok := inferred.(*st.DeclaredT); ok {
				if alias, ok := d.Decl().(*ast.PTypeAlias); ok {
					return d.Context().(info.ExternalTypeInfo).SymbType(alias.Right)
				}
			}
			return inferred
		}, wellDef)
	}
	return t.typeTyping.typeSymbType
}

func (t *TypeInfoImpl) TypeSymbType(typ ast.PType) st.Type {
	return t.typeSymbTypeAttr().Apply(typ)
}

// typeSymbType is the spelling used by the ghost typing mixins.
func (t *TypeInfoImpl) typeSymbType(typ ast.PType) st.Type {
	return t.TypeSymbType(typ)
}

func (t *TypeInfoImpl) actualTypeSymbType(typ ast.PActualType) st.Type {
	switch n := typ.(type) {
	case *ast.PBoolType:
		return st.BooleanT
	case *ast.PIntType:
		return st.NewIntT(t.config.TypeBounds().Int)
	case *ast.PInt8Type:
		return st.NewIntT(t.config.TypeBounds().Int8)
	case *ast.PInt16Type:
		return st.NewIntT(t.config.TypeBounds().Int16)
	case *ast.PInt32Type:
		return st.NewIntT(t.config.TypeBounds().Int32)
	case *ast.PInt64Type:
		return st.NewIntT(t.config.TypeBounds().Int64)
	case *ast.PRune:
		return st.NewIntT(t.config.TypeBounds().Rune)
	case *ast.PUIntType:
		return st.NewIntT(t.config.TypeBounds().UInt)
	case *ast.PUInt8Type:
		return st.NewIntT(t.config.TypeBounds().UInt8)
	case *ast.PUInt16Type:
		return st.NewIntT(t.config.TypeBounds().UInt16)
	case *ast.PUInt32Type:
		return st.NewIntT(t.config.TypeBounds().UInt32)
	case *ast.PUInt64Type:
		return st.NewIntT(t.config.TypeBounds().UInt64)
	case *ast.PByte:
		return st.NewIntT(t.config.TypeBounds().Byte)
	case *ast.PUIntPtr:
		return st.NewIntT(t.config.TypeBounds().UIntPtr)
	case *ast.PFloat32:
		return st.Float32T
	case *ast.PFloat64:
		return st.Float64T
	case *ast.PStringType:
		return st.StringT
	case *ast.PArrayType:
		length, ok := t.IntConstantEval(n.Len)
		util.ViolationCondition(ok, func() string { return fmt.Sprintf("expected constant expression, but got %v", n.Len) })
		return st.NewArrayT(length, t.TypeSymbType(n.Elem))
	case *ast.PSliceType:
		return st.NewSliceT(t.TypeSymbType(n.Elem))
	case *ast.PVariadicType:
		return st.NewVariadicT(t.TypeSymbType(n.Elem))
	case *ast.PMapType:
		return st.NewMapT(t.TypeSymbType(n.Key), t.TypeSymbType(n.Elem))
	case *ast.PBiChannelType:
		return st.NewChannelT(t.TypeSymbType(n.Elem), st.Bi)
	case *ast.PSendChannelType:
		return st.NewChannelT(t.TypeSymbType(n.Elem), st.Send)
	case *ast.PRecvChannelType:
		return st.NewChannelT(t.TypeSymbType(n.Elem), st.Recv)
	case *ast.PStructType:
		return t.structSymbType(n, false)
	case *ast.PMethodReceiveName:
		return t.TypeSymbType(n.Typ)
	case *ast.PMethodReceiveActualPointer:
		return st.NewActualPointerT(t.TypeSymbType(n.Typ))
	case *ast.PFunctionType:
		args := make([]st.Type, n.Args.Len())
		for i, arg := range n.Args.Values() {
			args[i] = t.MiscType(arg)
		}
		return st.NewFunctionT(args, t.MiscType(n.Result))
	case *ast.PInterfaceType:
		return t.InterfaceSymbType(n)
	case *ast.PNamedOperand:
		return t.IdSymType(n.Id)
	case *ast.PDeref:
		// Ghost pointers have separate syntax, so *T always denotes an actual pointer.
		if resolved, ok := t.Resolve(n); ok {
			if p, ok := resolved.(*ap.PointerType); ok {
				return st.NewActualPointerT(t.TypeSymbType(p.Base))
			}
		}
		util.Violation(fmt.Sprintf("expected type, but got %v", n))
	case *ast.PDot:
		resolved, ok := t.Resolve(n)
		if ok {
			switch p := resolved.(type) {
			case *ap.NamedType:
				return p.Symb.Context().(info.ExternalTypeInfo).DeclaredSymbType(p.Symb.TypeDecl())
			case *ap.AdtClause:
				// An ADT clause has a name but is not a named type.
				return p.Symb.Context().(info.ExternalTypeInfo).AdtClauseSymbType(p.Symb.Decl)
			}
		}
		pattern := "None"
		if ok {
			pattern = fmt.Sprintf("Some(%v)", resolved)
		}
		util.Violation(fmt.Sprintf("expected type, but got %v with resolved pattern %s", n, pattern))
	default:
		util.Violation(fmt.Sprintf("unmatched actual type %v", typ))
	}
	return nil // Violation does not return.
}

// InterfaceSymbType is canonical and intentionally not guarded by well-definedness.
// Its attribute registers demanded embedded implementations once per declaration.
func (t *TypeInfoImpl) InterfaceSymbType(n *ast.PInterfaceType) *st.InterfaceT {
	return t.interfaceSymbTypeAttr().Apply(n)
}

func (t *TypeInfoImpl) interfaceSymbTypeAttr() *sourcebase.CachedAttribute[*ast.PInterfaceType, *st.InterfaceT] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.typeTyping.interfaceSymbType == nil {
		t.typeTyping.interfaceSymbType = sourcebase.AttrWithName("interfaceSymbType", func(n *ast.PInterfaceType) *st.InterfaceT {
			result := st.NewInterfaceT(n, t)
			t.AddDemandedEmbeddedInterfaceImplements(result)
			return result
		})
	}
	return t.typeTyping.interfaceSymbType
}

// structSymbType is canonical per declaration and ghostness, without a well-definedness guard.
func (t *TypeInfoImpl) structSymbType(n *ast.PStructType, isGhost bool) *st.StructT {
	return t.structSymbTypeAttr().Apply(isGhost)(n)
}

func (t *TypeInfoImpl) structSymbTypeAttr() *sourcebase.CachedParamAttribute[bool, *ast.PStructType, *st.StructT] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.typeTyping.structSymbType == nil {
		t.typeTyping.structSymbType = sourcebase.ParamAttrWithName("structSymbType", func(isGhost bool) func(*ast.PStructType) *st.StructT {
			return func(n *ast.PStructType) *st.StructT {
				var entries []st.StructClauseEntry
				for _, clause := range n.Clauses.Values() {
					// Struct ghostness is not propagated to fields; the access path does that.
					var memberGhost bool
					if g, ok := clause.(*ast.PExplicitGhostStructClause); ok {
						memberGhost = true
						clause = g.Actual
					}
					switch c := clause.(type) {
					case *ast.PFieldDecls:
						for _, f := range c.Fields.Values() {
							entries = append(entries, st.StructClauseEntry{Name: f.Id.Name, Clause: st.NewStructFieldT(t.TypeSymbType(f.Typ), memberGhost)})
						}
					case *ast.PEmbeddedDecl:
						entries = append(entries, st.StructClauseEntry{Name: c.Id.Name, Clause: st.NewStructEmbeddedT(t.MiscType(c.Typ), memberGhost)})
					default:
						util.Violation(fmt.Sprintf("unmatched struct clause %v", clause))
					}
				}
				return st.NewStructT(st.NewStructClauseListMap(entries), isGhost, n, t)
			}
		})
	}
	return t.typeTyping.structSymbType
}

// CyclicStructDef checks for an infinite-size struct. A nil name is Scala's None.
func (t *TypeInfoImpl) CyclicStructDef(n *ast.PStructType, name *ast.PIdnDef) bool {
	var isCyclic func(*ast.PStructType, map[string]struct{}, underlyingTypeCtx) bool
	follow := func(n ast.PUnqualifiedTypeName, seen map[string]struct{}, ctx underlyingTypeCtx) bool {
		if _, ok := seen[n.GetName()]; ok {
			return true
		}
		underlying, nextCtx, ok := ctx.UnderlyingTypeWithCtxP().Apply(n)()
		if !ok {
			return false
		}
		if s, ok := underlying.(*ast.PStructType); ok {
			seen[n.GetName()] = struct{}{}
			defer delete(seen, n.GetName())
			return isCyclic(s, seen, nextCtx)
		}
		return false
	}
	isCyclic = func(n *ast.PStructType, seen map[string]struct{}, ctx underlyingTypeCtx) bool {
		fieldIsCyclic := func(typ ast.PType) bool {
			switch field := typ.(type) {
			case *ast.PStructType:
				return isCyclic(field, seen, t) // Inline struct uses the original context.
			case ast.PUnqualifiedTypeName:
				return follow(field, seen, ctx)
			case *ast.PArrayType:
				if elem, ok := field.Elem.(ast.PUnqualifiedTypeName); ok {
					return follow(elem, seen, ctx)
				}
			}
			// Pointers and slices break field cycles; qualified names cannot import cyclically.
			return false
		}
		for _, f := range n.Fields().Values() {
			if fieldIsCyclic(f.Typ) {
				return true
			}
		}
		for _, e := range n.Embedded().Values() {
			// Scala examines e.typ.typ for both forms (including PEmbeddedPointer).
			var typ ast.PUnqualifiedTypeName
			switch e := e.Typ.(type) {
			case *ast.PEmbeddedName:
				typ = e.Typ
			case *ast.PEmbeddedPointer:
				typ = e.Typ
			default:
				util.Violation(fmt.Sprintf("unmatched embedded type %v", e))
			}
			if fieldIsCyclic(typ) {
				return true
			}
		}
		return false
	}
	seen := make(map[string]struct{})
	if name != nil {
		seen[name.Name] = struct{}{}
	}
	return isCyclic(n, seen, t)
}

// CyclicInterfaceDef follows unqualified embedded interfaces. Qualified names
// do not need checking because imports cannot be cyclic.
func (t *TypeInfoImpl) CyclicInterfaceDef(n *ast.PInterfaceType, name *ast.PIdnDef) bool {
	seen := make(map[string]struct{})
	if name != nil {
		seen[name.Name] = struct{}{}
	}
	var isCyclic func(*ast.PInterfaceType, underlyingTypeCtx) bool
	isCyclic = func(n *ast.PInterfaceType, ctx underlyingTypeCtx) bool {
		for _, field := range n.Embedded.Values() {
			embedded, ok := field.Typ.(ast.PUnqualifiedTypeName)
			if !ok {
				continue
			}
			name := embedded.GetName()
			if _, visited := seen[name]; visited {
				return true
			}
			if typ, nextCtx, ok := underlyingInterfaceForTypeTyping(embedded, ctx); ok {
				seen[name] = struct{}{}
				cyclic := isCyclic(typ, nextCtx)
				delete(seen, name)
				if cyclic {
					return true
				}
			}
		}
		return false
	}
	return isCyclic(n, t)
}

// ContainsRedeclarations requires an acyclic interface. Ill-formed embedded
// types are ignored here; their own type checks report the error.
func (t *TypeInfoImpl) ContainsRedeclarations(n *ast.PInterfaceType) []sourcebase.Message {
	allEmbeddedMethods := make(map[string]struct{})
	var findAllEmbeddedMethods func(*ast.PInterfaceType, underlyingTypeCtx)
	findAllEmbeddedMethods = func(n *ast.PInterfaceType, ctx underlyingTypeCtx) {
		// Go AST nodes are identity keys. Separate equal spellings can be visited
		// twice; the collected method names still form a set.
		seen := make(map[ast.PTypeName]struct{}, n.Embedded.Len())
		for _, field := range n.Embedded.Values() {
			if _, ok := seen[field.Typ]; ok {
				continue
			}
			seen[field.Typ] = struct{}{}
			if typ, nextCtx, ok := underlyingInterfaceForTypeTyping(field.Typ, ctx); ok {
				for _, sig := range typ.MethSpecs.Values() {
					allEmbeddedMethods[sig.Id.Name] = struct{}{}
				}
				findAllEmbeddedMethods(typ, nextCtx)
			}
		}
	}
	findAllEmbeddedMethods(n, t)
	out := sourcebase.NoMessages()
	for _, sig := range n.MethSpecs.Values() {
		_, redeclared := allEmbeddedMethods[sig.Id.Name]
		out = append(out, sourcebase.ErrorMessage(sig, fmt.Sprintf("interface redeclares embedded method %s", sig.Id.Name), redeclared)...)
	}
	return out
}

// The lookup is indirectly cached by UnderlyingTypeWithCtxP.
func underlyingInterfaceForTypeTyping(n ast.PTypeName, ctx underlyingTypeCtx) (*ast.PInterfaceType, underlyingTypeCtx, bool) {
	if underlying, nextCtx, ok := ctx.UnderlyingTypeWithCtxP().Apply(n)(); ok {
		if itf, ok := underlying.(*ast.PInterfaceType); ok {
			return itf, nextCtx, true
		}
	}
	return nil, nil, false
}
