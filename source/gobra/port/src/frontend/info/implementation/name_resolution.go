// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/resolution/NameResolution.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Trait with self type TypeInfoImpl. Environments are base.SymbolEnvironment's
// (SymbolTable extends Environments[Entity]). Scala's `case tree.parent.pair(x, p)`
// binds the matched node to x and its unique parent to p. `chain(defenvin, defenvout)`
// is Decorators.Chain.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend"
	st "gobra-direct/frontend/info/base"
	property "gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
)

type nameResolutionAttrs struct {
	defEntity              *sourcebase.CachedAttribute[ast.PDefLikeId, st.Entity]
	unkEntity              *sourcebase.CachedAttribute[*ast.PIdnUnk, st.Entity]
	lateEnvironments       *sourcebase.CachedAttribute[*ast.PPackage, sourcebase.Environment[st.Entity]]
	scopedDefenv           *sourcebase.CachedAttribute[ast.PNode, sourcebase.Environment[st.Entity]]
	defenv                 sourcebase.Chain[sourcebase.Environment[st.Entity], ast.PNode]
	defenvOnce             bool
	dependentDefenv        *sourcebase.CachedAttribute[ast.PUnorderedScope, sourcebase.Environment[st.Entity]]
	doesAddEntryAttr       *sourcebase.CachedAttribute[ast.PDefLikeId, bool]
	definitionsForScope    *sourcebase.CachedAttribute[ast.PUnorderedScope, []ast.PDefLikeId]
	topLevelEnvironmentVal sourcebase.Environment[st.Entity]
	topLevelOnce           bool
	entity                 *sourcebase.CachedAttribute[ast.PIdnNode, st.Entity]
}

type env = sourcebase.Environment[st.Entity]

// serialize mirrors `private def serialize(id: PIdnNode): String = id.name`.
func serialize(id ast.PIdnNode) string { return id.GetName() }

// indexWhere mirrors Vector.indexWhere(_ eq id).
func indexWhereId(xs []ast.PDefLikeId, id ast.PDefLikeId) int {
	for i, x := range xs {
		if x == id {
			return i
		}
	}
	return -1
}

func indexWhereUnk[A ast.PUnkLikeId](xs []A, id *ast.PIdnUnk) int {
	for i, x := range xs {
		if ast.PNode(x) == ast.PNode(id) {
			return i
		}
	}
	return -1
}

// DefEntity mirrors `private[resolution] lazy val defEntity: PDefLikeId => Entity`.
func (t *TypeInfoImpl) DefEntity() *sourcebase.CachedAttribute[ast.PDefLikeId, st.Entity] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.nameRes.defEntity == nil {
		t.nameRes.defEntity = sourcebase.AttrWithName[ast.PDefLikeId]("defEntity", func(w ast.PDefLikeId) st.Entity {
			if wc, ok := w.(*ast.PWildcard); ok {
				return st.NewWildcard(wc, t)
			}
			id := w
			parents := t.tree.Parent().Apply(id)
			if len(parents) != 1 {
				util.Violation("Only the root has no parent, but got " + id.String())
				return nil
			}
			p := parents[0]
			isGhost := t.IsGhostDef(id)
			switch decl := p.(type) {
			case *ast.PConstSpec:
				idx := indexWhereId(decl.Left.Values(), id)
				switch property.StrictAssignMode(decl.Left.Len(), decl.Right.Len()) {
				case property.Single:
					switch idn := decl.Left.At(idx).(type) {
					case *ast.PIdnDef:
						return st.NewSingleConstant(decl, idn, decl.Right.At(idx), decl.Typ, isGhost, t)
					case *ast.PWildcard:
						return st.NewWildcard(idn, t)
					}
					return st.NewUnknownEntity()
				default:
					return st.NewUnknownEntity()
				}
			case *ast.PVarDecl:
				if t.IsGlobalVarDeclaration(decl) {
					idx := indexWhereId(decl.Left.Values(), id)
					switch property.StrictAssignMode(decl.Left.Len(), decl.Right.Len()) {
					case property.Single:
						return st.NewGlobalVariable(decl, idx, ast.NewSourceAstSome(decl.Right.At(idx)), decl.Typ, isGhost, decl.Addressable.At(idx), true, t)
					case property.Multi:
						return st.NewGlobalVariable(decl, idx, vectorHeadAstOption(decl.Right.Values()), decl.Typ, isGhost, decl.Addressable.At(idx), false, t)
					default:
						if decl.Right.Len() == 0 {
							return st.NewGlobalVariable(decl, idx, ast.NewSourceAstNone[ast.PExpression](), decl.Typ, isGhost, decl.Addressable.At(idx), true, t)
						}
						return st.NewUnknownEntity()
					}
				}
				idx := indexWhereId(decl.Left.Values(), id)
				switch property.StrictAssignMode(decl.Left.Len(), decl.Right.Len()) {
				case property.Single:
					return st.NewSingleLocalVariable(ast.NewSourceAstSome(decl.Right.At(idx)), decl.Typ, decl, isGhost, decl.Addressable.At(idx), t)
				case property.Multi:
					return st.NewMultiLocalVariable(idx, decl.Right.At(0), isGhost, decl.Addressable.At(idx), t)
				default:
					if decl.Right.Len() == 0 {
						return st.NewSingleLocalVariable(ast.NewSourceAstNone[ast.PExpression](), decl.Typ, decl, isGhost, decl.Addressable.At(idx), t)
					}
					return st.NewUnknownEntity()
				}
			case *ast.PAssignSuchThat:
				// Variables declared by `var x T :| P` are always ghost, non-addressable,
				// and their type is given explicitly by the annotation.
				return st.NewSingleLocalVariable(ast.NewSourceAstNone[ast.PExpression](), ast.NewSourceAstSome(decl.Typ), decl, true, false, t)
			case *ast.PTypeDef:
				return st.NewNamedType(decl, isGhost, t)
			case *ast.PTypeAlias:
				return st.NewTypeAlias(decl, isGhost, t)
			case *ast.PFunctionDecl:
				return st.NewFunction(decl, isGhost, t)
			case *ast.PMethodDecl:
				return st.NewMethodImpl(decl, isGhost, t)
			case *ast.PMethodSig:
				if gp := t.tree.Parent().Apply(decl); len(gp) == 1 {
					if tdef, ok := gp[0].(*ast.PInterfaceType); ok {
						// A method specification carries its own ghost flag.
						return st.NewMethodSpec(decl, tdef, decl.IsGhost, t)
					}
				}
			case *ast.PFieldDecl:
				if gp := t.tree.Parent().Apply(decl); len(gp) == 1 {
					if _, isDecls := gp[0].(*ast.PFieldDecls); isDecls {
						if gpp := t.tree.Parent().Apply(gp[0]); len(gpp) == 1 {
							if _, isGhostClause := gpp[0].(*ast.PExplicitGhostStructClause); isGhostClause {
								return st.NewField(decl, true, t)
							}
						}
					}
				}
				return st.NewField(decl, false, t)
			case *ast.PEmbeddedDecl:
				if gp := t.tree.Parent().Apply(decl); len(gp) == 1 {
					if _, isGhostClause := gp[0].(*ast.PExplicitGhostStructClause); isGhostClause {
						return st.NewEmbbed(decl, true, t)
					}
				}
				return st.NewEmbbed(decl, false, t)
			case *ast.PNamedParameter:
				if gp := t.tree.Parent().Apply(decl); len(gp) == 1 {
					if _, isResult := gp[0].(*ast.PResult); isResult {
						return st.NewOutParameter(decl, isGhost, t.CanParameterBeUsedAsShared(decl), t)
					}
				}
				return st.NewInParameter(decl, isGhost, t.CanParameterBeUsedAsShared(decl), t)
			case *ast.PNamedReceiver:
				return st.NewReceiverParameter(decl, isGhost, t.CanReceiverBeUsedAsShared(decl), t)
			case *ast.PTypeSwitchStmt:
				// TODO: check if type switch variables are addressable in Go
				return st.NewTypeSwitchVariable(decl, isGhost, false, t)
			case ast.PImport:
				return st.NewImport(decl, t)
			case *ast.PFunctionLit:
				return st.NewClosure(decl, isGhost, t)
			case *ast.PBoundVariable:
				return st.NewBoundVariable(decl, t)
			case *ast.PFPredicateDecl:
				return st.NewFPredicate(decl, t)
			case *ast.PClosureSpecDecl:
				return st.NewClosureSpec(decl, t)
			case *ast.PMPredicateDecl:
				return st.NewMPredicateImpl(decl, t)
			case *ast.PMPredicateSig:
				if gp := t.tree.Parent().Apply(decl); len(gp) == 1 {
					if tdef, ok := gp[0].(*ast.PInterfaceType); ok {
						return st.NewMPredicateSpec(decl, tdef, t)
					}
				}
			case *ast.PDomainFunction:
				if gp := t.tree.Parent().Apply(decl); len(gp) == 1 {
					if domain, ok := gp[0].(*ast.PDomainType); ok {
						return st.NewDomainFunction(decl, domain, t)
					}
				}
			case *ast.PAdtClause:
				if gp := t.tree.Parent().Apply(decl); len(gp) == 1 {
					if gpp := t.tree.Parent().Apply(gp[0]); len(gpp) == 1 {
						if typeDecl, ok := gpp[0].(*ast.PTypeDef); ok {
							return st.NewAdtClause(decl, typeDecl, t)
						}
					}
				}
			case *ast.PMatchBindVar:
				if gp := t.tree.Parent().Apply(decl); len(gp) == 1 {
					switch c := gp[0].(type) {
					case *ast.PMatchStmtCase:
						if gpp := t.tree.Parent().Apply(c); len(gpp) == 1 {
							if ms, ok := gpp[0].(*ast.PMatchStatement); ok {
								return st.NewMatchVariable(decl, ms.Exp, t)
							}
						}
					case *ast.PMatchExpCase:
						if gpp := t.tree.Parent().Apply(c); len(gpp) == 1 {
							if me, ok := gpp[0].(*ast.PMatchExp); ok {
								return st.NewMatchVariable(decl, me.Exp, t)
							}
						}
					case *ast.PMatchAdt:
						return st.NewMatchVariable(decl, c, t)
					}
				}
			}
			util.Violation("This case should be unreachable, but got " + p.String())
			return nil
		})
	}
	return t.nameRes.defEntity
}

// UnkEntity mirrors `private lazy val unkEntity: PIdnUnk => Entity`.
func (t *TypeInfoImpl) UnkEntity() *sourcebase.CachedAttribute[*ast.PIdnUnk, st.Entity] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.nameRes.unkEntity == nil {
		t.nameRes.unkEntity = sourcebase.AttrWithName[*ast.PIdnUnk]("unkEntity", func(id *ast.PIdnUnk) st.Entity {
			parents := t.tree.Parent().Apply(id)
			if len(parents) != 1 {
				util.Violation("PIdnUnk always has a parent")
			}
			p := parents[0]
			isGhost := t.IsGhostDef(id)
			switch decl := p.(type) {
			case *ast.PShortVarDecl:
				idx := indexWhereUnk(decl.Left.Values(), id)
				switch property.StrictAssignMode(decl.Left.Len(), decl.Right.Len()) {
				case property.Single:
					return st.NewSingleLocalVariable(ast.NewSourceAstSome(decl.Right.At(idx)), ast.NewSourceAstNone[ast.PType](), decl, isGhost, decl.Addressable.At(idx), t)
				case property.Multi:
					return st.NewMultiLocalVariable(idx, decl.Right.At(0), isGhost, decl.Addressable.At(idx), t)
				default:
					return st.NewUnknownEntity()
				}
			case *ast.PShortForRange:
				idx := indexWhereUnk(decl.Shorts.Values(), id)
				return st.NewRangeVariable(idx, decl.Range, isGhost, decl.Addressable.At(idx), t)
			case *ast.PSelectShortRecv:
				idx := indexWhereUnk(decl.Shorts.Values(), id)
				l := decl.Shorts.Len()
				// TODO: check if selection variables are addressable in Go
				switch property.StrictAssignMode(l, 1) {
				case property.Single:
					return st.NewSingleLocalVariable(ast.NewSourceAstSome(decl.Recv), ast.NewSourceAstNone[ast.PType](), decl, isGhost, false, t)
				case property.Multi:
					return st.NewMultiLocalVariable(idx, decl.Recv, isGhost, false, t)
				default:
					return st.NewUnknownEntity()
				}
			case *ast.PRange:
				return st.NewRangeEnumerateVariable(decl, isGhost, t)
			}
			util.Violation("unexpected parent of unknown id")
			return nil
		})
	}
	return t.nameRes.unkEntity
}

// IsGhostDef mirrors `private[resolution] lazy val isGhostDef = n => isEnclosingGhost(n)`.
func (t *TypeInfoImpl) IsGhostDef(n ast.PNode) bool { return t.IsEnclosingGhost().Apply(n) }

// --- environments ---

// Defenv mirrors `lazy val defenv: PNode => Environment = chain(defenvin, defenvout)`. The package-level
// constructor is used because Go has no type parameters on methods.
func (t *TypeInfoImpl) Defenv() sourcebase.Chain[env, ast.PNode] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if !t.nameRes.defenvOnce {
		t.nameRes.defenv = sourcebase.NewChain[ast.PNode, env](t.Decorators(), t.defenvin, t.defenvout)
		t.nameRes.defenvOnce = true
	}
	return t.nameRes.defenv
}

// initialEnv mirrors `private def initialEnv(n: PPackage): Vector[(String, Entity)]`.
func (t *TypeInfoImpl) initialEnv(n *ast.PPackage) []struct {
	Name   string
	Entity st.Entity
} {
	var out []struct {
		Name   string
		Entity st.Entity
	}
	for _, m := range st.BuiltInMembers() {
		var e st.Entity
		switch tag := m.(type) {
		case st.BuiltInFunctionTag:
			e = st.NewBuiltInFunction(tag, n, t)
		case st.BuiltInMethodTag:
			continue
		case st.BuiltInFPredicateTag:
			e = st.NewBuiltInFPredicate(tag, n, t)
		case st.BuiltInMPredicateTag:
			e = st.NewBuiltInMPredicate(tag, n, t)
		case st.BuiltInTypeTag:
			e = st.NewBuiltInType(tag, n, t)
		default:
			continue
		}
		out = append(out, struct {
			Name   string
			Entity st.Entity
		}{m.Identifier(), e})
	}
	return out
}

// defenvin mirrors `private def defenvin(in)`.
func (t *TypeInfoImpl) defenvin(in func(ast.PNode) env) sourcebase.PartialFunc[ast.PNode, env] {
	return func(n ast.PNode) (env, bool) {
		switch scope := n.(type) {
		case *ast.PPackage:
			bindings := t.initialEnv(scope)
			return t.addUnorderedDefToEnv(st.SymbolEnvironment.Rootenv(bindings...), scope), true
		case ast.PUnorderedScope:
			return t.addUnorderedDefToEnv(st.SymbolEnvironment.Enter(in(n)), n.(ast.PUnorderedScope)), true
		case ast.PScope:
			if !t.scopeSpecialCaseWithNoNewScope(n) {
				return st.SymbolEnvironment.Enter(in(n)), true
			}
		}
		return nil, false
	}
}

// scopeSpecialCaseWithNoNewScope mirrors `private def scopeSpecialCaseWithNoNewScope(s: PScope)`.
func (t *TypeInfoImpl) scopeSpecialCaseWithNoNewScope(s ast.PNode) bool {
	p := t.tree.Parent().Apply(s)
	if len(p) != 1 {
		return false
	}
	if _, isBlock := s.(*ast.PBlock); !isBlock {
		return false
	}
	switch p[0].(type) {
	case *ast.PMethodDecl, *ast.PFunctionDecl:
		return true
	}
	return false
}

// defenvout mirrors `private def defenvout(out)`.
func (t *TypeInfoImpl) defenvout(out func(ast.PNode) env) sourcebase.PartialFunc[ast.PNode, env] {
	return func(n ast.PNode) (env, bool) {
		switch id := n.(type) {
		case *ast.PIdnDef:
			if t.DoesAddEntry().Apply(id) && !t.isUnorderedDef(id) {
				return st.SymbolEnvironment.DefineIfNew(out(n), serialize(id),
					func() st.Entity { return st.NewMultipleEntity() },
					func() st.Entity { return t.DefEntity().Apply(id) }), true
			}
		case *ast.PIdnUnk:
			if !st.SymbolEnvironment.IsDefinedInScope(out(n), serialize(id)) {
				return st.SymbolEnvironment.Define(out(n), serialize(id), t.UnkEntity().Apply(id)), true
			}
		}
		if scope, ok := n.(ast.PScope); ok && !t.scopeSpecialCaseWithNoNewScope(scope) {
			return st.SymbolEnvironment.Leave(out(n)), true
		}
		return nil, false
	}
}

// addUnorderedDefToEnv mirrors `private def addUnorderedDefToEnv(env)(n)`.
func (t *TypeInfoImpl) addUnorderedDefToEnv(e env, n ast.PUnorderedScope) env {
	var ids []ast.PDefLikeId
	for _, d := range t.DefinitionsForScope().Apply(n) {
		if t.DoesAddEntry().Apply(d) {
			ids = append(ids, d)
		}
	}
	return t.addToEnv(e, ids)
}

// DependentDefenv mirrors `private lazy val dependentDefenv`.
func (t *TypeInfoImpl) DependentDefenv() *sourcebase.CachedAttribute[ast.PUnorderedScope, env] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.nameRes.dependentDefenv == nil {
		t.nameRes.dependentDefenv = sourcebase.AttrWithName[ast.PUnorderedScope]("dependentDefenv", func(n ast.PUnorderedScope) env {
			root := st.SymbolEnvironment.Rootenv()
			var ids []ast.PDefLikeId
			for _, d := range t.DefinitionsForScope().Apply(n) {
				if !t.DoesAddEntry().Apply(d) {
					ids = append(ids, d)
				}
			}
			return t.addToEnv(root, ids)
		})
	}
	return t.nameRes.dependentDefenv
}

// addToEnv mirrors `private def addToEnv(env)(identifiers)`.
func (t *TypeInfoImpl) addToEnv(e env, identifiers []ast.PDefLikeId) env {
	for _, id := range identifiers {
		e = st.SymbolEnvironment.DefineIfNew(e, serialize(id),
			func() st.Entity { return st.NewMultipleEntity() },
			func() st.Entity { return t.DefEntity().Apply(id) })
	}
	return e
}

// isUnorderedDef mirrors `private def isUnorderedDef(id)`.
func (t *TypeInfoImpl) isUnorderedDef(id ast.PDefLikeId) bool {
	if parents := t.tree.Parent().Apply(id); len(parents) == 1 {
		if grandparents := t.tree.Parent().Apply(parents[0]); len(grandparents) == 1 {
			_, ok := t.EnclosingScope().Apply(grandparents[0]).(ast.PUnorderedScope)
			return ok
		}
	}
	util.Violation("Only the root has no parent, but got " + id.String())
	return false
}

// DoesAddEntry mirrors `private lazy val doesAddEntry: PDefLikeId => Boolean`.
func (t *TypeInfoImpl) DoesAddEntry() *sourcebase.CachedAttribute[ast.PDefLikeId, bool] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.nameRes.doesAddEntryAttr == nil {
		t.nameRes.doesAddEntryAttr = sourcebase.AttrWithName[ast.PDefLikeId]("doesAddEntry", func(id ast.PDefLikeId) bool {
			if parents := t.tree.Parent().Apply(id); len(parents) == 1 {
				if _, isDep := parents[0].(ast.PDependentDef); isDep {
					return false
				}
			}
			return true
		})
	}
	return t.nameRes.doesAddEntryAttr
}

// DefinitionsForScope mirrors `private lazy val definitionsForScope: PUnorderedScope => Vector[PIdnDef]`.
func (t *TypeInfoImpl) DefinitionsForScope() *sourcebase.CachedAttribute[ast.PUnorderedScope, []ast.PDefLikeId] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.nameRes.definitionsForScope == nil {
		t.nameRes.definitionsForScope = sourcebase.AttrWithName[ast.PUnorderedScope]("definitionsForScope", func(n ast.PUnorderedScope) []ast.PDefLikeId {
			switch s := n.(type) {
			case *ast.PPackage:
				var out []ast.PDefLikeId
				for _, d := range s.Declarations().Values() {
					out = append(out, packageLevelDefinitions(d)...)
				}
				return out
			case *ast.PProgram:
				var out []ast.PDefLikeId
				for _, imp := range s.Imports.Values() {
					if q, ok := imp.(*ast.PExplicitQualifiedImport); ok {
						if id, ok := q.Qualifier.(*ast.PIdnDef); ok {
							out = append(out, id)
						}
					}
				}
				return out
			case *ast.PPreamble:
				util.Violation("unexpected preamble " + ast.PNode(s).String())
			case *ast.PInterfaceType:
				var out []ast.PDefLikeId
				for _, m := range s.MethSpecs.Values() {
					out = append(out, m.Id)
				}
				for _, p := range s.PredSpecs.Values() {
					out = append(out, p.Id)
				}
				return out
			}
			return []ast.PDefLikeId{}
		})
	}
	return t.nameRes.definitionsForScope
}

// packageLevelDefinitions mirrors `private def packageLevelDefinitions(m: PMember)`.
func packageLevelDefinitions(m ast.PMember) []ast.PDefLikeId {
	/* Returns identifier definitions with a package scope occurring in a type. */
	leakingIdentifier := func(ast.PType) []ast.PDefLikeId { return []ast.PDefLikeId{} }
	var out []ast.PDefLikeId
	switch a := m.(type) {
	case *ast.PConstDecl:
		for _, spec := range a.Specs.Values() {
			for _, l := range spec.Left.Values() {
				if x, ok := l.(*ast.PIdnDef); ok {
					out = append(out, x)
				}
			}
		}
	case *ast.PVarDecl:
		for _, l := range a.Left.Values() {
			if x, ok := l.(*ast.PIdnDef); ok {
				out = append(out, x)
			}
		}
	case *ast.PFunctionDecl:
		out = append(out, a.Id)
	case *ast.PTypeDef:
		out = append(out, a.Left)
		out = append(out, leakingIdentifier(a.Right)...)
	case *ast.PTypeAlias:
		out = append(out, a.Left)
		out = append(out, leakingIdentifier(a.Right)...)
	case *ast.PMethodDecl:
		out = append(out, a.Id)
	case *ast.PExplicitGhostMember:
		out = append(out, packageLevelDefinitions(a.Actual)...)
	case *ast.PMPredicateDecl:
		out = append(out, a.Id)
	case *ast.PFPredicateDecl:
		out = append(out, a.Id)
	case *ast.PClosureSpecDecl:
		out = append(out, a.Id)
	}
	return out
}

// latePackageLevelDefinitions mirrors `private def latePackageLevelDefinitions(m: PMember)`.
func latePackageLevelDefinitions(m ast.PMember) []ast.PDefLikeId {
	/* Returns identifier definitions with a package scope occurring in a type. */
	leakingIdentifier := func(t ast.PType) []ast.PDefLikeId {
		switch tt := t.(type) {
		case *ast.PDomainType:
			var out []ast.PDefLikeId // domain functions
			for _, f := range tt.Funcs.Values() {
				out = append(out, f.Id)
			}
			return out
		case *ast.PAdtType:
			var out []ast.PDefLikeId // adt constructors
			for _, c := range tt.Clauses.Values() {
				out = append(out, c.Id)
			}
			return out
		}
		return []ast.PDefLikeId{}
	}
	switch a := m.(type) {
	case ast.PTypeDecl:
		return leakingIdentifier(a.GetRight())
	case *ast.PExplicitGhostMember:
		return latePackageLevelDefinitions(a.Actual)
	}
	return []ast.PDefLikeId{}
}

// LateEnvironments mirrors `lazy val lateEnvironments: PPackage => Environment`.
func (t *TypeInfoImpl) LateEnvironments() *sourcebase.CachedAttribute[*ast.PPackage, env] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.nameRes.lateEnvironments == nil {
		t.nameRes.lateEnvironments = sourcebase.AttrWithName[*ast.PPackage]("lateEnvironments", func(p *ast.PPackage) env {
			var definitions []ast.PDefLikeId
			for _, d := range p.Declarations().Values() {
				definitions = append(definitions, latePackageLevelDefinitions(d)...)
			}
			entities := make([]struct {
				Name   string
				Entity st.Entity
			}, 0, len(definitions))
			for _, d := range definitions {
				entities = append(entities, struct {
					Name   string
					Entity st.Entity
				}{serialize(d), t.DefEntity().Apply(d)})
			}
			return st.SymbolEnvironment.Rootenv(entities...)
		})
	}
	return t.nameRes.lateEnvironments
}

// IsDefinedAt mirrors `def isDefinedAt(id, n) = isDefinedInScope(sequentialDefenv.in(n), serialize(id))`.
func (t *TypeInfoImpl) IsDefinedAt(id ast.PIdnNode, n ast.PNode) bool {
	return st.SymbolEnvironment.IsDefinedInScope(t.Defenv().In(n), serialize(id))
}

// ScopedDefenv mirrors `lazy val scopedDefenv: PNode => Environment`.
func (t *TypeInfoImpl) ScopedDefenv() *sourcebase.CachedAttribute[ast.PNode, env] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.nameRes.scopedDefenv == nil {
		var attr *sourcebase.CachedAttribute[ast.PNode, env]
		attr = sourcebase.AttrWithName[ast.PNode]("scopedDefenv", func(n ast.PNode) env {
			// `tree.lastChild.pair(_: PScope, c)` matches the scope itself,
			// with exactly one last child. Chain.apply returns that child's out.
			if _, isScope := n.(ast.PScope); isScope {
				if last := t.tree.LastChild().Apply(n); len(last) == 1 {
					return t.Defenv().Apply(last[0])
				}
			}
			if parents := t.tree.Parent().Apply(n); len(parents) == 1 {
				return attr.Apply(parents[0])
			}
			util.Violation("Only the root has no parent, but got " + n.String())
			return nil
		})
		t.nameRes.scopedDefenv = attr
	}
	return t.nameRes.scopedDefenv
}

// TopLevelEnvironment mirrors `lazy val topLevelEnvironment = base ++ late`.
func (t *TypeInfoImpl) TopLevelEnvironment() env {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if !t.nameRes.topLevelOnce {
		thisPkg := t.tree.OriginalRoot().(*ast.PPackage)
		base := t.ScopedDefenv().Apply(thisPkg)
		late := t.LateEnvironments().Apply(thisPkg)
		t.nameRes.topLevelEnvironmentVal = append(append(env{}, base...), late...)
		t.nameRes.topLevelOnce = true
	}
	return t.nameRes.topLevelEnvironmentVal
}

// Entity mirrors `lazy val entity: PIdnNode => Entity`.
func (t *TypeInfoImpl) Entity() *sourcebase.CachedAttribute[ast.PIdnNode, st.Entity] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.nameRes.entity == nil {
		t.nameRes.entity = sourcebase.AttrWithName[ast.PIdnNode]("entity", func(n ast.PIdnNode) st.Entity {
			if w, ok := n.(*ast.PWildcard); ok {
				return st.NewWildcard(w, t)
			}
			// tree.parent's extractor matches exactly one parent.
			parent := func(node ast.PNode) ast.PNode {
				ps := t.tree.Parent().Apply(node)
				if len(ps) == 1 {
					return ps[0]
				}
				return nil
			}
			unknown := func() st.Entity { return st.NewUnknownEntity() }
			p := parent(n)
			if id, ok := n.(*ast.PIdnUse); ok {
				if dot, ok := p.(*ast.PDot); ok {
					if e, _, found := t.TryDotLookup(dot.Base, id); found {
						return e
					}
					return unknown()
				}
			}
			if id, ok := n.(*ast.PIdnDef); ok {
				if _, dependent := p.(ast.PDependentDef); dependent {
					return t.DefEntity().Apply(id)
				}
			}
			if id, ok := n.(*ast.PIdnUse); ok {
				switch p := p.(type) {
				case *ast.PMethodImplementationProof:
					if proof, ok := parent(p).(*ast.PImplementationProof); ok {
						if e, _, found := t.TryMethodLikeLookupPType(proof.SuperT, id); found {
							return e
						}
						return unknown()
					}
				case *ast.PImplementationProofPredicateAlias:
					if proof, ok := parent(p).(*ast.PImplementationProof); ok && p.Left != nil && p.Left.Name == id.Name {
						if e, _, found := t.TryMethodLikeLookupPType(proof.SuperT, id); found {
							return e
						}
						return unknown()
					}
				case *ast.PIdentifierKey:
					// Preserve the exact nested tree.parent pattern, not an ancestor search.
					switch owner := parent(p).(type) {
					case *ast.PLiteralValue:
						switch typ := t.UnderlyingType().Apply(t.ExpectedMiscType(owner)).(type) {
						case *st.StructT:
							if e, _, found := t.TryFieldLookup(typ, id); found {
								return e
							}
							return unknown()
						case *st.AdtT:
							if e, _, found := t.TryAdtMemberLookup(typ, id); found {
								return e
							}
							return unknown()
						default:
							return t.symbTableLookup(n)
						}
					case *ast.PClosureSpecInstance:
						if target, found := t.lookupClosureSpecTarget(owner.Func); found {
							if e, found := t.lookupParamForClosureSpec(id, target); found {
								if in, ok := e.(*st.InParameter); ok {
									return in
								}
							}
						}
						return unknown()
					}
				}
				// The enclosing implementation proof is the final special case.
				if _, found := t.TryEnclosingClosureImplementationProof().Apply(id)(); found {
					proof, found := t.TryEnclosingClosureImplementationProof().Apply(id)()
					if !found {
						panic(rt.NewNoSuchElementException("None.get"))
					}
					if target, found := t.lookupClosureSpecTarget(proof.Impl.Spec.Func); found {
						if e, found := t.lookupParamForClosureSpec(id, target); found {
							switch e := e.(type) {
							case *st.InParameter:
								return e
							case *st.OutParameter:
								return e
							}
						}
					}
				}
			}
			return t.symbTableLookup(n)
		})
	}
	return t.nameRes.entity
}

// symbTableLookup mirrors `private def symbTableLookup(n)`.
func (t *TypeInfoImpl) symbTableLookup(n ast.PIdnNode) st.Entity {
	type level = func(ast.PIdnNode) (st.Entity, bool)
	level0 := func(n ast.PIdnNode) (st.Entity, bool) {
		e, ok := t.TryLookup(t.Defenv().Apply(n), serialize(n))
		return e, ok
	}
	level1 := func(n ast.PIdnNode) (st.Entity, bool) {
		if use, ok := n.(*ast.PIdnUse); ok {
			e := t.TryUnqualifiedPackageLookupAttr().Apply(use)
			if _, isUnknown := e.(*st.UnknownEntity); isUnknown {
				return nil, false
			}
			return e, e != nil
		}
		return nil, false
	}
	level2 := func(n ast.PIdnNode) (st.Entity, bool) {
		scope, ok := t.TryEnclosingUnorderedScope().Apply(n)()
		if !ok {
			return nil, false
		}
		dependentEnv := t.DependentDefenv().Apply(scope)
		res, resOk := t.TryLookup(dependentEnv, serialize(n))
		if int, isInt := scope.(*ast.PInterfaceType); !resOk && isInt {
			// lookup in the embeddedFields; an IllegalStateException (cycle because of unknown
			// interface members) yields None
			return func() (e st.Entity, ok bool) {
				defer func() {
					if r := recover(); r != nil {
						if _, isIllegalState := r.(*rt.IllegalStateException); !isIllegalState {
							panic(r)
						}
						e, ok = nil, false
					}
				}()
				return t.MemberSet(t.InterfaceSymbType(int)).Lookup(serialize(n))
			}()
		}
		return res, resOk
	}
	level3 := func(n ast.PIdnNode) (st.Entity, bool) {
		if p, ok := t.TryEnclosingPackage().Apply(n)(); ok {
			return t.TryLookup(t.LateEnvironments().Apply(p), serialize(n))
		}
		return nil, false
	}
	for _, l := range []level{level0, level1, level2, level3} {
		if e, ok := l(n); ok {
			return e
		}
	}
	return st.NewUnknownEntity()
}

// TryLookupAt mirrors `def tryLookupAt(id, n) = tryLookup(sequentialDefenv.in(n), serialize(id))`.
func (t *TypeInfoImpl) TryLookupAt(id ast.PIdnNode, n ast.PNode) (st.Entity, bool) {
	return t.TryLookup(t.Defenv().In(n), serialize(id))
}

// TryLookup mirrors `def tryLookup(env, i)`: UnknownEntity -> None.
func (t *TypeInfoImpl) TryLookup(e env, i string) (st.Entity, bool) {
	r := st.SymbolEnvironment.Lookup(e, i, func() st.Entity { return st.NewUnknownEntity() }, false)
	if _, isUnknown := r.(*st.UnknownEntity); isUnknown {
		return nil, false
	}
	return r, true
}

// lookupParamForClosureSpec mirrors the input-before-output lookup with
// permissive ghostness and the target's owning context.
func (t *TypeInfoImpl) lookupParamForClosureSpec(id *ast.PIdnUse, target st.ClosureSpecTarget) (st.ActualVariable, bool) {
	namedParams := func(params []ast.PParameter) []*ast.PNamedParameter {
		var named []*ast.PNamedParameter
		for _, param := range params {
			switch p := param.(type) {
			case *ast.PNamedParameter:
				named = append(named, p)
			case *ast.PExplicitGhostParameter:
				if actual, ok := p.Actual.(*ast.PNamedParameter); ok {
					named = append(named, actual)
				}
			}
		}
		return named
	}
	for _, p := range namedParams(target.Args()) {
		if p.Id.Name == id.Name {
			return st.NewInParameter(p, false, false, target.Context()), true
		}
	}
	for _, p := range namedParams(target.Result().Outs.Values()) {
		if p.Id.Name == id.Name {
			return st.NewOutParameter(p, true, false, target.Context()), true
		}
	}
	return nil, false
}

// lookupClosureSpecTarget deliberately uses the symbol table rather than entity
// or Resolve, so looking up proof parameters does not recurse through entity.
func (t *TypeInfoImpl) lookupClosureSpecTarget(name ast.PNameOrDot) (st.ClosureSpecTarget, bool) {
	switch name := name.(type) {
	case *ast.PNamedOperand:
		switch e := t.symbTableLookup(name.Id).(type) {
		case *st.ClosureSpec:
			return e, true
		case *st.Closure:
			return e, true
		}
	case *ast.PDot:
		if base, ok := name.Base.(*ast.PNamedOperand); ok {
			if pkg, ok := t.symbTableLookup(base.Id).(*st.Import); ok {
				if e, _, found := t.TryPackageLookup(frontend.RegularImport{ImportPath: pkg.Decl.ImportPath()}, name.Id); found {
					if spec, ok := e.(*st.ClosureSpec); ok {
						return spec, true
					}
				}
			}
		}
	}
	return nil, false
}

// vectorHeadAstOption is the source Vector.headOption used by
// NameResolution's multi-assignment case. The nonempty branch creates
// a fresh ordinary Some, while the empty branch returns None.
func vectorHeadAstOption[V any](values []V) ast.SourceAstOption[V] {
	if len(values) == 0 {
		return ast.NewSourceAstNone[V]()
	}
	return ast.NewSourceAstSome(values[0])
}
