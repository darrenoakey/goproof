// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/frontend/info/implementation/typing/ghost/GhostIdTyping.scala.
//
// Scala `trait GhostIdTyping { this: TypeInfoImpl => }` is a mixin on TypeInfoImpl, so the only
// faithful Go form is methods on *TypeInfoImpl in this package (integration owner ruling, board 110455).
//
// Hub members referenced below that do not yet exist as Go methods on *TypeInfoImpl are PROVISIONAL
// bindings to be provided by the hub: exprType, typeSymbType, miscType, isExpr, wellDefMisc,
// wellDefAndType, adtConstructorSet, adtMemberSet, context-typ helpers.
//
// Translation notes (behaviour preserved):
//   - Scala `case x: T` pattern matches are Go type switches over the symbol-table types.
//   - Scala `@unused id` is kept as an ignored parameter.
//   - Scala `noMessages` is sourcebase.NoMessages(); `error(n, msg, cond)` is sourcebase.ErrorMessage(n, msg, cond).
//   - Scala `violation(...)` is util.Violation(...), which panics.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
)

// wellDefGhostRegular returns the well-definedness messages of a ghost regular entity.
// Scala: private[typing] def wellDefGhostRegular(entity: GhostRegular, @unused id: PIdnNode).
func (t *TypeInfoImpl) wellDefGhostRegular(entity st.GhostRegular, _ ast.PIdnNode) []sourcebase.Message {
	switch e := entity.(type) {
	case *st.BoundVariable:
		return sourcebase.NoMessages()
	case *st.Predicate:
		return t.unsafeMessage(!t.allValidMisc(e.Args()))
	case *st.DomainFunction:
		return t.unsafeMessage(!(e.Result().Outs.Len() == 1 && t.allValidMisc(e.Args()) && t.wellDefMisc(e.Result())))
	case *st.AdtClause:
		return t.unsafeMessage(!t.allFieldsValidAdt(e.Decl.Args.Values()))
	case *st.AdtDestructor:
		return t.wellDefAndType(e.Decl().Typ)
	case *st.AdtDiscriminator:
		return sourcebase.NoMessages()
	case *st.MatchVariable:
		return t.wellDefMatchVariable(e)
	case *st.BuiltInFPredicate, *st.BuiltInMPredicate:
		return sourcebase.NoMessages()
	case *st.ClosureSpec:
		return t.unsafeMessage(!(t.allValidMisc(e.Args()) && t.miscTypeValid(e.Result())))
	default:
		util.Violation("untypeable")
		return nil
	}
}

// wellDefMatchVariable is the MatchVariable case of wellDefGhostRegular.
func (t *TypeInfoImpl) wellDefMatchVariable(e *st.MatchVariable) []sourcebase.Message {
	switch p := e.Pattern().(type) {
	case *ast.PMatchAdt:
		// Scala: unsafeMessage(!context.symbType(clause).isInstanceOf[AdtClauseT])
		_, isClause := e.Context().SymbType(p.Clause).(*st.AdtClauseT)
		return t.unsafeMessage(!isClause)
	case ast.PExpression:
		return sourcebase.NoMessages()
	default:
		return t.unsafeMessage(true)
	}
}

// unsafeMessage is Scala unsafeMessage(cond): an unsafe-validity message when cond holds.
func (t *TypeInfoImpl) unsafeMessage(cond bool) []sourcebase.Message {
	if cond {
		return sourcebase.ErrorMessage(nil, "unsafe", true)
	}
	return sourcebase.NoMessages()
}

// ghostEntityType returns the type of a ghost regular entity.
// Scala: private[typing] def ghostEntityType(entity: GhostRegular, @unused id: PIdnNode): Type.
func (t *TypeInfoImpl) ghostEntityType(entity st.GhostRegular, _ ast.PIdnNode) st.Type {
	switch e := entity.(type) {
	case *st.BoundVariable:
		return t.typeSymbType(e.Decl.Typ)
	case st.Predicate:
		return st.NewFunctionT(typesOfParams(e.Args(), e.Context()), st.AssertionT)
	case *st.DomainFunction:
		args := typesOfParams(e.Args(), e.Context())
		outs := e.Result().Outs.Values()
		if len(outs) == 0 {
			panic(rt.NewNoSuchElementException("empty.head"))
		}
		return st.NewFunctionT(args, e.Context().(idTypingContext).TypOfMisc(outs[0]))
	case *st.ClosureSpec:
		args := typesOfParams(e.Args(), e.Context())
		return st.NewFunctionT(args, e.Context().(idTypingContext).TypOfMisc(e.Result()))
	case *st.AdtClause:
		return e.Context().(interface{ AdtClauseSymbType(*ast.PAdtClause) *st.AdtClauseT }).AdtClauseSymbType(e.Decl)
	case *st.MatchVariable:
		return t.matchVariableType(e)
	case *st.BuiltInFPredicate:
		return t.TypOfBuiltInMemberTag(e.Tag())
	case *st.BuiltInMPredicate:
		return t.TypOfBuiltInMemberTag(e.Tag())
	default:
		util.Violation("untypeable")
		return nil
	}
}

// matchVariableType is the MatchVariable case of ghostEntityType.
func (t *TypeInfoImpl) matchVariableType(e *st.MatchVariable) st.Type {
	switch p := e.P.(type) {
	case *ast.PMatchAdt:
		clauseT := e.Context().(idTypingContext).SymbType(p.Clause)
		if clause, ok := clauseT.(*st.AdtClauseT); ok {
			index := rt.IndexWhere(p.Fields.Values(), func(field ast.PMatchPattern) bool { return field == e.Decl })
			return clause.TypeAt(index)
		}
		// The clause is not well-defined, so clauseT is UnknownType.
		return st.UnknownType
	case ast.PExpression:
		return e.Context().(idTypingContext).TypOfExpr(p)
	default:
		util.Violation("untypeable")
		return nil
	}
}

// allValidMisc is Scala args.forall(wellDefMisc.valid).
func (t *TypeInfoImpl) allValidMisc(args []any) bool {
	for _, a := range args {
		if !t.wellDefMiscValid(a) {
			return false
		}
	}
	return true
}

// allFieldsValidAdt is Scala decls.fields.forall { case PFieldDecl(_, typ) => wellDefAndType.valid(typ) }
// applied over every argument declaration of an ADT clause.
func (t *TypeInfoImpl) allFieldsValidAdt(args []*ast.PFieldDecls) bool {
	for _, decls := range args {
		for _, f := range decls.Fields.Values() {
			if !t.WellDefAndType().Valid(f.Typ) {
				return false
			}
		}
	}
	return true
}
