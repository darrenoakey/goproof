// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/utility/Sanitizer.scala

package silver

import (
	"strconv"

	"gobra-direct/viper/rt"
)

// SanitizerT is the object Sanitizer.
type SanitizerT struct{ _ byte }

// Sanitizer is the singleton value of object Sanitizer.
var Sanitizer = &SanitizerT{}

// fresh is the private def fresh(name: String, scope: Set[String]): String.
func (*SanitizerT) fresh(name string, scope rt.Set[string]) string {
	number := -1
	freshName := name
	for scope.Contains(freshName) {
		number += 1
		freshName = name + "$" + strconv.Itoa(number)
	}
	return freshName
}

// sanitizeContext is the local case class Context(renames, freshNames) of sanitizeBoundVariables.
type sanitizerSanitizeContext struct {
	renames    rt.Map[string, string]
	freshNames rt.Set[string]
}

// sanitizeBoundVariables renames bound variables when their identifiers already exist in the same scope,
// therefore preventing name clashes with other entities and preventing free variables to be
// 'captured', i.e., mistakenly considered bound variables. At the moment, this is not used
// since conceptually Viper does not allow name clashes and issues a "duplicate identifier"
// error in such cases. But this solution remains here as a suggestion of how rule number 1
// could be implemented if name clashes were allowed.
//
// program: The parse AST program to be sanitized.
func (s *SanitizerT) SanitizeBoundVariables(program *PProgram) *PProgram {
	scopeAt := func(node PNode) rt.Set[string] {
		return NewNameAnalyser().NamesInScope(program, rt.Some(node))
	}

	initial := sanitizerSanitizeContext{renames: rt.EmptyMap[string, string](), freshNames: rt.EmptySet[string]()}
	strategy := StrategyBuilder.RewriteNodeAndContext[PNode, sanitizerSanitizeContext](func(t rt.Tuple2[PNode, sanitizerSanitizeContext]) (rt.Tuple2[PNode, sanitizerSanitizeContext], bool) {
		n, c := t.F1, t.F2
		if forall, ok := n.(*PForall); ok {
			// Check if bound variables clash with scope
			names := rt.SetOf(rt.Map1(forall.BoundVars(), func(v *PLogicalVarDecl) string { return v.Idndef().Name() })...)
			scope := scopeAt(forall)
			intersection := scope.Intersect(names)

			// Define how clashing variables will be renamed to fresh names
			renames := c.renames
			freshNames := c.freshNames

			intersection.Foreach(func(name string) {
				freshName := s.fresh(name, scope.PlusAll(names.ToSeq()).Union(freshNames))
				renames = renames.Updated(name, freshName)
				freshNames = freshNames.Plus(freshName)
			})

			return rt.T2[PNode, sanitizerSanitizeContext](forall, sanitizerSanitizeContext{renames: renames, freshNames: freshNames}), true
		}
		if idn, ok := n.(*PIdnDef); ok {
			if fresh, ok := c.renames.Lookup(idn.Name()); ok {
				return rt.T2[PNode, sanitizerSanitizeContext](NewPIdnDef(fresh, idn.Pos()), c), true
			}
		}
		if idn, ok := n.(PIdnUse); ok {
			if fresh, ok := c.renames.Lookup(idn.Name()); ok {
				return rt.T2[PNode, sanitizerSanitizeContext](idn.Rename(fresh), c), true
			}
		}
		return rt.T2[PNode, sanitizerSanitizeContext](n, c), false
	}, initial, Traverse.TopDown())

	return rt.As[*PProgram](strategy.Execute(program))
}

// sanitizerReplaceContext is the local case class Context(scope, replacements, renaming).
type sanitizerReplaceContext struct {
	scope        rt.Set[string]
	replacements rt.Map[string, Exp]
	renaming     rt.Map[string, string]
}

// replaceFreeVariablesInExpression replaces free variables in the expression by corresponding subexpressions.
// Variables bound (by quantifiers or lets) in the expression are not replaced, and they are
// renamed if their identifiers clash with the scope or the free variables of the expression or
// the replacing subexpressions, preventing these free variables from being 'captured'.
//
// expression: The expression containing free variables to be replaced.
// replacements: A map from free variables to expressions, specifying the required substitutions.
// scope: A set of names representing the scope where the expression is located (the free
// variables of the expression and of the replacing expressions are added to it).
// E: The expression subtype.
// returns: An expression with all expected replacements, properly sanitized.
func (s *SanitizerT) ReplaceFreeVariablesInExpression[E Exp](expression E, replacements rt.Map[string, Exp], scope rt.Set[string]) E {
	// The context for the subnodes of expression: if it is a binder (a quantifier or a let), its
	// variables are renamed if they clash with the scope and hide replaced variables of the same names
	calculateContext := func(expression Exp, context sanitizerReplaceContext) sanitizerReplaceContext {
		if binder, ok := expression.(Scope); ok {
			scope := context.scope
			renaming := context.renaming

			// Check if bound variables clash with scope
			bounds := rt.EmptySet[string]()
			for _, d := range binder.ScopedDecls() {
				if v, ok := d.(*LocalVarDecl); ok {
					bounds = bounds.Plus(v.Name())
				}
			}
			intersection := scope.Intersect(bounds)
			scope = scope.PlusAll(bounds.ToSeq())

			// Plan the renaming of clashing bound variables to fresh names
			intersection.Foreach(func(name string) {
				freshName := s.fresh(name, scope)
				renaming = renaming.Updated(name, freshName)
				scope = scope.Plus(freshName)
			})

			// Bound variables hide replaced variables with the same names
			remainingReplacements := context.replacements.RemovedAll(bounds.ToSeq())

			// Enforce that a variable is never both replaced and renamed
			rt.Assert(remainingReplacements.KeySet().Intersect(renaming.KeySet()).IsEmpty(), nil)

			return sanitizerReplaceContext{scope: scope, replacements: remainingReplacements, renaming: renaming}
		}
		return context
	}

	var rewrite func(node Node, context sanitizerReplaceContext) Node
	rewrite = func(node Node, context sanitizerReplaceContext) Node {
		strategy := StrategyBuilder.RewriteNodeAndContext[Node, sanitizerReplaceContext](func(t rt.Tuple2[Node, sanitizerReplaceContext]) (rt.Tuple2[Node, sanitizerReplaceContext], bool) {
			n, c := t.F1, t.F2
			/* The variable of a let is not in scope in the expression it is bound to, so that expression is
			 * rewritten in the outer context and the body in the let's context. The strategy does not
			 * descend into lets by itself (see recurseFunc below).
			 */
			if let, ok := n.(*Let); ok {
				letContext := calculateContext(let, c)
				rewritten := NewLet(
					rt.As[*LocalVarDecl](rewrite(let.Variable(), letContext)),
					rt.As[Exp](rewrite(let.Exp(), c)),
					rt.As[Exp](rewrite(let.Body(), letContext)),
					let.Pos(), let.Info(), let.ErrT())
				return rt.T2[Node, sanitizerReplaceContext](rewritten, c), true
			}
			if quantifier, ok := n.(QuantifiedExp); ok {
				return rt.T2[Node, sanitizerReplaceContext](quantifier, calculateContext(quantifier, c)), true
			}
			// Rename bound variable in definition
			if lv, ok := n.(*LocalVarDecl); ok {
				if renamed, ok := c.renaming.Lookup(lv.Name()); ok {
					return rt.T2[Node, sanitizerReplaceContext](NewLocalVarDecl(renamed, lv.Typ(), lv.Pos(), lv.Info(), lv.ErrT()), c), true
				}
			}
			// Rename bound variable in use
			if lv, ok := n.(*LocalVar); ok {
				if renamed, ok := c.renaming.Lookup(lv.Name()); ok {
					return rt.T2[Node, sanitizerReplaceContext](NewLocalVar(renamed, lv.Typ(), lv.Pos(), lv.Info(), lv.ErrT()), c), true
				}
			}
			// Replace free variable by expression
			if lv, ok := n.(*LocalVar); ok {
				if repl, ok := c.replacements.Lookup(lv.Name()); ok {
					n2 := repl
					return rt.T2[Node, sanitizerReplaceContext](n2, calculateContext(n2, sanitizerReplaceContext{
						scope: c.scope, replacements: rt.EmptyMap[string, Exp](), renaming: rt.EmptyMap[string, string]()})), true
				}
			}
			return rt.T2[Node, sanitizerReplaceContext](n, c), false
		}, context, Traverse.TopDown()).RecurseFunc(func(n Node) ([]any, bool) {
			if _, ok := n.(*Let); ok {
				return nil, true
			}
			return nil, false
		}).Execute(node)
		return strategy
	}

	// Fresh names must also avoid the free variables of the expression and of the replacing
	// expressions, which the scope given by callers need not contain
	freeVariables := rt.EmptySet[string]()
	for _, v := range Expressions.FreeVariables(expression).ToSeq() {
		freeVariables = freeVariables.Plus(v.Name())
	}
	for _, repl := range replacements.Values() {
		for _, v := range Expressions.FreeVariables(repl).ToSeq() {
			freeVariables = freeVariables.Plus(v.Name())
		}
	}
	return rt.As[E](rewrite(expression, sanitizerReplaceContext{
		scope:        scope.PlusAll(freeVariables.ToSeq()),
		replacements: replacements,
		renaming:     rt.EmptyMap[string, string](),
	}))
}
