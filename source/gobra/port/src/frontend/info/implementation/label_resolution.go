// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/resolution/LabelResolution.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Trait with self type TypeInfoImpl; members are methods on *TypeInfoImpl. Environments are
// base.SymbolEnvironment (SymbolTable extends Environments[Entity]); Scala's `==>`
// partial functions are sourcebase.PartialFunc.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

type labelAttrs struct {
	defLabel    *sourcebase.CachedAttribute[ast.PDefLikeLabel, st.Entity]
	labelDefEnv *sourcebase.CachedAttribute[ast.PNode, sourcebase.Environment[st.Entity]]
	label       *sourcebase.CachedAttribute[ast.PLabelNode, st.Entity]
}

// serialize mirrors `private def serialize(id: PLabelNode) = id.name`.
func serializeLabel(id ast.PLabelNode) string { return id.GetName() }

// DefLabel mirrors `private[resolution] lazy val defLabel: PDefLikeLabel => Entity = attr { case id @ tree.parent(p) => ... }`.
func (t *TypeInfoImpl) DefLabel() *sourcebase.CachedAttribute[ast.PDefLikeLabel, st.Entity] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.label.defLabel == nil {
		t.label.defLabel = sourcebase.AttrWithName[ast.PDefLikeLabel]("defLabel", func(id ast.PDefLikeLabel) st.Entity {
			parents := t.tree.Parent().Apply(id)
			if len(parents) == 0 {
				util.Violation("unmatched: defLabel expects the label definition to have a parent")
			}
			p := parents[0]
			isGhost := t.IsGhostDef(id)
			if decl, ok := p.(*ast.PLabeledStmt); ok {
				return st.NewLabel(decl, isGhost)
			}
			util.Violation("unexpected parent of label")
			return nil
		})
	}
	return t.label.defLabel
}

// LabelDefEnv mirrors `private lazy val labelDefEnv: PLabelNode => Environment`.
// Labels have their own namespace. The scope of a label is the body of the function in
// which it is declared, excluding the body of nested functions. [Go language specification]
func (t *TypeInfoImpl) LabelDefEnv() *sourcebase.CachedAttribute[ast.PNode, sourcebase.Environment[st.Entity]] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.label.labelDefEnv == nil {
		// sequentialLabelDefEnv = chain(defenvin, defenvout)
		// defenvin(in): case _: PMethodDecl | _: PFunctionDecl | _: PFunctionLit => rootenv()
		// defenvout(out): case id: PLabelDef => defineIfNew(out(id), serialize(id), MultipleEntity(), defLabel(id))
		// `chain(defenvin, defenvout)`; the package-level constructor is used because Go
		// has no type parameters on methods.
		sequentialLabelDefEnv := sourcebase.NewChain[ast.PNode, sourcebase.Environment[st.Entity]](t.Decorators(),
			func(in func(ast.PNode) sourcebase.Environment[st.Entity]) sourcebase.PartialFunc[ast.PNode, sourcebase.Environment[st.Entity]] {
				return func(n ast.PNode) (sourcebase.Environment[st.Entity], bool) {
					switch n.(type) {
					case *ast.PMethodDecl, *ast.PFunctionDecl, *ast.PFunctionLit:
						return st.SymbolEnvironment.Rootenv(), true
					}
					return nil, false
				}
			},
			func(out func(ast.PNode) sourcebase.Environment[st.Entity]) sourcebase.PartialFunc[ast.PNode, sourcebase.Environment[st.Entity]] {
				return func(n ast.PNode) (sourcebase.Environment[st.Entity], bool) {
					if id, ok := n.(*ast.PLabelDef); ok {
						return st.SymbolEnvironment.DefineIfNew(out(n), serializeLabel(id),
							func() st.Entity { return st.NewMultipleEntity() },
							func() st.Entity { return t.DefLabel().Apply(id) }), true
					}
					return nil, false
				}
			})
		t.label.labelDefEnv = sourcebase.Down[ast.PNode, sourcebase.Environment[st.Entity]](t.Decorators(),
			func(ast.PNode) sourcebase.Environment[st.Entity] {
				util.Violation("Label does not root in a method or function")
				return nil
			},
			func(m ast.PNode) (sourcebase.Environment[st.Entity], bool) {
				switch m.(type) {
				case *ast.PMethodDecl, *ast.PFunctionDecl, *ast.PFunctionLit:
					// pinned: `case m@ (...) => sequentialLabelDefEnv(m)`; Chain.apply(t) = out(t),
					// i.e. the environment threaded back up from the body, not the root input.
					return sequentialLabelDefEnv.Apply(ast.PNode(m)), true
				}
				return nil, false
			})
	}
	return t.label.labelDefEnv
}

// Label mirrors `lazy val label: PLabelNode => Entity = attr { case PLabelUse(PLabelNode.lhsLabel) => WandLhsLabel; case n => lookup(labelDefEnv(n), serialize(n), UnknownEntity()) }`.
func (t *TypeInfoImpl) Label() *sourcebase.CachedAttribute[ast.PLabelNode, st.Entity] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.label.label == nil {
		t.label.label = sourcebase.AttrWithName[ast.PLabelNode]("label", func(n ast.PLabelNode) st.Entity {
			if use, ok := n.(*ast.PLabelUse); ok && use.Name == ast.PLabelNodeLhsLabel {
				return st.WandLhsLabelSingleton
			}
			return st.SymbolEnvironment.Lookup(t.LabelDefEnv().Apply(n), serializeLabel(n),
				func() st.Entity { return st.NewUnknownEntity() }, false)
		})
	}
	return t.label.label
}
