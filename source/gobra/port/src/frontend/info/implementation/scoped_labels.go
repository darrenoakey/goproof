// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source-only candidate: LabelResolution.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

type labelEnvironment = sourcebase.Environment[st.Entity]

type scopedLabelAttrs struct {
    defLabel *sourcebase.ScopedCachedAttribute[ast.PDefLikeLabel,st.Entity]
    labelDefEnv *sourcebase.ScopedCachedAttribute[ast.PNode,labelEnvironment]
    label *sourcebase.ScopedCachedAttribute[ast.PLabelNode,st.Entity]
}

func newScopedLabels(d *sourcebase.Decorators[ast.PNode],parent scopedNodeRelation,
    ghostDef sourcebase.ScopedEval[ast.PNode,bool],
) *scopedLabelAttrs {
    node := func(n ast.PNode) *sourcebase.AttributeNode { return n.AttributeNode() }
    defLabel := &sourcebase.ScopedCachedAttribute[ast.PDefLikeLabel,st.Entity]{
        Name:"defLabel",
        Node:func(n ast.PDefLikeLabel) *sourcebase.AttributeNode { return n.AttributeNode() },
        Compute:func(s *sourcebase.AttributeScope,id ast.PDefLikeLabel) st.Entity {
            parents := parent.Apply(id)
            if len(parents)==0 {
                util.Violation("unmatched: defLabel expects the label definition to have a parent")
            }
            p := parents[0]
            isGhost := ghostDef(s,id)
            if decl,ok := p.(*ast.PLabeledStmt); ok {
                return st.NewLabel(decl,isGhost)
            }
            util.Violation("unexpected parent of label")
            return nil
        },
    }
    sequential := sourcebase.NewScopedChain(d,node,
        func(_ sourcebase.ScopedEval[ast.PNode,labelEnvironment]) sourcebase.ScopedPartial[ast.PNode,labelEnvironment] {
            return func(_ *sourcebase.AttributeScope,n ast.PNode) (labelEnvironment,bool) {
                switch n.(type) {
                case *ast.PMethodDecl,*ast.PFunctionDecl,*ast.PFunctionLit:
                    return st.SymbolEnvironment.Rootenv(),true
                }
                return nil,false
            }
        },
        func(out sourcebase.ScopedEval[ast.PNode,labelEnvironment]) sourcebase.ScopedPartial[ast.PNode,labelEnvironment] {
            return func(s *sourcebase.AttributeScope,n ast.PNode) (labelEnvironment,bool) {
                if id,ok := n.(*ast.PLabelDef); ok {
                    return st.SymbolEnvironment.DefineIfNew(out(s,n),serializeLabel(id),
                        func() st.Entity { return st.NewMultipleEntity() },
                        func() st.Entity { return defLabel.ApplyIn(s,id) }),true
                }
                return nil,false
            }
        })
    labelEnv := sourcebase.ScopedDown("labelDefEnv",d,node,
        func(*sourcebase.AttributeScope,ast.PNode) labelEnvironment {
            util.Violation("Label does not root in a method or function")
            return nil
        },
        func(s *sourcebase.AttributeScope,m ast.PNode) (labelEnvironment,bool) {
            switch m.(type) {
            case *ast.PMethodDecl,*ast.PFunctionDecl,*ast.PFunctionLit:
                return sequential.ApplyIn(s,m),true
            }
            return nil,false
        })
    label := &sourcebase.ScopedCachedAttribute[ast.PLabelNode,st.Entity]{
        Name:"label",
        Node:func(n ast.PLabelNode) *sourcebase.AttributeNode { return n.AttributeNode() },
        Compute:func(s *sourcebase.AttributeScope,n ast.PLabelNode) st.Entity {
            if use,ok := n.(*ast.PLabelUse); ok && use.Name==ast.PLabelNodeLhsLabel {
                return st.WandLhsLabelSingleton
            }
            return st.SymbolEnvironment.Lookup(labelEnv.ApplyIn(s,n),serializeLabel(n),
                func() st.Entity { return st.NewUnknownEntity() },false)
        },
    }
    return &scopedLabelAttrs{defLabel:defLabel,labelDefEnv:labelEnv,label:label}
}

func (t *scopedLabelAttrs) LabelIn(s *sourcebase.AttributeScope,n ast.PLabelNode) st.Entity {
    return t.label.ApplyIn(s,n)
}
