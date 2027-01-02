// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source-only candidate: Gobra BaseTyping.scala and util/Computation.scala.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
)

func scopedSafeMemo[A,R any](name string, receiver func(A) *sourcebase.AttributeNode,
    safe sourcebase.ScopedEval[A,bool], unsafe func() R, compute sourcebase.ScopedEval[A,R],
) *sourcebase.ScopedCachedAttribute[A,R] {
    // Memoization overrides apply and stores super.apply. Safety therefore
    // executes inside the memo and its unsafe result is itself memoized.
    return &sourcebase.ScopedCachedAttribute[A,R]{
        Name:name,
        Node:receiver,
        Compute:func(s *sourcebase.AttributeScope,n A) R {
            if !safe(s,n) { return unsafe() }
            return compute(s,n)
        },
    }
}

func nodeReceiver[A ast.PNode](n A) *sourcebase.AttributeNode { return n.AttributeNode() }

type ScopedWellDefinedness[A ast.PNode] struct {
    store *sourcebase.ScopedCachedAttribute[A,ValidityMessages]
}
func (w ScopedWellDefinedness[A]) ApplyIn(s *sourcebase.AttributeScope,n A) ValidityMessages {
    return w.store.ApplyIn(s,n)
}
func (w ScopedWellDefinedness[A]) ValidIn(s *sourcebase.AttributeScope,n A) bool {
    return w.ApplyIn(s,n).Valid()
}
func (w ScopedWellDefinedness[A]) OutIn(s *sourcebase.AttributeScope,n A) []sourcebase.Message {
    return w.ApplyIn(s,n).Out()
}

func ScopedWellDefWithValidity[A ast.PNode](name string, safe sourcebase.ScopedEval[A,bool],
    check sourcebase.ScopedEval[A,ValidityMessages],
) ScopedWellDefinedness[A] {
    return ScopedWellDefinedness[A]{store:scopedSafeMemo(name,nodeReceiver[A],safe,
        func() ValidityMessages { return unsafeForwardMessage },check)}
}

func ScopedWellDef[A ast.PNode](name string, safe sourcebase.ScopedEval[A,bool],
    check sourcebase.ScopedEval[A,[]sourcebase.Message],
) ScopedWellDefinedness[A] {
    return ScopedWellDefWithValidity(name,safe,
        func(s *sourcebase.AttributeScope,n A) ValidityMessages {
            return LocalMessages{Messages:check(s,n)}
        })
}

func ScopedIndependentWellDef[A ast.PNode](name string, safe sourcebase.ScopedEval[A,bool],
    check sourcebase.ScopedPartial[A,[]sourcebase.Message],
) ScopedWellDefinedness[A] {
    return ScopedWellDefWithValidity(name,safe,
        func(s *sourcebase.AttributeScope,n A) ValidityMessages {
            if messages,ok := check(s,n); ok { return LocalMessages{Messages:messages} }
            return LocalMessages{Messages:sourcebase.NoMessages()}
        })
}

type ScopedTyping[A ast.PNode] struct {
    store *sourcebase.ScopedCachedAttribute[A,st.Type]
}
func NewScopedTyping[A ast.PNode](name string, infer sourcebase.ScopedEval[A,st.Type],
    wellDef ScopedWellDefinedness[A],
) ScopedTyping[A] {
    return ScopedTyping[A]{store:scopedSafeMemo(name,nodeReceiver[A],wellDef.ValidIn,
        func() st.Type { return st.UnknownType },infer)}
}
func (t ScopedTyping[A]) ApplyIn(s *sourcebase.AttributeScope,n A) st.Type {
    return t.store.ApplyIn(s,n)
}
func (t ScopedTyping[A]) ValidIn(s *sourcebase.AttributeScope,n A) bool {
    return t.ApplyIn(s,n)!=st.UnknownType
}

type ScopedWellDefInference[A,Z any] struct {
    store *sourcebase.ScopedCachedAttribute[A,sourcebase.Option[Z]]
}
func NewScopedWellDefInference[A,Z any](name string, receiver func(A) *sourcebase.AttributeNode,
    wellDef sourcebase.ScopedEval[A,bool], infer sourcebase.ScopedEval[A,Z],
) ScopedWellDefInference[A,Z] {
    return ScopedWellDefInference[A,Z]{store:scopedSafeMemo(name,receiver,wellDef,
        func() sourcebase.Option[Z] { return sourcebase.Option[Z]{} },
        func(s *sourcebase.AttributeScope,n A) sourcebase.Option[Z] {
            return sourcebase.Option[Z]{Value:infer(s,n),Defined:true}
        })}
}
func (w ScopedWellDefInference[A,Z]) ApplyIn(s *sourcebase.AttributeScope,n A) (Z,bool) {
    result := w.store.ApplyIn(s,n)
    return result.Value,result.Defined
}
