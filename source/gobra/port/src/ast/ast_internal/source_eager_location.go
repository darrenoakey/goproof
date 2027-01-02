// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra Program.scala:619,799–818,1021–1024,1059–1067;
// Rewritable.scala:19–47. Exact selected eager constructor recreation.
package internal

import "gobra-direct/reporting"

// Source create(children)(info) invokes the primary constructor even
// when WithInfo has unchanged metadata. Selected WithChildren uses the
// actual already projected first-list fields. The preexisting generic
// structural selection and failure wrapping remain separate residuals.
func recreateSourceEagerLocation(n Node,info func()reporting.ParserInfo)(Node,bool){
    if isNilNode(n){return nil,false}
    switch x:=n.(type){
    case *LabeledOld:return NewLabeledOld(x.Label,x.Operand,info()),true
    case *IndexedExp:return NewIndexedExp(x.Base,x.Index,x.BaseUnderlyingType,info()),true
    case *ArrayUpdate:return NewArrayUpdate(x.Base,x.Left,x.Right,info()),true
    case *Deref:return NewDeref(x.Exp,x.UnderlyingTypeExpr,info()),true
    case *FieldRef:return NewFieldRef(x.Recv,x.Field,info()),true
    case *StructUpdate:return NewStructUpdate(x.Base,x.Field,x.NewVal,info()),true
    default:return nil,false
    }
}
