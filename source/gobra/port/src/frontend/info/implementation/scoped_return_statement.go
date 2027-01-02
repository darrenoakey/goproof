// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// StmtTyping.scala return and returnParamsAndTypes; Enclosing.scala.
package implementation

import (
	"gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
)

type scopedReturnStatement struct {
	o        *scopedLocalTypingOwner
	critical *sourcebase.ScopedCachedAttribute[frontend.PNode, bool]
	proof    *sourcebase.ScopedCachedAttribute[frontend.PNode, sourcebase.Option[*frontend.PClosureImplProof]]
	root     *sourcebase.ScopedCachedAttribute[frontend.PNode, sourcebase.Option[frontend.PCodeRootWithResult]]
}

func newScopedReturnStatement(o *scopedLocalTypingOwner, d *sourcebase.Decorators[frontend.PNode], critical *sourcebase.ScopedCachedAttribute[frontend.PNode, bool]) *scopedReturnStatement {
	return &scopedReturnStatement{
		o: o, critical: critical,
		proof: sourcebase.ScopedDownOpt(d, nodeReceiver[frontend.PNode], func(_ *sourcebase.AttributeScope, n frontend.PNode) (*frontend.PClosureImplProof, bool) {
			x, ok := n.(*frontend.PClosureImplProof)
			return x, ok
		}),
		root: sourcebase.ScopedDownOpt(d, nodeReceiver[frontend.PNode], func(_ *sourcebase.AttributeScope, n frontend.PNode) (frontend.PCodeRootWithResult, bool) {
			x, ok := n.(frontend.PCodeRootWithResult)
			return x, ok
		}),
	}
}

func (r *scopedReturnStatement) localIn(s *sourcebase.AttributeScope, n frontend.PActualStatement) ([]sourcebase.Message, bool) {
	x, ok := n.(*frontend.PReturn)
	if !ok {
		return nil, false
	}
	exps:=x.Exps
    o := r.o
	mayInit := o.mayInit.MayInitIn(s, x)
	criticalMessages:=sourceGhostError(x,"return is not allowed inside a critical region.",r.critical.ApplyIn(s,x))
    var exprMessages []sourcebase.Message
    for _,e:=range exps.Values(){exprMessages=scopedAppendMessages(exprMessages,o.typeSafety.isExpr.OutIn(s,e))}
    out:=scopedAppendMessages(criticalMessages.values(),exprMessages)
    if exps.Len()==0{
		return out, true
	}
    if proof:=r.proof.ApplyIn(s,x);!proof.Defined{
        root:=r.root.ApplyIn(s,x)
        if !root.Defined{
            // Original early return replaces all earlier messages.
            return sourceGhostError(x,"Statement does not root in a CodeRoot",true).values(),true
        }
        params:=root.Value.GetResult().Outs
        for i:=0;i<params.Len();i++{
            if !o.children.misc(s,params.At(i)){
                return sourceGhostError(x,"return cannot be checked because the enclosing signature is incorrect",true).values(),true
            }
        }
    }
    // Original multiAssignableTo.errors arguments: source exps.map first,
    // then actual returnParamsAndTypes def and its strict map(_._1).
    right:=st.ScopedSourceMapInvocationTypes(exps,func(e frontend.PExpression)st.Type{return o.ExprTypeIn(s,e)})
    left:=r.sourceReturnParamsAndTypesIn(s,x).ScopedSourceTypes()
    result:=o.assignability.SourceMultiResultIn(s,right,left,mayInit)
    label,failed:=result.ScopedSourceErrorText()
    messages:=sourceGhostEmptyMessages()
    if failed{messages=sourceGhostError(x,label,true)}
    return scopedAppendMessages(out,messages.values()),true
}
