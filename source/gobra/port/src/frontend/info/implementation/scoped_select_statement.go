// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// StmtTyping.scala, PSelectStmt.
package implementation

import (
	"strings"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
)

func (o *scopedLocalTypingOwner) scopedSelectStatementLocalIn(s *sourcebase.AttributeScope, n ast.PActualStatement) ([]sourcebase.Message, bool) {
	x, ok := n.(*ast.PSelectStmt)
	if !ok {
		return nil, false
	}
	mayInit := o.mayInit.MayInitIn(s, x)
	out := sourcebase.NoMessages()
	for _, rec := range x.ARec.Values() {
		for _, e := range rec.Ass.Values() {
			out = scopedAppendMessages(out, o.typeSafety.isExpr.OutIn(s, e))
		}
        src:=st.ScopedSourceTypeVector1(o.ExprTypeIn(s,rec.Recv))
        targets:=st.ScopedSourceMapAssigneeTypes(rec.Ass,func(e ast.PAssignee)st.Type{return o.ExprTypeIn(s,e)})
        out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(rec,o.assignability.SourceMultiResultIn(s,src,targets,mayInit)).values())
        for _,e:=range rec.Ass.Values(){
            out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(e,o.sourceAssignmentPlaceResultIn(s,e)).values())
        }
	}
	for _, rec := range x.SRec.Values() {
		allData := true
		for _, id := range rec.Shorts.Values() {
			if !o.sourcePointsToDataIn(s,id){
				allData = false
				break
			}
		}
		if !allData {
			names := make([]string, rec.Shorts.Len())
			for i, id := range rec.Shorts.Values() {
				names[i] = id.String()
			}
			out = scopedAppendMessages(out, sourceGhostError(x,"at least one assignee in Vector("+strings.Join(names,", ")+") points to a type",true).values())
			continue
		}
        src:=st.ScopedSourceTypeVector1(o.ExprTypeIn(s,rec.Recv))
        targets:=st.ScopedSourceMapIdnUnkTypes(rec.Shorts,func(id *ast.PIdnUnk)st.Type{return o.IdTypeIn(s,id)})
        out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(rec,o.assignability.SourceMultiResultIn(s,src,targets,mayInit)).values())
	}
	return out, true
}
