// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// StmtTyping.scala, PShortForRange and PAssForRange.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
)

func (o *scopedLocalTypingOwner) scopedRangeStatementLocalIn(s *sourcebase.AttributeScope, n ast.PActualStatement) ([]sourcebase.Message, bool) {
	switch x := n.(type) {
	case *ast.PShortForRange:
		mayInit := o.mayInit.MayInitIn(s, x)
		under := o.underlying.UnderlyingTypeIn(s, o.ExprTypeIn(s, x.Range.Exp))
		switch t := under.(type) {
		case *st.ArrayT, *st.SliceT, *st.MapT:
            src:=st.ScopedSourceTypeVector1(o.MiscTypeIn(s,x.Range))
            targets:=st.ScopedSourceMapUnknownIdTypes(x.Shorts,func(id ast.PUnkLikeId)st.Type{return o.IdTypeIn(s,id)})
            out:=sourceAssignmentPropertyMessages(x.Range,o.assignability.SourceMultiResultIn(s,src,targets,mayInit)).values()
            var enumeratedSource st.Type
            if m,ok:=t.(*st.MapT);ok{enumeratedSource=st.NewSetT(m.Key())}else{enumeratedSource=o.MiscTypeIn(s,x.Range)}
            result:=o.assignability.SourceAssignableResultIn(s,enumeratedSource,o.IdTypeIn(s,x.Range.Enumerated),mayInit)
            return scopedAppendMessages(out,sourceAssignmentPropertyMessages(x.Range,result).values()),true
		default:
			return sourceGhostError(x.Range,fmt.Sprintf("range not supported for type %v",t),true).values(), true
		}
	case *ast.PAssForRange:
		mayInit := o.mayInit.MayInitIn(s, x)
		under := o.underlying.UnderlyingTypeIn(s, o.ExprTypeIn(s, x.Range.Exp))
		switch t := under.(type) {
		case *st.ArrayT, *st.SliceT, *st.MapT:
            src:=st.ScopedSourceTypeVector1(o.MiscTypeIn(s,x.Range))
            targets:=st.ScopedSourceMapAssigneeTypes(x.Ass,func(e ast.PAssignee)st.Type{return o.ExprTypeIn(s,e)})
            return sourceAssignmentPropertyMessages(x.Range,o.assignability.SourceMultiResultIn(s,src,targets,mayInit)).values(),true
		default:
			return sourceGhostError(x.Range,fmt.Sprintf("range not supported for type %v",t),true).values(), true
		}
	default:
		return nil, false
	}
}
