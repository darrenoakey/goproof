// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// StmtTyping.scala358–372, GhostWellDef.scala103–104: selected ordinary
// return path of returnParamsAndTypes followed by .map(_._2).
package implementation

import (
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/rt"
    "gobra-direct/util"
)

func(r *scopedReturnStatement)sourceReturnParamsForGhostIn(s *sourcebase.AttributeScope,n *ast.PReturn)ast.SourceParameterVector{
    return r.sourceReturnParamsAndTypesIn(s,n).ScopedSourceParams()
}

// Original returnParamsAndTypes def always makes its own proof query,
// independently of the caller's previous proof/root validity guards.
func(r *scopedReturnStatement)sourceReturnParamsAndTypesIn(s *sourcebase.AttributeScope,n *ast.PReturn)st.ScopedSourceReturnParamPairs{
    proof:=r.proof.ApplyIn(s,n)
    if proof.Defined{
        pattern,_:=r.o.ambiguity.ResolveIn(s,proof.Value.Impl.Spec.Func)
        target,ok:=pattern.(ap.ClosureSpecTarget)
        if !ok{util.Violation("this case should be unreachable")}
        // Original tuple expression first computes idType(...).result,
        // then t.symb.result.outs, before the result-type extractor.
        result:=rt.As[*st.FunctionT](r.o.IdTypeIn(s,target.CalleeID())).Result()
        params:=target.GetSymb().(st.ClosureSpecTarget).Result().Outs
        var types st.ScopedSourceFrontendTypeVector
        if tuple,isTuple:=result.(*st.InternalTupleT);isTuple{
            var known bool
            types,known=tuple.ScopedSourceTupleVector()
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual proof return tuple source Vector"})}
        }else{
            types=st.ScopedSourceTypeVector1(result)
        }
        return st.ScopedSourceZipReturnParams(types,params)
    }
    res:=r.root.ApplyIn(s,n)
    get:=func()ast.PCodeRootWithResult{
        if !res.Defined{panic(rt.NewNoSuchElementException("None.get"))}
        return res.Value
    }
    // Strict first map finishes before second original result.outs operand.
    types:=st.ScopedSourceMapParameterTypes(get().GetResult().Outs,func(p ast.PParameter)st.Type{return r.o.MiscTypeIn(s,p)})
    params:=get().GetResult().Outs
    return st.ScopedSourceZipReturnParams(types,params)
}
