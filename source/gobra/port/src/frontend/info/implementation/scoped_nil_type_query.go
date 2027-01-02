// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Enclosing.scala:166-255, Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Dormant contextual nil projection, retaining the original request scope.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
    "gobra-direct/viper/rt"
)

// Unsupported malformed-source Vector.apply exception rendering or Scala
// Either/Option tuple diagnostic is technical, never a contextual None.
type scopedNilTypeUnavailable struct{ stage string }
func (e scopedNilTypeUnavailable) Error() string { return "scoped contextual nil source contract unavailable: "+e.stage }

func scopedNilVectorAt[A any](xs []A,i int) A {
    if i<0||i>=len(xs) { panic(scopedNilTypeUnavailable{stage:"Vector.apply exception"}) }
    return xs[i]
}

func (q scopedTypeQueryView) NilType(lit *ast.PNilLit) (st.Type,bool) {
    o,s:=q.owner,q.scope
    parent:=o.enclosingSlice.parent
    compared:=func(n ast.PExpressionOrType)(st.Type,bool){
        t,ok:=st.Single.Unapply(o.ambiguity.ExprOrTypeTypeIn(s,n))
        if !ok||t==st.NilType{return nil,false}
        return t,true
    }
    symbol:=func(t ast.SourceAstOption[ast.PType])(st.Type,bool){
        if !t.IsDefined(){return nil,false}
        return o.SymbTypeIn(s,t.Get()),true
    }
    // Source stable identifier patterns use case-class equality. Only the
    // explicit indexWhere(_ eq n) queries below use occurrence identity.
    matches:=func(a,b ast.PNode)bool{
        equal,known:=ast.ScopedAstExactProductEqual(a,b)
        if !known{panic(scopedNilTypeUnavailable{stage:"stable identifier product equality"})}
        return equal
    }
    for n:=ast.PNode(lit);; {
        parents:=parent.Apply(n)
        if len(parents)!=1 {util.Violation("Only the root has no parent, but got "+n.String())}
        pnode:=parents[0]
        switch p:=pnode.(type){
        case *ast.PConstSpec:
            return symbol(p.Typ)
        case *ast.PVarDecl:
            return symbol(p.Typ)
        case *ast.PExpressionStmt:
            return nil,false
        case *ast.PSendStmt:
            if matches(p.Msg,n){return rt.As[*st.ChannelT](o.ExprTypeIn(s,p.Channel)).Elem(),true}
        case *ast.PAssignment:
            return o.ExprTypeIn(s,scopedNilVectorAt(p.Left.Values(),nilTypeIdentityIndex(p.Right.Values(),n))),true
        case *ast.PShortVarDecl:
            return o.IdTypeIn(s,scopedNilVectorAt(p.Left.Values(),nilTypeIdentityIndex(p.Right.Values(),n))),true
        case *ast.PExprSwitchStmt:
            return nil,false
        case *ast.PTypeSwitchCase:
            ps:=parent.Apply(p)
            if len(ps)==1 {
                if sw,ok:=ps[0].(*ast.PTypeSwitchStmt);ok{return o.ExprTypeIn(s,sw.Exp),true}
                util.Violation("The parent of a type-switch case should always be a switch statement, but got "+ps[0].String())
            }
            util.Violation("The parent of a type-switch case should always be a switch statement, but got "+p.String())
        case *ast.PReturn:
            root:=o.requireGhostOwner().enclosingCodeRootWithResult.ApplyIn(s,p)
            outs:=root.GetResult().Outs.Values()
            return o.MiscTypeIn(s,scopedNilVectorAt(outs,nilTypeIdentityIndex(p.Exps.Values(),n))),true
        case *ast.PExpCompositeVal:
            return o.misc.ExpectedMiscTypeIn(s,p),true
        case *ast.PInvoke:
            e,t:=o.ambiguity.ExprOrTypeIn(s,p.Base)
            call,present:=o.ambiguity.ResolveIn(s,p)
            if present {
                switch c:=call.(type){
                case *ap.Conversion:
                    if t!=nil{return o.SymbTypeIn(s,t),true}
                case *ap.FunctionCall:
                    if e!=nil{return nilTypeArgument(rt.As[*st.FunctionT](o.ExprTypeIn(s,e)).Args(),nilTypeIdentityIndex(c.Args(),n))}
                case *ap.PredicateCall:
                    if e!=nil{return nilTypeArgument(rt.As[*st.FunctionT](o.ExprTypeIn(s,e)).Args(),nilTypeIdentityIndex(c.Args,n))}
                }
            }
            panic(scopedNilTypeUnavailable{stage:"unreachable invocation tuple rendering"})
        case *ast.PIndexedExp:
            if matches(p.Index,n){return rt.As[*st.MapT](o.ExprTypeIn(s,p.Base)).Key(),true}
        case *ast.PEquals:
            if matches(p.Left,n){return compared(p.Right)}
            if matches(p.Right,n){return compared(p.Left)}
        case *ast.PUnequals:
            if matches(p.Left,n){return compared(p.Right)}
            if matches(p.Right,n){return compared(p.Left)}
        case *ast.PUnfolding,*ast.PAsserting,*ast.POld,*ast.PLabeledOld,*ast.PBefore:
            n=pnode
            continue
        case *ast.PConditional:
            return compared(p)
        case *ast.PElem:
            if matches(p.Left,n){return rt.As[st.GhostCollectionType](o.ExprTypeIn(s,p.Right)).Elem(),true}
        case *ast.PMultiplicity:
            if matches(p.Left,n){return rt.As[st.GhostCollectionType](o.ExprTypeIn(s,p.Right)).Elem(),true}
        case *ast.PGhostCollectionUpdateClause:
            if matches(p.Right,n){
                ps:=parent.Apply(p)
                if len(ps)==1 {
                    if update,ok:=ps[0].(*ast.PGhostCollectionUpdate);ok{return rt.As[*st.SequenceT](o.ExprTypeIn(s,update.Col)).Elem(),true}
                }
                // The source match scrutinee is p, not the unmatched parent.
                util.Violation("Only the root has not parent, but got "+p.String())
            }
        }
        util.Violation("Encountered unexpected parent of nil: "+pnode.String())
    }
}

func (t *TypeInfoImpl) ScopedNilTypeIn(s *sourcebase.AttributeScope,n *ast.PNilLit) (st.Type,bool) {
    return t.scopedTypeQueriesIn(s).NilType(n)
}
