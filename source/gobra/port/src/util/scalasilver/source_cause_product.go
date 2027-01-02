// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74:
// Expression.scala63–102,257–270,314,342–354,375–396,478,745;
// Statement.scala82,102,128; Expression.scala306,464,606,675,727;
// Program.scala354,543; Position.scala15–167;
// Common.scala25–36. Selected actual Conditions/int shift and
// predicate fold/unfold products and source positions only. Unknown recursive classes and
// distinct unrepresented Path/String values are technical unknown.
package scalasilver

import (
    "gobra-direct/viper/rt"
    vpr "gobra-direct/viper/silver"
)

// Native strings represent the admitted valid UTF-8 Java String
// contents without normalization. No approximation of invalid UTF-16.
func sourceCauseStringEqual(a,b string)(bool,bool){return vpr.SourceCauseStringEqual(a,b)}

func sourceCauseIntEqual(a,b int)(bool,bool){
    if int(int32(a))!=a||int(int32(b))!=b{return false,false}
    return a==b,true
}
func sourceCausePathEqual(a,b *rt.Path)(bool,bool){
    // Scala universal equality first admits the identical reference
    // (including null). Distinct paths require the actual source law.
    if a==b{return true,true}
    if a==nil||b==nil{return false,true}
    return rt.SourceDefaultUnixPathEqual(a,b)
}
func sourceCausePositionTag(p vpr.Position)(string,bool){
    switch x:=p.(type){
    case *vpr.NoPositionT:return "NoPosition",x==vpr.NoPosition
    case *vpr.LineColumnPosition:return "LineColumnPosition",x!=nil
    case *vpr.SourcePosition:return "SourcePosition",x!=nil
    case *vpr.IdentifierPosition:return "IdentifierPosition",x!=nil
    case *vpr.TranslatedPosition:return "TranslatedPosition",x!=nil
    case *vpr.FilePosition:return "FilePosition",x!=nil
    case *vpr.VirtualPosition:return "VirtualPosition",x!=nil
    default:return "",false
    }
}
type sourceCausePositionPair struct{a,b vpr.Position}
func SourceCausePositionEqual(a,b vpr.Position)(bool,bool){
    return sourceCausePositionEqual(a,b,make(map[sourceCausePositionPair]bool))
}
func sourceCausePositionEqual(a,b vpr.Position,active map[sourceCausePositionPair]bool)(bool,bool){
    if a==nil&&b==nil{return true,true}
    at,ak:=sourceCausePositionTag(a)
    bt,bk:=sourceCausePositionTag(b)
    if a==nil{return false,bk}
    if b==nil{return false,ak}
    if !ak||!bk{return false,false}
    if at!=bt{return false,true}
    if a==b{return true,true}
    // The source products are immutable. Refuse an unrepresented
    // native cycle, never use a coinductive equality shortcut.
    key:=sourceCausePositionPair{a,b}
    if active[key]{return false,false}
    active[key]=true
    defer delete(active,key)
    switch x:=a.(type){
    case *vpr.LineColumnPosition:
        y:=b.(*vpr.LineColumnPosition)
        same,known:=sourceCauseIntEqual(x.Line(),y.Line())
        if !same||!known{return same,known}
        return sourceCauseIntEqual(x.Column(),y.Column())
    case *vpr.SourcePosition:
        y:=b.(*vpr.SourcePosition)
        return sourceCauseAbstractPositionEqual(x,y,active)
    case *vpr.IdentifierPosition:
        y:=b.(*vpr.IdentifierPosition)
        same,known:=sourceCauseAbstractPositionEqual(x,y,active)
        if !same||!known{return same,known}
        return sourceCauseStringEqual(x.Id(),y.Id())
    case *vpr.TranslatedPosition:
        return sourceCausePositionEqual(x.Pos(),b.(*vpr.TranslatedPosition).Pos(),active)
    case *vpr.FilePosition:
        y:=b.(*vpr.FilePosition)
        // Scala case-class primitive equality checks precede references.
        same,known:=sourceCauseIntEqual(x.Vline(),y.Vline())
        if !same||!known{return same,known}
        same,known=sourceCauseIntEqual(x.Col(),y.Col())
        if !same||!known{return same,known}
        return sourceCausePathEqual(x.File(),y.File())
    case *vpr.VirtualPosition:
        return sourceCauseStringEqual(x.Identifier(),b.(*vpr.VirtualPosition).Identifier())
    }
    return false,false // NoPosition must have been its sole singleton
}
func sourceCauseAbstractPositionEqual(a,b vpr.AbstractSourcePosition,active map[sourceCausePositionPair]bool)(bool,bool){
    // StructuralEquality's list compares file, start, end in that order.
    same,known:=sourceCausePathEqual(a.File(),b.File())
    if !same||!known{return same,known}
    same,known=sourceCausePositionEqual(a.Start(),b.Start(),active)
    if !same||!known{return same,known}
    x,xok:=a.End().Unpack()
    y,yok:=b.End().Unpack()
    if xok!=yok{return false,true}
    if !xok{return true,true}
    return sourceCausePositionEqual(x,y,active)
}

// Explicit selected classes: no general Product, structural reflection,
// rt.Equal or equality of derived metadata/type attributes. Source
// FuncApp's first list is name/args, not its second-list typ or pos.
func sourceCauseNodeTag(n vpr.Node)(string,bool){
    switch x:=n.(type){
    case *vpr.FuncApp:
        if x==nil{return "",false}
        if vpr.ScopedSourceFuncAppListMarked(x){
            if _,known:=vpr.ScopedSourceFuncAppListArgs(x);!known{return "",false}
        }else if vpr.ScopedSourceFuncAppVectorMarked(x){
            if _,known:=vpr.ScopedSourceFuncAppArgs(x);!known{return "",false}
        }
        return "FuncApp",true
    case *vpr.DomainFuncApp:
        if _,_,known:=vpr.ScopedSourceDomainAppFields(x);!known{return "",false}
        return "DomainFuncApp",true
    case *vpr.MethodCall:
        if x==nil{return "",false}
        if vpr.ScopedSourceMethodCallVectorsMarked(x){
            if _,_,known:=vpr.ScopedSourceMethodCallVectors(x);!known{return "",false}
        }
        return "MethodCall",true
    case *vpr.TrueLit:return "TrueLit",x!=nil
    case *vpr.FalseLit:return "FalseLit",x!=nil
    case *vpr.Old:return "Old",x!=nil
    case *vpr.LabelledOld:return "LabelledOld",x!=nil
    case *vpr.CondExp:return "CondExp",x!=nil
    case *vpr.Let:return "Let",x!=nil
    case *vpr.Asserting:return "Asserting",x!=nil
    case *vpr.InhaleExhaleExp:return "InhaleExhaleExp",x!=nil
    case *vpr.NullLit:return "NullLit",x!=nil
    case *vpr.IntLit:return "IntLit",x!=nil
    case *vpr.LocalVar:return "LocalVar",x!=nil
    case *vpr.Result:return "Result",x!=nil&&sourceGoCallOwnedOccurrence(x)
    case *vpr.Add:return "Add",x!=nil
    case *vpr.Sub:return "Sub",x!=nil
    case *vpr.Mul:return "Mul",x!=nil
    case *vpr.Div:return "Div",x!=nil
    case *vpr.Mod:return "Mod",x!=nil
    case *vpr.Minus:return "Minus",x!=nil
    case *vpr.Fold:return "Fold",x!=nil
    case *vpr.Exhale:return "Exhale",x!=nil
    case *vpr.Assert:return "Assert",x!=nil
    case *vpr.Assume:return "Assume",x!=nil
    case *vpr.Inhale:return "Inhale",x!=nil
    case *vpr.LocalVarAssign:return "LocalVarAssign",x!=nil
    case *vpr.FieldAssign:return "FieldAssign",x!=nil
    case *vpr.PredicateAccessPredicate:
        if x==nil{return "",false}
        if vpr.ScopedSourceAccessPermissionMarked(x){
            if _,known:=vpr.ScopedSourceAccessPermissionOption(x);!known{return "",false}
        }
        if loc,ok:=x.Loc().(*vpr.PredicateAccess);ok&&vpr.ScopedSourcePredicateAccessVectorMarked(loc){
            if !vpr.ScopedSourcePredicateAccessPredicateAdmitted(x){return "",false}
        }
        return "PredicateAccessPredicate",true
    case *vpr.FieldAccessPredicate:
        if x==nil{return "",false}
        if vpr.ScopedSourceAccessPermissionMarked(x){
            if _,known:=vpr.ScopedSourceAccessPermissionOption(x);!known{return "",false}
        }
        return "FieldAccessPredicate",true
    case *vpr.MagicWand:return "MagicWand",x!=nil&&sourceGoCallOwnedOccurrence(x)
    case *vpr.Unfolding:return "Unfolding",x!=nil&&sourceGoCallOwnedOccurrence(x)
    case *vpr.Applying:return "Applying",x!=nil&&sourceGoCallOwnedOccurrence(x)
    case *vpr.FieldAccess:return "FieldAccess",x!=nil
    case *vpr.Field:return "Field",x!=nil
    case *vpr.LocalVarDecl:return "LocalVarDecl",x!=nil
    case *vpr.Forall:
        if x==nil{return "",false}
        marked,known:=vpr.ScopedSourceQuantifiedProductStatus(x)
        return "Forall",!marked||known
    case *vpr.Exists:
        if x==nil{return "",false}
        marked,known:=vpr.ScopedSourceQuantifiedProductStatus(x)
        return "Exists",!marked||known
    case *vpr.Trigger:
        if x==nil{return "",false}
        marked,known:=vpr.ScopedSourceTriggerProductStatus(x)
        return "Trigger",!marked||known
    case *vpr.PredicateAccess:
        if x==nil{return "",false}
        if vpr.ScopedSourcePredicateAccessVectorMarked(x){
            if _,known:=vpr.ScopedSourcePredicateAccessArgs(x);!known{return "",false}
        }
        return "PredicateAccess",true
    case *vpr.FullPerm:return "FullPerm",x!=nil
    case *vpr.NoPerm:return "NoPerm",x!=nil
    case *vpr.WildcardPerm:return "WildcardPerm",x!=nil
    case *vpr.EpsilonPerm:return "EpsilonPerm",x!=nil
    case *vpr.FractionalPerm:return "FractionalPerm",x!=nil
    case *vpr.CurrentPerm:return "CurrentPerm",x!=nil
    case *vpr.PermAdd:return "PermAdd",x!=nil
    case *vpr.PermSub:return "PermSub",x!=nil
    case *vpr.PermMul:return "PermMul",x!=nil
    case *vpr.IntPermMul:return "IntPermMul",x!=nil
    case *vpr.PermMinus:return "PermMinus",x!=nil
    case *vpr.PermDiv:return "PermDiv",x!=nil
    case *vpr.PermPermDiv:return "PermPermDiv",x!=nil
    case *vpr.PermLtCmp:return "PermLtCmp",x!=nil
    case *vpr.PermLeCmp:return "PermLeCmp",x!=nil
    case *vpr.PermGtCmp:return "PermGtCmp",x!=nil
    case *vpr.PermGeCmp:return "PermGeCmp",x!=nil
    case *vpr.LtCmp:return "LtCmp",x!=nil
    case *vpr.LeCmp:return "LeCmp",x!=nil
    case *vpr.GtCmp:return "GtCmp",x!=nil
    case *vpr.GeCmp:return "GeCmp",x!=nil
    case *vpr.EqCmp:return "EqCmp",x!=nil
    case *vpr.NeCmp:return "NeCmp",x!=nil
    case *vpr.And:return "And",x!=nil
    case *vpr.Or:return "Or",x!=nil
    case *vpr.Implies:return "Implies",x!=nil
    case *vpr.Not:return "Not",x!=nil
    default:return "",false
    }
}
type sourceCauseNodePair struct{a,b vpr.Node}
func SourceCauseNodeEqual(a,b vpr.Node)(bool,bool){
    return sourceCauseNodeEqual(a,b,make(map[sourceCauseNodePair]bool))
}
func sourceCauseNodeEqual(a,b vpr.Node,active map[sourceCauseNodePair]bool)(bool,bool){
    if a==nil&&b==nil{return true,true}
    at,ak:=sourceCauseNodeTag(a)
    bt,bk:=sourceCauseNodeTag(b)
    if a==nil{return false,bk}
    if b==nil{return false,ak}
    if !ak||!bk{return false,false}
    if at!=bt{return false,true}
    if a==b{return true,true}
    key:=sourceCauseNodePair{a,b}
    if active[key]{return false,false}
    active[key]=true
    defer delete(active,key)
    switch x:=a.(type){
    case *vpr.FuncApp:
        y:=b.(*vpr.FuncApp)
        // Newly retained actual Writer Vector source occurrences use
        // the shared first-list name/Vector law. Keep the previously
        // selected CausedBy path for its original non-witnessed inputs.
        xmarked,ymarked:=vpr.ScopedSourceFuncAppVectorMarked(x)||vpr.ScopedSourceFuncAppListMarked(x),vpr.ScopedSourceFuncAppVectorMarked(y)||vpr.ScopedSourceFuncAppListMarked(y)
        if xmarked||ymarked{
            if !xmarked||!ymarked{return false,false}
            return vpr.ScopedSourceFuncAppEqual(x,y,func(l,r vpr.Exp)(bool,bool){
                return sourceCauseNodeEqual(l,r,active)
            })
        }
        same,known:=sourceCauseStringEqual(x.Funcname(),y.Funcname())
        if !same||!known{return same,known}
        return sourceCauseExpSeqEqual(x.Args(),y.Args(),active)
    case *vpr.DomainFuncApp:
        return vpr.ScopedSourceDomainAppEqual(x,b.(*vpr.DomainFuncApp),func(l,r vpr.Exp)(bool,bool){return sourceCauseNodeEqual(l,r,active)})
    case *vpr.MethodCall:
        y:=b.(*vpr.MethodCall)
        xm,ym:=vpr.ScopedSourceMethodCallVectorsMarked(x),vpr.ScopedSourceMethodCallVectorsMarked(y)
        if xm||ym{
            if !xm||!ym{return false,false}
            return vpr.ScopedSourceMethodCallEqual(x,y,func(l,r vpr.Exp)(bool,bool){return sourceCauseNodeEqual(l,r,active)})
        }
        // Statement.scala82: methodName, args, targets. The last
        // sequence is of LocalVar, not metadata or a derived field.
        same,known:=sourceCauseStringEqual(x.MethodName(),y.MethodName())
        if !same||!known{return same,known}
        same,known=sourceCauseExpSeqEqual(x.Args(),y.Args(),active)
        if !same||!known{return same,known}
        xs,ys:=x.Targets(),y.Targets()
        // Same earlier source Seq-family/knownSize restriction.
        if len(xs)!=len(ys){return false,false}
        for i:=range xs{
            same,known:=sourceCauseNodeEqual(xs[i],ys[i],active)
            if !same||!known{return same,known}
        }
        return true,true
    case *vpr.Fold:
        return sourceCauseNodeEqual(x.Acc(),b.(*vpr.Fold).Acc(),active)
    case *vpr.Assume:
        y:=b.(*vpr.Assume)
        return sourceCauseNodeEqual(x.Exp(),y.Exp(),active)
    case *vpr.Inhale:
        y:=b.(*vpr.Inhale)
        return sourceCauseNodeEqual(x.Exp(),y.Exp(),active)
    case *vpr.LocalVarAssign:
        y:=b.(*vpr.LocalVarAssign)
        same,known:=sourceCauseNodeEqual(x.Lhs(),y.Lhs(),active)
        if !same||!known{return same,known}
        return sourceCauseNodeEqual(x.Rhs(),y.Rhs(),active)
    case *vpr.FieldAssign:
        y:=b.(*vpr.FieldAssign)
        same,known:=sourceCauseNodeEqual(x.Lhs(),y.Lhs(),active)
        if !same||!known{return same,known}
        return sourceCauseNodeEqual(x.Rhs(),y.Rhs(),active)
    case *vpr.Exhale:
        return sourceCauseNodeEqual(x.Exp(),b.(*vpr.Exhale).Exp(),active)
    case *vpr.Assert:
        return sourceCauseNodeEqual(x.Exp(),b.(*vpr.Assert).Exp(),active)
    case *vpr.PredicateAccessPredicate:
        y:=b.(*vpr.PredicateAccessPredicate)
        xm,ym:=vpr.ScopedSourceAccessPermissionMarked(x),vpr.ScopedSourceAccessPermissionMarked(y)
        if xm||ym{
            if !xm||!ym{return false,false}
            return vpr.ScopedSourceLowerAccessPredicateEqual(x,y,func(l,r vpr.Exp)(bool,bool){return sourceCauseNodeEqual(l,r,active)})
        }
        // First-list loc, permExp Option; do not force the eager
        // derived default FullPerm or compare its metadata.
        same,known:=sourceCauseNodeEqual(x.Loc(),y.Loc(),active)
        if !same||!known{return same,known}
        xp,xok:=x.PermExp().Unpack()
        yp,yok:=y.PermExp().Unpack()
        if xok!=yok{return false,true}
        if !xok{return true,true}
        return sourceCauseNodeEqual(xp,yp,active)
    case *vpr.FieldAccessPredicate:
        y:=b.(*vpr.FieldAccessPredicate)
        xm,ym:=vpr.ScopedSourceAccessPermissionMarked(x),vpr.ScopedSourceAccessPermissionMarked(y)
        if xm||ym{
            if !xm||!ym{return false,false}
            return vpr.ScopedSourceLowerAccessPredicateEqual(x,y,func(l,r vpr.Exp)(bool,bool){return sourceCauseNodeEqual(l,r,active)})
        }
        // First-list loc then actual Option, excluding derived perm.
        same,known:=sourceCauseNodeEqual(x.Loc(),y.Loc(),active)
        if !same||!known{return same,known}
        xp,xok:=x.PermExp().Unpack()
        yp,yok:=y.PermExp().Unpack()
        if xok!=yok{return false,true}
        if !xok{return true,true}
        return sourceCauseNodeEqual(xp,yp,active)
    case *vpr.FieldAccess:
        y:=b.(*vpr.FieldAccess)
        same,known:=sourceCauseNodeEqual(x.Rcv(),y.Rcv(),active)
        if !same||!known{return same,known}
        return sourceCauseNodeEqual(x.Field(),y.Field(),active)
    case *vpr.Field:
        return vpr.SourceFieldProductEqual(x,b.(*vpr.Field),func(a,b vpr.Type)(bool,bool){
            return sourceCauseTypeEqual(a,b,make(map[sourceCauseTypePair]bool))
        })
    case *vpr.LocalVarDecl:
        y:=b.(*vpr.LocalVarDecl)
        same,known:=sourceCauseStringEqual(x.Name(),y.Name())
        if !same||!known{return same,known}
        return sourceCauseTypeEqual(x.Typ(),y.Typ(),make(map[sourceCauseTypePair]bool))
    case *vpr.Forall:
        y:=b.(*vpr.Forall)
        xm,_:=vpr.ScopedSourceQuantifiedProductStatus(x);ym,_:=vpr.ScopedSourceQuantifiedProductStatus(y)
        if xm||ym{
            if !xm||!ym{return false,false}
            return vpr.ScopedSourceQuantifiedProductEqual(x,y,func(l,r vpr.Node)(bool,bool){return sourceCauseNodeEqual(l,r,active)})
        }
        return sourceCauseQuantifierEqual(x,y,active)
    case *vpr.Exists:
        y:=b.(*vpr.Exists)
        xm,_:=vpr.ScopedSourceQuantifiedProductStatus(x);ym,_:=vpr.ScopedSourceQuantifiedProductStatus(y)
        if xm||ym{
            if !xm||!ym{return false,false}
            return vpr.ScopedSourceQuantifiedProductEqual(x,y,func(l,r vpr.Node)(bool,bool){return sourceCauseNodeEqual(l,r,active)})
        }
        return sourceCauseQuantifierEqual(x,y,active)
    case *vpr.Trigger:
        y:=b.(*vpr.Trigger)
        xm,_:=vpr.ScopedSourceTriggerProductStatus(x);ym,_:=vpr.ScopedSourceTriggerProductStatus(y)
        if xm||ym{
            if !xm||!ym{return false,false}
            return vpr.ScopedSourceTriggerProductEqual(x,y,func(l,r vpr.Exp)(bool,bool){return sourceCauseNodeEqual(l,r,active)})
        }
        return sourceCauseExpSeqEqual(x.Exps(),y.Exps(),active)
    case *vpr.MagicWand:
        y:=b.(*vpr.MagicWand)
        same,known:=sourceCauseNodeEqual(x.Left(),y.Left(),active);if !known||!same{return same,known}
        return sourceCauseNodeEqual(x.Right(),y.Right(),active)
    case *vpr.Unfolding:
        y:=b.(*vpr.Unfolding)
        same,known:=sourceCauseNodeEqual(x.Acc(),y.Acc(),active);if !known||!same{return same,known}
        return sourceCauseNodeEqual(x.Body(),y.Body(),active)
    case *vpr.Applying:
        y:=b.(*vpr.Applying)
        same,known:=sourceCauseNodeEqual(x.Wand(),y.Wand(),active);if !known||!same{return same,known}
        return sourceCauseNodeEqual(x.Body(),y.Body(),active)
    case *vpr.PredicateAccess:
        y:=b.(*vpr.PredicateAccess)
        xm,ym:=vpr.ScopedSourcePredicateAccessVectorMarked(x),vpr.ScopedSourcePredicateAccessVectorMarked(y)
        if xm||ym{
            if !xm||!ym{return false,false}
            return vpr.ScopedSourcePredicateAccessEqual(x,y,func(a,b vpr.Exp)(bool,bool){return sourceCauseNodeEqual(a,b,active)})
        }
        // Unlike FuncApp, the actual predicate case product places
        // args BEFORE predicateName, not the reverse.
        same,known:=sourceCauseExpSeqEqual(x.Args(),y.Args(),active)
        if !same||!known{return same,known}
        return sourceCauseStringEqual(x.PredicateName(),y.PredicateName())
    case *vpr.CurrentPerm:
        return sourceCauseNodeEqual(x.Res(),b.(*vpr.CurrentPerm).Res(),active)
    case *vpr.TrueLit,*vpr.FalseLit,*vpr.FullPerm,*vpr.NoPerm,*vpr.WildcardPerm,*vpr.NullLit,*vpr.EpsilonPerm:return true,true
    case *vpr.IntLit:
        y:=b.(*vpr.IntLit)
        left,right:=x.I(),y.I()
        if left==nil||right==nil{return left==right,true}
        return left.Cmp(right)==0,true
    case *vpr.Result:
        return sourceCauseTypeEqual(x.Typ(),b.(*vpr.Result).Typ(),make(map[sourceCauseTypePair]bool))
    case *vpr.LocalVar:
        y:=b.(*vpr.LocalVar)
        same,known:=sourceCauseStringEqual(x.Name(),y.Name())
        if !same||!known{return same,known}
        return sourceCauseTypeEqual(x.Typ(),y.Typ(),make(map[sourceCauseTypePair]bool))
    case *vpr.Not:
        return sourceCauseNodeEqual(x.Exp(),b.(*vpr.Not).Exp(),active)
    case *vpr.Minus:
        return sourceCauseNodeEqual(x.Exp(),b.(*vpr.Minus).Exp(),active)
    case *vpr.LabelledOld:
        y:=b.(*vpr.LabelledOld)
        same,known:=sourceCauseNodeEqual(x.Exp(),y.Exp(),active)
        if !same||!known{return same,known}
        return sourceCauseStringEqual(x.OldLabel(),y.OldLabel())
    case *vpr.Old:
        y:=b.(*vpr.Old)
        return sourceCauseNodeEqual(x.Exp(),y.Exp(),active)
    case *vpr.Let:
        y:=b.(*vpr.Let)
        same,known:=sourceCauseNodeEqual(x.Variable(),y.Variable(),active)
        if !same||!known{return same,known}
        same,known=sourceCauseNodeEqual(x.Exp(),y.Exp(),active)
        if !same||!known{return same,known}
        return sourceCauseNodeEqual(x.Body(),y.Body(),active)
    case *vpr.CondExp:
        y:=b.(*vpr.CondExp)
        same,known:=sourceCauseNodeEqual(x.Cond(),y.Cond(),active)
        if !same||!known{return same,known}
        same,known=sourceCauseNodeEqual(x.Thn(),y.Thn(),active)
        if !same||!known{return same,known}
        return sourceCauseNodeEqual(x.Els(),y.Els(),active)
    case *vpr.Asserting:
        y:=b.(*vpr.Asserting)
        same,known:=sourceCauseNodeEqual(x.A(),y.A(),active)
        if !same||!known{return same,known}
        return sourceCauseNodeEqual(x.Body(),y.Body(),active)
    case *vpr.InhaleExhaleExp:
        y:=b.(*vpr.InhaleExhaleExp)
        same,known:=sourceCauseNodeEqual(x.In(),y.In(),active)
        if !same||!known{return same,known}
        return sourceCauseNodeEqual(x.Ex(),y.Ex(),active)
    case *vpr.PermMinus:
        return sourceCauseNodeEqual(x.Exp(),b.(*vpr.PermMinus).Exp(),active)
    case *vpr.FractionalPerm,*vpr.PermAdd,*vpr.PermSub,*vpr.PermMul,*vpr.IntPermMul,*vpr.PermDiv,*vpr.PermPermDiv,*vpr.PermLtCmp,*vpr.PermLeCmp,*vpr.PermGtCmp,*vpr.PermGeCmp,*vpr.Add,*vpr.Sub,*vpr.Mul,*vpr.Div,*vpr.Mod,*vpr.LtCmp,*vpr.LeCmp,*vpr.GtCmp,*vpr.GeCmp,*vpr.EqCmp,*vpr.NeCmp,*vpr.And,*vpr.Or,*vpr.Implies:
        // Only the explicitly admitted binary classes above have these
        // same two first-list getters. No general expression trait law.
        type binary interface{Left()vpr.Exp;Right()vpr.Exp}
        l,r:=a.(binary),b.(binary)
        same,known:=sourceCauseNodeEqual(l.Left(),r.Left(),active)
        if !same||!known{return same,known}
        return sourceCauseNodeEqual(l.Right(),r.Right(),active)
    }
    return false,false
}

// Actual Forall/Exists first-list field order: variables, triggers,
// body. Each source Seq projection has the same prior equal-length
// only restriction; never force derived scopedDecls/autoTrigger.
type sourceCauseQuantifier interface{
    Variables()[]*vpr.LocalVarDecl
    Triggers()[]*vpr.Trigger
    Exp()vpr.Exp
}
func sourceCauseQuantifierEqual(x,y sourceCauseQuantifier,active map[sourceCauseNodePair]bool)(bool,bool){
    // Called only on the two explicitly admitted concrete case classes.
    xs,ys:=x.Variables(),y.Variables()
    if len(xs)!=len(ys){return false,false}
    for i:=range xs{
        same,known:=sourceCauseNodeEqual(xs[i],ys[i],active)
        if !same||!known{return same,known}
    }
    xt,yt:=x.Triggers(),y.Triggers()
    if len(xt)!=len(yt){return false,false}
    for i:=range xt{
        same,known:=sourceCauseNodeEqual(xt[i],yt[i],active)
        if !same||!known{return same,known}
    }
    return sourceCauseNodeEqual(x.Exp(),y.Exp(),active)
}

// Exact existing admitted standard immutable Seq value comparison,
// now shared by the two named first-list application owners.
func sourceCauseExpSeqEqual(xs,ys []vpr.Exp,active map[sourceCauseNodePair]bool)(bool,bool){
    // Scala 2.13.18 Seq.scala853–863 checks both knownSize
    // before the iterator when available. Native slices do not
    // retain both source collection family/knownSize witnesses.
    // For unequal projected lengths fail closed BEFORE visiting
    // any element: no prefix-first or invented size-first answer.
    // Equal-length standard immutable source Seq comparisons
    // have the same admitted element order; never infer source
    // collection occurrence identity from a native backing slice.
    if len(xs)!=len(ys){return false,false}
    for i:=range xs{
        same,known:=sourceCauseNodeEqual(xs[i],ys[i],active)
        if !same||!known{return same,known}
    }
    return true,true
}

// Existing Gobra source-type key comparator delegates to its original owner.
type sourceCauseTypePair = vpr.SourceCauseTypePair
func sourceCauseTypeEqual(a,b vpr.Type,active map[sourceCauseTypePair]bool)(bool,bool){
    return vpr.SourceCauseTypeEqual(a,b,active)
}
