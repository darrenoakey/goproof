// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Actual Sanitizer.scala137–148 LocalVarDecl / LocalVar rewrite rule,
// Strategy.scala432–449,1126–1133 TopDown and Rule.execute, and actual
// Rewritable.scala40–43 lazy children / withChildren. Bounded selected
// leaf and pure Type products; no generic parent reconstruction.
package scalasilver

import (
    "math/big"
    "gobra-direct/viper/deps/scalachamp"
    vpr "gobra-direct/viper/silver"
)

type sourceSanitizerLocalRule uint8
const(
    sourceSanitizerUnmatched sourceSanitizerLocalRule=iota
    sourceSanitizerRename
    sourceSanitizerReplace
)

// The source PF tests rename before replacement. Rule.execute calls
// isDefinedAt then apply, so on a match dispatch the guards again.
// No merged contains/get or eager replacement demand.
func(c SourceOutlineInstantiationContext)localRule(n vpr.Node)(sourceSanitizerLocalRule,bool){
    switch x:=n.(type){
    case *vpr.LocalVarDecl:
        found,known:=c.renaming.Contains(x.Name())
        if !known{return 0,false}
        if found{return sourceSanitizerRename,true}
    case *vpr.LocalVar:
        found,known:=c.renaming.Contains(x.Name())
        if !known{return 0,false}
        if found{return sourceSanitizerRename,true}
        found,known=c.replacements.Contains(x.Name())
        if !known{return 0,false}
        if found{return sourceSanitizerReplace,true}
    case *vpr.TrueLit,*vpr.FalseLit,*vpr.FullPerm,*vpr.NoPerm,*vpr.WildcardPerm,*vpr.NullLit,*vpr.EpsilonPerm,*vpr.IntLit,*vpr.Field:
        // These concrete scalar products cannot match the Sanitizer
        // local rules; actual children are still demanded.
    default:return 0,false
    }
    return sourceSanitizerUnmatched,true
}

// Actual replacement c.copy(replacements=Map(),renaming=Map())
// calculateContext on retained LocalVar is the non-Scope source arm.
func(c SourceOutlineInstantiationContext)clearLocalMappings()(SourceOutlineInstantiationContext,bool){
    if c.names==nil{return SourceOutlineInstantiationContext{},false}
    replOps,known:=scalachamp.NewMapOps(c.names,SourceLocalVarSame)
    if !known{return SourceOutlineInstantiationContext{},false}
    repl,known:=scalachamp.EmptyMap(replOps,scalachamp.SmallMapFactory)
    if !known{return SourceOutlineInstantiationContext{},false}
    renamingOps,known:=scalachamp.NewMapOps(c.names,sourceOutlineStringSame)
    if !known{return SourceOutlineInstantiationContext{},false}
    renaming,known:=scalachamp.EmptyMap(renamingOps,scalachamp.SmallMapFactory)
    if !known{return SourceOutlineInstantiationContext{},false}
    return SourceOutlineInstantiationContext{c.names,c.scope,repl,renaming},true
}

// Only actual unchanged source occurrences can pass this withChildren
// equality projection. Strings here are the same retained child
// occurrence after identity rewrite, not independently created strings.
// Every non-scalar is a concrete admitted Type reference; unknown classes
// and native mutation fail closed, not structural pointer inequality.
func sourceSanitizerUnchangedChildren(n vpr.Node,mapped []any)bool{
    original:=n.Children() // repeat actual lazy field read at withChildren
    if len(original)!=len(mapped){return false}
    for i,v:=range original{
        switch x:=v.(type){
        case string:
            y,ok:=mapped[i].(string)
            if !ok{return false}
            same,known:=sourceCauseStringEqual(x,y)
            if !known||!same{return false}
        case *big.Int:
            y,ok:=mapped[i].(*big.Int)
            // Only the same actual retained child occurrence from
            // IntLit is admitted; numeric equality is BigInt value
            // equality, not inferred reference inequality.
            if !ok||x==nil||y==nil||x!=y||x.Cmp(y)!=0{return false}
        case vpr.Type:
            y,ok:=mapped[i].(vpr.Type)
            if !ok{return false}
            same,known:=SourceTypeSame(x,y)
            if !known||!same{return false}
        default:return false
        }
    }
    return true
}

// Actual Type first-list products with no Sanitizer rule match.
// TopDown demands each node's retained children even when unchanged;
// recurse in original product order and perform the withChildren comparison.
// No general Type Map/metadata traversal is asserted.
func sourceSanitizerTypeTopDown(t vpr.Type,active map[vpr.Node]bool)bool{
    if !sourceOutlineNodeAdmitted(t)||active[t]{return false}
    active[t]=true
    defer delete(active,t)
    f,known:=sourceMeasureTypeFieldsOf(t)
    if !known{return false}
    children:=t.Children()
    mapped:=make([]any,len(children))
    switch f.tag{
    case "Int","Bool","Perm","Ref","InternalType","Wand":
        if len(children)!=0{return false}
    case "TypeVar":
        if len(children)!=1{return false}
        name,ok:=children[0].(string)
        if !ok{return false}
        same,known:=sourceCauseStringEqual(name,f.name)
        if !known||!same{return false}
        mapped[0]=name
    case "SeqType","SetType","MultisetType","MapType":
        if len(children)!=len(f.children){return false}
        for i,ch:=range children{
            child,ok:=ch.(vpr.Type)
            if !ok{return false}
            same,known:=SourceTypeSame(child,f.children[i])
            if !known||!same||!sourceSanitizerTypeTopDown(child,active){return false}
            mapped[i]=child
        }
    default:return false
    }
    return sourceSanitizerUnchangedChildren(t,mapped)
}

func sourceSanitizerLocalChildren(n vpr.Node)bool{
    if !sourceOutlineNodeAdmitted(n){return false}
    var name string
    var typ vpr.Type
    switch x:=n.(type){
    case *vpr.LocalVar:name,typ=x.Name(),x.Typ()
    case *vpr.LocalVarDecl:name,typ=x.Name(),x.Typ()
    case *vpr.Field:name,typ=x.Name(),x.Typ()
    case *vpr.IntLit:
        // BigInt is neither Rewritable nor Iterable in the selected
        // Strategy case split. Keep the original scalar occurrence;
        // no copying, eager Typ, metadata demand, or arbitrary BigInt.
        children:=n.Children()
        if len(children)!=1{return false}
        child,ok:=children[0].(*big.Int)
        if !ok||child==nil||child!=x.I(){return false}
        return sourceSanitizerUnchangedChildren(n,[]any{child})
    case *vpr.TrueLit,*vpr.FalseLit,*vpr.FullPerm,*vpr.NoPerm,*vpr.WildcardPerm,*vpr.NullLit,*vpr.EpsilonPerm:
        children:=n.Children()
        if len(children)!=0{return false}
        // Source Rewritable.withChildren repeats the original retained
        // List read even when the first product list is empty.
        return sourceSanitizerUnchangedChildren(n,nil)
    default:return false
    }
    children:=n.Children()
    if len(children)!=2{return false}
    childName,ok:=children[0].(string)
    if !ok{return false}
    same,known:=sourceCauseStringEqual(childName,name)
    if !known||!same{return false}
    childType,ok:=children[1].(vpr.Type)
    if !ok{return false}
    same,known=SourceTypeSame(childType,typ)
    if !known||!same||!sourceSanitizerTypeTopDown(childType,map[vpr.Node]bool{n:true}){return false}
    return sourceSanitizerUnchangedChildren(n,[]any{childName,childType})
}

// Actual selected TopDown local leaf including replacement context.
// The children of the retained replacement (not the original node)
// are processed; no recursive rerun of the rule on the replacement root.
// Inner freshly allocated ancestor context is not observed by this rule.
func(c SourceOutlineInstantiationContext)rewriteLocalOccurrence(n vpr.Node)(vpr.Node,bool){
    if c.names==nil||!sourceOutlineNodeAdmitted(n){return nil,false}
    rule,known:=c.localRule(n)
    if !known{return nil,false}
    result:=n
    after:=c
    if rule!=sourceSanitizerUnmatched{
        applied,known:=c.localRule(n)
        if !known||applied!=rule{return nil,false}
        switch rule{
        case sourceSanitizerRename:
            switch x:=n.(type){
            case *vpr.LocalVarDecl:
                name,found,known:=c.renaming.Get(x.Name())
                if !found||!known{return nil,false}
                result=vpr.NewLocalVarDecl(name,x.Typ(),x.Pos(),x.Info(),x.ErrT())
            case *vpr.LocalVar:
                name,found,known:=c.renaming.Get(x.Name())
                if !found||!known{return nil,false}
                result=vpr.NewLocalVar(name,x.Typ(),x.Pos(),x.Info(),x.ErrT())
            default:return nil,false
            }
        case sourceSanitizerReplace:
            x,ok:=n.(*vpr.LocalVar)
            if !ok{return nil,false}
            replacement,found,known:=c.replacements.Get(x.Name())
            if !found||!known||!sourceOutlineNodeAdmitted(replacement){return nil,false}
            result=replacement
            after,known=c.clearLocalMappings()
            if !known{return nil,false}
        }
    }
    // The source context is retained through the rewrite of children.
    // The admitted children are only String and Type, and none of the
    // rule arms examines the context for those classes.
    if after.names==nil||!sourceSanitizerLocalChildren(result){return nil,false}
    return result,true
}

// Actual Strategy.execute invokes initProperties only for the changed
// root, not for each recursive child occurrence.
func(c SourceOutlineInstantiationContext)RewriteContractRoot(n vpr.Node)(vpr.Node,bool){
    return c.rewriteContractStrategyRoot(n,make(map[vpr.Node]bool))
}

// Each explicit Sanitizer rewrite call creates and executes its own
// source Strategy, so a changed root of that call initProperties now.
// Share only the technical malformed-cycle refusal across these calls;
// source ancestors/maps are still chosen independently by each call.
func(c SourceOutlineInstantiationContext)rewriteContractStrategyRoot(n vpr.Node,active map[vpr.Node]bool)(vpr.Node,bool){
    result,known:=c.rewriteContractOccurrence(n,active)
    if !known{return nil,false}
    if result!=n{result.InitProperties()}
    return result,true
}



// Known actual first-list compound products. Source Sanitizer has no
// rule arm on these classes; actual recursive children are demanded.
func sourceOutlineCompound(n vpr.Node)bool{
    switch n.(type){
    case *vpr.Not,*vpr.Minus,*vpr.And,*vpr.Or,*vpr.Implies,*vpr.Add,*vpr.Sub,*vpr.Mul,*vpr.Div,*vpr.Mod,*vpr.LtCmp,*vpr.LeCmp,*vpr.GtCmp,*vpr.GeCmp,*vpr.EqCmp,*vpr.NeCmp,*vpr.PermMinus,*vpr.FractionalPerm,*vpr.PermAdd,*vpr.PermSub,*vpr.PermMul,*vpr.IntPermMul,*vpr.PermDiv,*vpr.PermPermDiv,*vpr.PermLtCmp,*vpr.PermLeCmp,*vpr.PermGtCmp,*vpr.PermGeCmp,*vpr.FieldAccess,*vpr.CurrentPerm,*vpr.Old,*vpr.CondExp,*vpr.Asserting,*vpr.InhaleExhaleExp,*vpr.Let:return true
    default:return false
    }
}

// Read actual retained children once, then validate correspondence
// with the known concrete product fields. This does not reconstruct or
// compare different source trees by native pointer inequality.
func sourceOutlineCompoundChildren(n vpr.Node)([]vpr.Node,bool){
    if !sourceOutlineNodeAdmitted(n){return nil,false}
    children:=n.Children()
    var fields []vpr.Node
    switch x:=n.(type){
    case *vpr.Not:fields=[]vpr.Node{x.Exp()}
    case *vpr.Minus:fields=[]vpr.Node{x.Exp()}
    case *vpr.And:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.Or:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.Implies:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.Add:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.Sub:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.Mul:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.Div:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.Mod:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.LtCmp:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.LeCmp:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.GtCmp:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.GeCmp:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.EqCmp:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.NeCmp:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.PermMinus:fields=[]vpr.Node{x.Exp()}
    case *vpr.FractionalPerm:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.PermAdd:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.PermSub:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.PermMul:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.IntPermMul:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.PermDiv:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.PermPermDiv:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.PermLtCmp:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.PermLeCmp:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.PermGtCmp:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.PermGeCmp:fields=[]vpr.Node{x.Left(),x.Right()}
    case *vpr.Old:fields=[]vpr.Node{x.Exp()}
    case *vpr.CondExp:fields=[]vpr.Node{x.Cond(),x.Thn(),x.Els()}
    case *vpr.Let:fields=[]vpr.Node{x.Variable(),x.Exp(),x.Body()}
    case *vpr.Asserting:fields=[]vpr.Node{x.A(),x.Body()}
    case *vpr.InhaleExhaleExp:fields=[]vpr.Node{x.In(),x.Ex()}
    case *vpr.Assert:fields=[]vpr.Node{x.Exp()}
    case *vpr.Assume:fields=[]vpr.Node{x.Exp()}
    case *vpr.Inhale:fields=[]vpr.Node{x.Exp()}
    case *vpr.Exhale:fields=[]vpr.Node{x.Exp()}
    case *vpr.LocalVarAssign:fields=[]vpr.Node{x.Lhs(),x.Rhs()}
    case *vpr.FieldAssign:fields=[]vpr.Node{x.Lhs(),x.Rhs()}
    case *vpr.If:fields=[]vpr.Node{x.Cond(),x.Thn(),x.Els()}
    case *vpr.FieldAccess:fields=[]vpr.Node{x.Rcv(),x.Field()}
    case *vpr.CurrentPerm:fields=[]vpr.Node{x.Res()}
    default:return nil,false
    }
    if len(children)!=len(fields){return nil,false}
    for i,ch:=range children{
        e,ok:=ch.(vpr.Node)
        if !ok||!sourceOutlineNodeAdmitted(e)||e!=fields[i]{return nil,false}
    }
    return fields,true
}

// Actual Rewritable.withChildren first compares the original retained
// List with the completed mapped List. Source case-class equality
// is used in order. Known false is distinct from technical unknown.
func sourceOutlineCompoundComparison(n vpr.Node,mapped []vpr.Node)(bool,bool){
    original:=n.Children()
    if len(original)!=len(mapped){return false,false}
    for i,ch:=range original{
        e,ok:=ch.(vpr.Node)
        if !ok||!sourceOutlineNodeAdmitted(e)||!sourceOutlineNodeAdmitted(mapped[i]){return false,false}
        same,known:=SourceCauseNodeEqual(e,mapped[i])
        if !known||!same{return same,known}
    }
    return true,true
}

func(c SourceOutlineInstantiationContext)rewriteContractOccurrence(n vpr.Node,active map[vpr.Node]bool)(vpr.Node,bool){
    if c.names==nil||!sourceOutlineNodeAdmitted(n)||active[n]{return nil,false}
    active[n]=true
    defer delete(active,n)
    if let,ok:=n.(*vpr.Let);ok{return c.rewriteContractLet(let,active)}
    if q,ok:=n.(vpr.QuantifiedExp);ok{
        marked,known:=vpr.ScopedSourceQuantifiedProductStatus(q)
        if !marked||!known{return nil,false}
        // Actual total quantifier rule keeps this node and changes
        // context once, then recurses independently on all children.
        prefix,binder,known:=c.RootBinderPrefix(q);if !known||!binder{return nil,false}
        inner,known:=prefix.CompleteContext();if !known{return nil,false}
        return vpr.ScopedSourceRewriteQuantifierChildren(q,func(child vpr.Node)(vpr.Node,bool){
            return inner.rewriteContractOccurrence(child,active)
        },SourceCauseNodeEqual)
    }
    if t,ok:=n.(*vpr.Trigger);ok{
        marked,known:=vpr.ScopedSourceTriggerProductStatus(t);if !marked||!known{return nil,false}
        return vpr.ScopedSourceRewriteTriggerChildren(t,func(child vpr.Exp)(vpr.Exp,bool){
            next,known:=c.rewriteContractOccurrence(child,active);if !known{return nil,false}
            exp,ok:=next.(vpr.Exp);return exp,ok
        },func(a,b vpr.Exp)(bool,bool){return SourceCauseNodeEqual(a,b)})
    }
    if loc,ok:=n.(*vpr.PredicateAccess);ok{
        return sourceOutlineMapPredicateAccess(loc,func(child vpr.Node)(vpr.Node,bool){return c.rewriteContractOccurrence(child,active)})
    }
    if pap,ok:=n.(*vpr.PredicateAccessPredicate);ok{
        return sourceOutlineMapPredicateAccessPredicate(pap,func(child vpr.Node)(vpr.Node,bool){return c.rewriteContractOccurrence(child,active)})
    }
    if app,ok:=n.(*vpr.FuncApp);ok{
        return sourceOutlineMapFuncApp(app,func(child vpr.Node)(vpr.Node,bool){
            return c.rewriteContractOccurrence(child,active)
        })
    }
    if app,ok:=n.(*vpr.DomainFuncApp);ok{
        return sourceOutlineMapDomainApp(app,func(child vpr.Node)(vpr.Node,bool){return c.rewriteContractOccurrence(child,active)})
    }
    if predicate,ok:=n.(*vpr.FieldAccessPredicate);ok{
        // Actual unmatched Sanitizer TopDown product under same
        // context; recurse with the original selected child strategy.
        return sourceOutlineMapFieldAccessPredicate(predicate,func(child vpr.Node)(vpr.Node,bool){
            return c.rewriteContractOccurrence(child,active)
        })
    }
    if !sourceOutlineCompound(n){return c.rewriteLocalOccurrence(n)}
    // Unmatched root, same actual relevant Context maps; none of the
    // admitted nonbinder rule arms examines the ancestor stack.
    children,known:=sourceOutlineCompoundChildren(n)
    if !known{return nil,false}
    mapped:=make([]vpr.Node,len(children))
    for i,ch:=range children{
        child,known:=c.rewriteContractOccurrence(ch,active)
        if !known{return nil,false}
        mapped[i]=child
    }
    // Check only after the complete actual child map. No early refusal
    // merely because a child became a different retained occurrence.
    same,known:=sourceOutlineCompoundComparison(n,mapped)
    if !known{return nil,false}
    if same{return n,true}
    // Exact selected constructor/metadata order on known changed list.
    // The Strategy root alone performs the later InitProperties.
    exp,ok:=n.(vpr.Exp)
    if !ok{return nil,false}
    rebuilt,known:=vpr.ScopedSourceRebuildContractCompound(exp,mapped)
    return rebuilt,known
}

// Actual Sanitizer.scala128–132: type-pattern rule, calculateContext,
// three separately executed child strategies in source argument order,
// and fresh Let even if no child changed. The bound exp uses outer c.
// The strategy's Let recurseFunc maps its actual children unchanged,
// then withChildren compares the complete retained List. Not a generic
// scope or quantifier rewrite.
func(c SourceOutlineInstantiationContext)rewriteContractLet(let *vpr.Let,active map[vpr.Node]bool)(vpr.Node,bool){
    prefix,binder,known:=c.RootBinderPrefix(let)
    if !known||!binder{return nil,false}
    inner,known:=prefix.CompleteContext()
    if !known{return nil,false}
    variableNode,known:=inner.rewriteContractStrategyRoot(let.Variable(),active)
    if !known{return nil,false}
    variable,ok:=variableNode.(*vpr.LocalVarDecl)
    if !ok{return nil,false}
    expNode,known:=c.rewriteContractStrategyRoot(let.Exp(),active)
    if !known{return nil,false}
    exp,ok:=expNode.(vpr.Exp)
    if !ok{return nil,false}
    bodyNode,known:=inner.rewriteContractStrategyRoot(let.Body(),active)
    if !known{return nil,false}
    body,ok:=bodyNode.(vpr.Exp)
    if !ok{return nil,false}
    // Original explicit constructor reads metadata after all three
    // child rewrites; NewLet evaluates actual body.Typ then scopedDecls.
    rewritten:=vpr.NewLet(variable,exp,body,let.Pos(),let.Info(),let.ErrT())
    // recurseFunc returns Nil for actual Let; allowedToRecurse List
    // toSet is canonical empty and every child is retained unmodified.
    children,known:=sourceOutlineCompoundChildren(rewritten)
    if !known{return nil,false}
    same,known:=sourceOutlineCompoundComparison(rewritten,children)
    if !known||!same{return nil,false}
    return rewritten,true
}

// Actual selected contract root classes only; unqualified general
// expression products still fail the caller's technical gate.
func SourceOutlineContractRootAdmitted(root vpr.Exp)bool{
    if q,ok:=root.(vpr.QuantifiedExp);ok{
        marked,known:=vpr.ScopedSourceQuantifiedProductStatus(q)
        return marked&&known&&sourceOutlineNodeAdmitted(q)
    }
    switch root.(type){
    case *vpr.LocalVar,*vpr.TrueLit,*vpr.FalseLit,*vpr.FullPerm,*vpr.NoPerm,*vpr.WildcardPerm,*vpr.NullLit,*vpr.EpsilonPerm,*vpr.IntLit,*vpr.FieldAccessPredicate,*vpr.FuncApp,*vpr.DomainFuncApp,*vpr.PredicateAccess,*vpr.PredicateAccessPredicate:
        return sourceOutlineNodeAdmitted(root)
    default:return sourceOutlineCompound(root)&&sourceOutlineNodeAdmitted(root)
    }
}

// Actual original postcondition Innermost strategy. Its only matching
// rule is LabelledOld; successful match substitutes arguments/formals,
// constructs Old and returns without descending into that new node.
// Unmatched selected products recurse and compare the full mapped List.
// A nil domain is the prior selected unmatched-only path.
func sourceOutlineBodyTransformStmt(n vpr.Node)bool{
    switch n.(type){
    case *vpr.Assert,*vpr.Assume,*vpr.Inhale,*vpr.Exhale,*vpr.LocalVarAssign,*vpr.FieldAssign:return true
    default:return false
    }
}
func sourceOutlineTransformOccurrence(root vpr.Node,active map[vpr.Node]bool,
    domain *SourceOutlineLocalVarCollections,arguments,formals []*vpr.LocalVar,body bool)(vpr.Node,bool){
    if !sourceOutlineNodeAdmitted(root)||active[root]{return nil,false}
    if body{
        if seqn,ok:=root.(*vpr.Seqn);ok{
            if vpr.ScopedSourceMethodBackAssignmentsMarked(seqn){return sourceOutlineTransformBackAssignments(seqn,active)}
            return sourceOutlineTransformWriterSeqn(seqn,active)
        }
        if call,ok:=root.(*vpr.MethodCall);ok{return sourceOutlineTransformMethodCall(call,active)}
        if stmt,ok:=root.(*vpr.If);ok{return sourceOutlineTransformIf(stmt,active)}
        if stmt,ok:=root.(*vpr.While);ok{return sourceOutlineTransformWhile(stmt,active)}
        if stmt,ok:=root.(*vpr.Label);ok{
            if !vpr.ScopedSourceControlLabelBound(stmt){return nil,false}
            // Actual unmatched Label(name, Nil) product. The constructor
            // records source Nil, not generic native slice equality.
            children:=stmt.Children()
            if len(children)!=2{return nil,false}
            name,ok:=children[0].(string)
            if !ok{return nil,false}
            same,known:=sourceCauseStringEqual(name,stmt.Name())
            if !known||!same{return nil,false}
            invs,ok:=children[1].([]vpr.Exp)
            if !ok||invs!=nil{return nil,false}
            // Nil.map returns canonical Nil without invoking the rule.
            // Rewritable.withChildren demands the same retained List
            // again and compares in first-list order, no reconstruction.
            retained:=stmt.Children()
            if len(retained)!=2{return nil,false}
            actual,ok:=retained[0].(string)
            if !ok{return nil,false}
            same,known=sourceCauseStringEqual(actual,name)
            if !known||!same{return nil,false}
            actualInvs,ok:=retained[1].([]vpr.Exp)
            if !ok||actualInvs!=nil{return nil,false}
            return stmt,true
        }
        if stmt,ok:=root.(*vpr.Goto);ok{
            // Actual Goto(target) source product; rule unmatched.
            // Demand the retained scalar target child then the original
            // withChildren comparison, no label resolution or execution.
            children:=stmt.Children()
            if len(children)!=1{return nil,false}
            target,ok:=children[0].(string)
            if !ok{return nil,false}
            same,known:=sourceCauseStringEqual(target,stmt.Target())
            if !known||!same||!sourceSanitizerUnchangedChildren(stmt,[]any{target}){return nil,false}
            return stmt,true
        }
    }
    if lold,ok:=root.(*vpr.LabelledOld);ok{
        // OutlinesImpl87 body rule uses the actual Exp unchanged;
        // it does NOT invoke the postcondition substitution.
        if body{
            exp:=lold.Exp()
            if !sourceOutlineNodeAdmitted(exp){return nil,false}
            return vpr.NewOld(exp,lold.Pos(),lold.Info(),lold.ErrT()),true
        }
        if domain==nil{return nil,false}
        // Source matched rule is a type pattern, not an extractor;
        // Exp is read only when evaluating the source subst call.
        replaced,known:=domain.InstantiateContractRoot(lold.Exp(),arguments,formals)
        if !known{return nil,false}
        return vpr.NewOld(replaced,lold.Pos(),lold.Info(),lold.ErrT()),true
    }
    switch root.(type){
    case *vpr.Field,*vpr.LocalVarDecl,*vpr.Trigger:
        // Actual Field/Let declaration and marked Trigger children, not expression roots.
    default:
        if !(body&&sourceOutlineBodyTransformStmt(root)){
            exp,ok:=root.(vpr.Exp)
            if !ok||!SourceOutlineContractRootAdmitted(exp){return nil,false}
        }
    }
    active[root]=true
    defer delete(active,root)
    if q,ok:=root.(vpr.QuantifiedExp);ok{
        marked,known:=vpr.ScopedSourceQuantifiedProductStatus(q);if !marked||!known{return nil,false}
        return vpr.ScopedSourceRewriteQuantifierChildren(q,func(child vpr.Node)(vpr.Node,bool){
            return sourceOutlineTransformOccurrence(child,active,domain,arguments,formals,body)
        },SourceCauseNodeEqual)
    }
    if t,ok:=root.(*vpr.Trigger);ok{
        marked,known:=vpr.ScopedSourceTriggerProductStatus(t);if !marked||!known{return nil,false}
        return vpr.ScopedSourceRewriteTriggerChildren(t,func(child vpr.Exp)(vpr.Exp,bool){
            next,known:=sourceOutlineTransformOccurrence(child,active,domain,arguments,formals,body);if !known{return nil,false}
            exp,ok:=next.(vpr.Exp);return exp,ok
        },func(a,b vpr.Exp)(bool,bool){return SourceCauseNodeEqual(a,b)})
    }
    if loc,ok:=root.(*vpr.PredicateAccess);ok{
        return sourceOutlineMapPredicateAccess(loc,func(child vpr.Node)(vpr.Node,bool){return sourceOutlineTransformOccurrence(child,active,domain,arguments,formals,body)})
    }
    if pap,ok:=root.(*vpr.PredicateAccessPredicate);ok{
        return sourceOutlineMapPredicateAccessPredicate(pap,func(child vpr.Node)(vpr.Node,bool){return sourceOutlineTransformOccurrence(child,active,domain,arguments,formals,body)})
    }
    if app,ok:=root.(*vpr.FuncApp);ok{
        return sourceOutlineMapFuncApp(app,func(child vpr.Node)(vpr.Node,bool){
            return sourceOutlineTransformOccurrence(child,active,domain,arguments,formals,body)
        })
    }
    if app,ok:=root.(*vpr.DomainFuncApp);ok{
        return sourceOutlineMapDomainApp(app,func(child vpr.Node)(vpr.Node,bool){return sourceOutlineTransformOccurrence(child,active,domain,arguments,formals,body)})
    }
    if predicate,ok:=root.(*vpr.FieldAccessPredicate);ok{
        // Actual unmatched Outline Innermost product; preserve the
        // original body/post LabelledOld rule and argument/formal context.
        return sourceOutlineMapFieldAccessPredicate(predicate,func(child vpr.Node)(vpr.Node,bool){
            return sourceOutlineTransformOccurrence(child,active,domain,arguments,formals,body)
        })
    }
    if !sourceOutlineCompound(root)&&!(body&&sourceOutlineBodyTransformStmt(root)){
        if !sourceSanitizerLocalChildren(root){return nil,false}
        return root,true
    }
    children,known:=sourceOutlineCompoundChildren(root)
    if !known{return nil,false}
    mapped:=make([]vpr.Node,len(children))
    for i,ch:=range children{
        mapped[i],known=sourceOutlineTransformOccurrence(ch,active,domain,arguments,formals,body)
        if !known{return nil,false}
    }
    same,known:=sourceOutlineCompoundComparison(root,mapped)
    if !known{return nil,false}
    if same{return root,true}
    // Source changed unmatched parent uses actual withChildren mirror
    // with original metadata; only selected concrete expression
    // constructors and typed product lists are admitted.
    if body&&sourceOutlineBodyTransformStmt(root){
        stmt,ok:=root.(vpr.Stmt)
        if !ok{return nil,false}
        return vpr.ScopedSourceRebuildOutlineStmt(stmt,mapped)
    }
    exp,ok:=root.(vpr.Exp)
    if !ok{return nil,false}
    return vpr.ScopedSourceRebuildContractCompound(exp,mapped)
}
func SourceOutlineTransformUnmatchedContract(root vpr.Exp)(vpr.Exp,bool){
    result,known:=sourceOutlineTransformOccurrence(root,make(map[vpr.Node]bool),nil,nil,nil,false)
    if !known{return nil,false}
    if result!=root{result.InitProperties()}
    exp,ok:=result.(vpr.Exp)
    return exp,ok
}

// Actual e.transform in OutlinesImpl.scala93 with the same retained
// LocalVar collection domain and argument/formal vectors. Only the
// outer changed strategy root InitProperties after all recursive work.
func(d *SourceOutlineLocalVarCollections)TransformPostContract(root vpr.Exp,arguments,formals []*vpr.LocalVar)(vpr.Exp,bool){
    if d==nil||d.ops==nil{return nil,false}
    result,known:=sourceOutlineTransformOccurrence(root,make(map[vpr.Node]bool),d,arguments,formals,false)
    if !known{return nil,false}
    if result!=root{result.InitProperties()}
    exp,ok:=result.(vpr.Exp)
    return exp,ok
}

// Actual selected body.transform root is the retained MemberLevel.block
// Seqn, not a raw statement shortcut. Source rule is unmatched at Seqn,
// then maps its two first-list Vector products in source order. The
// singleton contains the actual fixed Stmt or retained CodeSum local/code
// wrapper; each declaration Vector maps selected retained LocalVarDecl.
// Only the changed strategy root
// gets InitProperties after source withChildren comparison/rebuild.
func SourceOutlineTransformBody(root vpr.Stmt)(vpr.Stmt,bool){
    seqn,ok:=root.(*vpr.Seqn)
    if !ok||!sourceOutlineNodeAdmitted(seqn)||!vpr.ScopedSourceOutlineMemberBlockAdmitted(seqn){return nil,false}
    result,known:=sourceOutlineTransformWriterSeqn(seqn,make(map[vpr.Node]bool))
    if !known{return nil,false}
    if result!=root{result.InitProperties()}
    stmt,ok:=result.(vpr.Stmt)
    return stmt,ok
}

// Actual recursive selected Seqn source product. A nested CodeSum
// local or code wrapper has its own distinct retained vectors; no nested
// strategy root InitProperties, only outer original transform root.
func sourceOutlineTransformWriterSeqn(seqn *vpr.Seqn,active map[vpr.Node]bool)(vpr.Node,bool){
    if active[seqn]{return nil,false}
    active[seqn]=true
    defer delete(active,seqn)
    product,children,known:=vpr.ScopedSourceOutlineReadWriterSeqn(seqn)
    if !known{return nil,false}
    mapping,known:=product.BeginStatements()
    if !known{return nil,false}
    for _,child:=range children{
        result,known:=sourceOutlineTransformOccurrence(child,active,nil,nil,nil,true)
        if !known{return nil,false}
        stmt,ok:=result.(vpr.Stmt)
        if !ok||!mapping.Add(stmt){return nil,false}
    }
    mapped,known:=mapping.Result()
    if !known{return nil,false}
    declarations,known:=mapped.DeclarationInputs()
    if !known{return nil,false}
    mappedDecls:=make([]vpr.Declaration,len(declarations))
    for i,decl:=range declarations{
        result,known:=sourceOutlineTransformOccurrence(decl,active,nil,nil,nil,true)
        if !known{return nil,false}
        rewritten,ok:=result.(vpr.Declaration)
        if !ok{return nil,false}
        mappedDecls[i]=rewritten
    }
    mapped,known=mapped.MapDeclarations(mappedDecls)
    if !known{return nil,false}
    original,transformed,known:=mapped.ComparisonChildren()
    if !known{return nil,false}
    if len(original)!=len(transformed){return nil,false}
    same:=true
    for i,stmt:=range original{
        same,known=sourceOutlineWriterStmtEqual(stmt,transformed[i])
        if !known{return nil,false}
        if !same{break}
    }
    if same{
        same,known=mapped.DeclarationsEqual()
        if !known{return nil,false}
        if same{return seqn,true}
    }
    rebuilt,known:=mapped.RebuildChanged()
    if !known{return nil,false}
    return rebuilt,true
}

// Actual selected If unmatched rule: first-list condition, then and
// else branch products. Recursive child mapping precedes structural
// withChildren equality, then actual selected mirror/metadata rebuild
// only on known false. No nested strategy InitProperties.
func sourceOutlineTransformIf(stmt *vpr.If,active map[vpr.Node]bool)(vpr.Node,bool){
    if !vpr.ScopedSourceControlIfAdmitted(stmt)||active[stmt]{return nil,false}
    active[stmt]=true
    defer delete(active,stmt)
    children,known:=sourceOutlineCompoundChildren(stmt)
    if !known{return nil,false}
    mapped:=make([]vpr.Node,len(children))
    for i,ch:=range children{
        mapped[i],known=sourceOutlineTransformOccurrence(ch,active,nil,nil,nil,true)
        if !known{return nil,false}
    }
    original:=stmt.Children()
    if len(original)!=3||len(mapped)!=3{return nil,false}
    same:=true
    for i,ch:=range original{
        n,ok:=ch.(vpr.Node)
        if !ok{return nil,false}
        if i==0{
            same,known=SourceCauseNodeEqual(n,mapped[i])
        }else{
            a,aok:=n.(*vpr.Seqn);b,bok:=mapped[i].(*vpr.Seqn)
            if !aok||!bok{return nil,false}
            same,known=sourceOutlineWriterStmtEqual(a,b)
        }
        if !known{return nil,false}
        if !same{break}
    }
    if same{return stmt,true}
    return vpr.ScopedSourceRebuildOutlineStmt(stmt,mapped)
}

// Actual unmatched While source strategy product. Cond, invariant
// Vector.map, body in order; then repeated original Children source
// List equality short-circuits each later field. Only known changed
// first-list rebuild; nested strategy has no InitProperties.
func sourceOutlineTransformWhile(stmt *vpr.While,active map[vpr.Node]bool)(vpr.Node,bool){
    if !vpr.ScopedSourceControlWhileAdmitted(stmt)||active[stmt]{return nil,false}
    active[stmt]=true
    defer delete(active,stmt)
    cond,invariants,body,known:=vpr.ScopedSourceControlWhileReadChildren(stmt)
    if !known{return nil,false}
    mapped,known:=sourceOutlineTransformOccurrence(cond,active,nil,nil,nil,true)
    if !known{return nil,false}
    mappedCond,ok:=mapped.(vpr.Exp)
    if !ok{return nil,false}
    mappedInvariants,known:=invariants.Map(func(e vpr.Exp)(vpr.Exp,bool){
        result,known:=sourceOutlineTransformOccurrence(e,active,nil,nil,nil,true)
        if !known{return nil,false}
        exp,ok:=result.(vpr.Exp);return exp,ok
    })
    if !known{return nil,false}
    mapped,known=sourceOutlineTransformOccurrence(body,active,nil,nil,nil,true)
    if !known{return nil,false}
    mappedBody,ok:=mapped.(*vpr.Seqn)
    if !ok{return nil,false}
    retained:=stmt.Children()
    if len(retained)!=3{return nil,false}
    originalCond,ok:=retained[0].(vpr.Exp)
    if !ok{return nil,false}
    same,known:=SourceCauseNodeEqual(originalCond,mappedCond)
    if !known{return nil,false}
    if same{
        originalInvs,ok:=retained[1].([]vpr.Exp)
        if !ok||!invariants.Matches(originalInvs){return nil,false}
        same,known=invariants.Equal(mappedInvariants,func(a,b vpr.Exp)(bool,bool){return SourceCauseNodeEqual(a,b)})
        if !known{return nil,false}
    }
    if same{
        originalBody,ok:=retained[2].(*vpr.Seqn)
        if !ok{return nil,false}
        same,known=sourceOutlineWriterStmtEqual(originalBody,mappedBody)
        if !known{return nil,false}
    }
    if same{return stmt,true}
    return vpr.ScopedSourceRebuildControlWhile(stmt,mappedCond,mappedInvariants,mappedBody)
}

// Actual Seqn case-class equality on two retained selected writer
// products. Compare actual statement Vector first, then actual
// declaration Vector. Known source occurrence identity short circuits
// only after validating both retained concrete owners.
type sourceOutlineStmtPair struct{a,b vpr.Stmt}
func sourceOutlineWriterStmtEqual(original,transformed vpr.Stmt)(bool,bool){
    return sourceOutlineWriterStmtEqualActive(original,transformed,make(map[sourceOutlineStmtPair]bool))
}
func sourceOutlineWriterStmtEqualActive(original,transformed vpr.Stmt,active map[sourceOutlineStmtPair]bool)(bool,bool){
    // Actual selected While first-list cond, retained invariant Vec,
    // then body. Distinct equality is structural, no outer alias test.
    aw,aWhile:=original.(*vpr.While)
    bw,bWhile:=transformed.(*vpr.While)
    if aWhile||bWhile{
        if !aWhile||!bWhile{return false,false}
        ac,ai,ab,known:=vpr.ScopedSourceControlWhileFields(aw)
        if !known{return false,false}
        bc,bi,bb,known:=vpr.ScopedSourceControlWhileFields(bw)
        if !known{return false,false}
        if aw==bw{return true,true}
        pair:=sourceOutlineStmtPair{original,transformed}
        if active[pair]{return false,false}
        active[pair]=true
        defer delete(active,pair)
        same,known:=SourceCauseNodeEqual(ac,bc)
        if !known||!same{return same,known}
        same,known=ai.Equal(bi,func(a,b vpr.Exp)(bool,bool){return SourceCauseNodeEqual(a,b)})
        if !known||!same{return same,known}
        return sourceOutlineWriterStmtEqualActive(ab,bb,active)
    }
    // Actual selected Label(name, Nil) equality; only the retained
    // canonical Nil producer is admitted, never arbitrary invariants.
    al,aLabel:=original.(*vpr.Label)
    bl,bLabel:=transformed.(*vpr.Label)
    if aLabel||bLabel{
        if !aLabel||!bLabel||!vpr.ScopedSourceControlLabelBound(al)||!vpr.ScopedSourceControlLabelBound(bl){return false,false}
        if al==bl{return true,true}
        // The second first-list field is the same canonical Nil.
        return sourceCauseStringEqual(al.Name(),bl.Name())
    }
    // Actual selected Goto case-class first list contains only target.
    ag,aGoto:=original.(*vpr.Goto)
    bg,bGoto:=transformed.(*vpr.Goto)
    if aGoto||bGoto{
        if !aGoto||!bGoto||!sourceOutlineNodeAdmitted(ag)||!sourceOutlineNodeAdmitted(bg){return false,false}
        if ag==bg{return true,true}
        return sourceCauseStringEqual(ag.Target(),bg.Target())
    }
    // Actual If product equality cond, thn, els with distinct selected
    // branch sequence witnesses. Concrete source owner before identity.
    ai,aIf:=original.(*vpr.If)
    bi,bIf:=transformed.(*vpr.If)
    if aIf||bIf{
        if !aIf||!bIf||!vpr.ScopedSourceControlIfAdmitted(ai)||!vpr.ScopedSourceControlIfAdmitted(bi){return false,false}
        if ai==bi{return true,true}
        pair:=sourceOutlineStmtPair{original,transformed}
        if active[pair]{return false,false}
        active[pair]=true
        defer delete(active,pair)
        same,known:=SourceCauseNodeEqual(ai.Cond(),bi.Cond())
        if !known||!same{return same,known}
        same,known=sourceOutlineWriterStmtEqualActive(ai.Thn(),bi.Thn(),active)
        if !known||!same{return same,known}
        return sourceOutlineWriterStmtEqualActive(ai.Els(),bi.Els(),active)
    }
    a,aSeqn:=original.(*vpr.Seqn)
    b,bSeqn:=transformed.(*vpr.Seqn)
    if !aSeqn&&!bSeqn{return SourceCauseNodeEqual(original,transformed)}
    if !aSeqn||!bSeqn{return false,false}
    am,bm:=vpr.ScopedSourceMethodBackAssignmentsMarked(a),vpr.ScopedSourceMethodBackAssignmentsMarked(b)
    if am||bm{
        if !am||!bm{return false,false}
        return sourceOutlineBackAssignmentEqual(a,b,active)
    }
    as,ad,known:=vpr.ScopedSourceOutlineWriterSeqnFields(a)
    if !known{return false,false}
    bs,bd,known:=vpr.ScopedSourceOutlineWriterSeqnFields(b)
    if !known{return false,false}
    if a==b{return true,true}
    pair:=sourceOutlineStmtPair{original,transformed}
    if active[pair]{return false,false}
    active[pair]=true
    defer delete(active,pair)
    if len(as)!=len(bs){return false,true}
    for i,stmt:=range as{
        same,known:=sourceOutlineWriterStmtEqualActive(stmt,bs[i],active)
        if !known||!same{return same,known}
    }
    // Both actual Vector classes have knownSize; size mismatch is
    // known false before any element comparison.
    if len(ad)!=len(bd){return false,true}
    for i,d:=range ad{
        // Source Seqn first-list declaration Vector may contain actual
        // source-owned Global Labels as well as LocalVarDecls. Same
        // selected Label product law as its Stmt occurrence; no generic
        // SourceCauseNodeEqual fallback for a Label.
        l,leftLabel:=d.(*vpr.Label)
        rr,rightLabel:=bd[i].(*vpr.Label)
        var same,known bool
        if leftLabel||rightLabel{
            if !leftLabel||!rightLabel{return false,false}
            same,known=sourceOutlineWriterStmtEqualActive(l,rr,active)
        }else{
            same,known=SourceCauseNodeEqual(d,bd[i])
        }
        if !known||!same{return same,known}
    }
    return true,true
}

// Actual instantiateVariables call for one admitted expression;
// new source context every time, in the caller's original order.
func(d *SourceOutlineLocalVarCollections)InstantiateContractRoot(exp vpr.Exp,variables,values []*vpr.LocalVar)(vpr.Exp,bool){
    if !SourceOutlineContractRootAdmitted(exp){return nil,false}
    c,known:=d.InstantiationPrefix(exp,variables,values)
    if !known{return nil,false}
    rewritten,known:=c.RewriteContractRoot(exp)
    if !known{return nil,false}
    result,ok:=rewritten.(vpr.Exp)
    return result,ok
}
