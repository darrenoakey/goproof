// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Actual Silver Ast.scala160–162, Strategy.scala507–557 Innermost,
// Rule.execute/selectStrat and Rewritable.scala40–94. Scoped selected
// finite concrete Exp products, not a general Scala reflection mirror.
package scalasilver

import (
    "reflect"
    "gobra-direct/viper/rt"
    "gobra-direct/viper/deps/scalachamp"
    vpr "gobra-direct/viper/silver"
)

// Actual retained pointer occurrence for source reference equality. An
// arbitrary copied native carrier is not a constructor owner.
func sourceGoCallOwnedOccurrence(n vpr.Node)bool{
    v:=reflect.ValueOf(n)
    if !v.IsValid()||v.Kind()!=reflect.Pointer||v.IsNil(){return false}
    o,ok:=n.(interface{Self()any});if !ok{return false}
    w:=reflect.ValueOf(o.Self())
    return w.IsValid()&&w.Type()==v.Type()&&!w.IsNil()&&w.Pointer()==v.Pointer()
}

// Actual older compound first-list children may now contain any of
// the newly admitted fixed collection expressions. Read the actual lazy
// list before validating correspondence to deferred declared getters.
// The previous Outline-only reader intentionally has a narrower domain.
func sourceGoCallCompoundChildren(n vpr.Node)([]vpr.Node,bool){
    getters,known:=sourceGoCallProductGetters(n)
    if !known{return nil,false}
    retained:=n.Children()
    if len(retained)!=len(getters){return nil,false}
    out:=make([]vpr.Node,len(retained))
    for i,v:=range retained{
        child,ok:=v.(vpr.Node)
        if !ok||!sourceGoCallNodeAdmitted(child)||child!=getters[i](){return nil,false}
        out[i]=child
    }
    return out,true
}
func sourceGoCallCompoundChildrenEqual(n vpr.Node,mapped []vpr.Node)(bool,bool){
    retained:=n.Children()
    if len(retained)!=len(mapped){return false,false}
    for i,v:=range retained{
        child,ok:=v.(vpr.Node);if !ok{return false,false}
        same,known:=sourceGoCallProductEqual(child,mapped[i],make(map[sourceGoCallProductPair]bool))
        if !known||!same{return same,known}
    }
    return true,true
}

// Actual selected Innermost traversal shared by the two original
// rules. Each supplied rule performs its own isDefinedAt/apply demand;
// a distinct reference returns immediately without child descent.
type sourceSelectedInnermostRule func(vpr.Node)(vpr.Node,bool)

func sourceGoCallRewriteOccurrence(n vpr.Node,m scalachamp.Map[vpr.Exp,vpr.Node],active map[vpr.Node]bool)(vpr.Node,bool){
    return sourceSelectedInnermost(n,active,func(n vpr.Node)(vpr.Node,bool){
        // Original ClassTag[Exp] map rule, including second contains.
        if e,ok:=n.(vpr.Exp);ok{
            hit,known:=m.Contains(e)
            if !known{return nil,false}
            if hit{
                hit,known=m.Contains(e)
                if !known||!hit{return nil,false}
                replaced,found,known:=m.Get(e)
                if !known||!found||!sourceGoCallOwnedOccurrence(replaced){return nil,false}
                result,ok:=replaced.(vpr.Exp)
                if !ok||!SourceGoCallExpAdmitted(result){return nil,false}
                return result,true
            }
        }
        return n,true
    })
}
func sourceSelectedInnermost(n vpr.Node,active map[vpr.Node]bool,rule sourceSelectedInnermostRule)(vpr.Node,bool){
    if !sourceGoCallNodeAdmitted(n)||active[n]||rule==nil{return nil,false}
    active[n]=true
    defer delete(active,n)
    replaced,known:=rule(n)
    if !known{return nil,false}
    if replaced!=n{return replaced,true}
    switch x:=n.(type){
    case *vpr.Forall,*vpr.Exists:
        return vpr.ScopedSourceRewriteQuantifierChildren(n.(vpr.QuantifiedExp),func(child vpr.Node)(vpr.Node,bool){
            return sourceSelectedInnermost(child,active,rule)
        },func(l,r vpr.Node)(bool,bool){return sourceGoCallProductEqual(l,r,make(map[sourceGoCallProductPair]bool))})
    case *vpr.Trigger:
        return vpr.ScopedSourceRewriteTriggerChildren(x,func(child vpr.Exp)(vpr.Exp,bool){
            mapped,known:=sourceSelectedInnermost(child,active,rule);if !known{return nil,false}
            exp,ok:=mapped.(vpr.Exp);return exp,ok
        },func(l,r vpr.Exp)(bool,bool){return sourceGoCallProductEqual(l,r,make(map[sourceGoCallProductPair]bool))})
    case *vpr.PredicateAccess:
        args,name,known:=vpr.ScopedSourcePredicateAccessReadChildren(x);if !known{return nil,false}
        mapped,known:=args.Map(func(child vpr.Exp)(vpr.Exp,bool){
            got,known:=sourceSelectedInnermost(child,active,rule);if !known{return nil,false}
            exp,ok:=got.(vpr.Exp);return exp,ok
        });if !known{return nil,false}
        same,known:=vpr.ScopedSourcePredicateAccessChildrenEqual(x,mapped,name,func(l,r vpr.Exp)(bool,bool){
            return sourceGoCallProductEqual(l,r,make(map[sourceGoCallProductPair]bool))
        });if !known{return nil,false}
        if same{return n,true}
        return vpr.ScopedSourceRebuildPredicateAccess(x,mapped,name)
    case *vpr.PredicateAccessPredicate:
        return vpr.ScopedSourceRewriteLowerAccessChildren(x,func(child vpr.Exp)(vpr.Exp,bool){
            mapped,known:=sourceSelectedInnermost(child,active,rule);if !known{return nil,false}
            exp,ok:=mapped.(vpr.Exp);return exp,ok
        },func(l,r vpr.Exp)(bool,bool){return sourceGoCallProductEqual(l,r,make(map[sourceGoCallProductPair]bool))})
    }
    if x,ok:=n.(*vpr.Result);ok{
        // Actual Result first list is its Type, not derived name.
        children:=x.Children()
        if len(children)!=1{return nil,false}
        typ,ok:=children[0].(vpr.Type);if !ok{return nil,false}
        same,known:=SourceTypeSame(typ,x.Typ())
        if !known||!same||!sourceSanitizerTypeTopDown(typ,active){return nil,false}
        if !sourceSanitizerUnchangedChildren(x,[]any{typ}){return nil,false}
        return n,true
    }
    if e,ok:=n.(*vpr.FuncApp);ok{
        name,args,known:=vpr.ScopedSourceFuncAppReadChildren(e)
        if !known{return nil,false}
        mapped,known:=args.Map(func(child vpr.Exp)(vpr.Exp,bool){
            got,known:=sourceSelectedInnermost(child,active,rule)
            if !known{return nil,false}
            result,ok:=got.(vpr.Exp)
            return result,ok
        })
        if !known{return nil,false}
        same,known:=vpr.ScopedSourceFuncAppChildrenEqual(e,name,mapped,func(l,r vpr.Exp)(bool,bool){
            return sourceGoCallProductEqual(l,r,make(map[sourceGoCallProductPair]bool))
        })
        if !known{return nil,false}
        if same{return n,true}
        return vpr.ScopedSourceRebuildFuncApp(e,name,mapped)
    }
    if e,ok:=n.(*vpr.DomainFuncApp);ok{
        name,args,types,known:=vpr.ScopedSourceDomainAppReadChildren(e)
        if !known{return nil,false}
        mapped,known:=args.Map(func(child vpr.Exp)(vpr.Exp,bool){
            got,known:=sourceSelectedInnermost(child,active,rule)
            if !known{return nil,false}
            result,ok:=got.(vpr.Exp)
            return result,ok
        })
        if !known{return nil,false}
        mappedTypes,known:=types.MapEmpty()
        if !known{return nil,false}
        same,known:=vpr.ScopedSourceDomainAppChildrenEqual(e,name,mapped,mappedTypes,func(l,r vpr.Exp)(bool,bool){
            return sourceGoCallProductEqual(l,r,make(map[sourceGoCallProductPair]bool))
        })
        if !known{return nil,false}
        if same{return n,true}
        return vpr.ScopedSourceRebuildDomainApp(e,name,mapped,mappedTypes)
    }
    if e,ok:=n.(*vpr.FieldAccessPredicate);ok{
        if vpr.ScopedSourceAccessPermissionMarked(e){
            return vpr.ScopedSourceRewriteLowerAccessChildren(e,func(child vpr.Exp)(vpr.Exp,bool){
                mapped,known:=sourceSelectedInnermost(child,active,rule);if !known{return nil,false}
                exp,ok:=mapped.(vpr.Exp);return exp,ok
            },func(a,b vpr.Exp)(bool,bool){return sourceGoCallProductEqual(a,b,make(map[sourceGoCallProductPair]bool))})
        }
        loc,permission,known:=vpr.ScopedSourceFieldAccessPredicateReadChildren(e)
        if !known{return nil,false}
        // Source Strategy maps the actual first-list loc and then Some
        // payload, not the derived default permission. Some is rebuilt
        // even when its payload reference is unchanged; None stays None.
        mappedLoc,known:=sourceSelectedInnermost(loc,active,rule)
        if !known{return nil,false}
        mappedPermission:=rt.None[vpr.Exp]()
        if child,defined:=permission.Unpack();defined{
            result,known:=sourceSelectedInnermost(child,active,rule)
            if !known{return nil,false}
            exp,ok:=result.(vpr.Exp);if !ok{return nil,false}
            mappedPermission=rt.Some(exp)
        }
        // withChildren demands the original lazy list again, and source
        // List equality compares location before the Option value.
        originals:=e.Children()
        if len(originals)!=2{return nil,false}
        oldLoc,ok:=originals[0].(*vpr.FieldAccess)
        if !ok{return nil,false}
        same,known:=sourceGoCallProductEqual(oldLoc,mappedLoc,make(map[sourceGoCallProductPair]bool))
        if !known{return nil,false}
        if same{
            oldPermission,ok:=originals[1].(rt.Option[vpr.Exp])
            if !ok{return nil,false}
            same,known=vpr.ScopedSourceExpOptionEqual(oldPermission,mappedPermission,func(l,r vpr.Exp)(bool,bool){
                return sourceGoCallProductEqual(l,r,make(map[sourceGoCallProductPair]bool))
            })
            if !known{return nil,false}
        }
        if same{return n,true}
        // Source primary constructor requires FieldAccess, not any Exp.
        // A wrong-class replacement cannot produce a successful result.
        concrete,ok:=mappedLoc.(*vpr.FieldAccess)
        if !ok{return nil,false}
        return vpr.ScopedSourceRebuildFieldAccessPredicate(e,concrete,mappedPermission)
    }
    if _,_,fixed:=sourceGoCallFixedGetters(n);fixed{
        e:=n.(vpr.Exp)
        children,known:=vpr.ScopedSourceGoCallFixedCollectionReadChildren(e)
        if !known{return nil,false}
        mapped:=make([]vpr.Exp,len(children))
        for i,ch:=range children{
            got,known:=sourceSelectedInnermost(ch,active,rule)
            if !known{return nil,false}
            mapped[i],known=got.(vpr.Exp);if !known{return nil,false}
        }
        same,known:=SourceGoCallFixedCollectionChildrenEqual(e,mapped,func(a,b vpr.Exp)(bool,bool){
            return sourceGoCallProductEqual(a,b,make(map[sourceGoCallProductPair]bool))
        })
        if !known{return nil,false}
        if same{return n,true}
        return vpr.ScopedSourceGoCallRebuildFixedCollection(e,mapped)
    }
    if !sourceOutlineCompound(n){
        // Actual selected scalar/LocalVar/LocalVarDecl/Field child
        // product demands, including nested Type visits and original
        // retained children comparison; no skipped lazy properties.
        if !sourceSanitizerLocalChildren(n){return nil,false}
        return n,true
    }
    // Actual retained exact first-list child reader, ordered recurse, then
    // actual withChildren equality (not pointer-only change detection).
    // All selected compound products are rebuilt through existing actual
    // constructor-mirror/metadata projection on known changed fields.
    children,known:=sourceGoCallCompoundChildren(n)
    if !known{return nil,false}
    mapped:=make([]vpr.Node,len(children))
    for i,ch:=range children{
        mapped[i],known=sourceSelectedInnermost(ch,active,rule)
        if !known{return nil,false}
    }
    same,known:=sourceGoCallCompoundChildrenEqual(n,mapped)
    if !known{return nil,false}
    if same{return n,true}
    e,ok:=n.(vpr.Exp)
    if !ok{return nil,false}
    return vpr.ScopedSourceRebuildContractCompound(e,mapped)
}

// Actual source Node.replace(empty) identity short-circuits before
// any traversal. Nonempty map uses selected scope above. The outer
// Strategy.selectStrat alone initializes changed result properties.
func SourceGoCallReplaceExp(root vpr.Exp,m scalachamp.Map[vpr.Exp,vpr.Node])(vpr.Exp,bool){
    if !sourceGoCallOwnedOccurrence(root)||!m.Valid(){return nil,false}
    if m.Len()==0{return root,true}
    if !SourceGoCallExpAdmitted(root){return nil,false}
    got,known:=sourceGoCallRewriteOccurrence(root,m,make(map[vpr.Node]bool))
    if !known{return nil,false}
    result,ok:=got.(vpr.Exp)
    if !ok{return nil,false}
    if result!=root{result.InitProperties()}
    return result,true
}
