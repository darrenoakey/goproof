// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Expressions.scala170–176 whenInhaling/whenExhaling BottomUp,
// Ast.scala123–128,157–158 stable original replace Innermost,
// Strategy.scala351–361,455–559,1126–1135 selected source rule order.
package silver

type sourcePermissionTransformRule struct{
    defined func(Node)(bool,bool)
    apply func(Node)(Node,bool)
}
func(r sourcePermissionTransformRule)execute(n Node)(Node,bool){
    matched,known:=r.defined(n)
    if !known{return nil,false}
    if !matched{return n,true}
    // Original AddArtificialContext/Rule.execute applies the actual
    // PF only after its separate successful isDefinedAt demand.
    return r.apply(n)
}
func sourcePermissionRecursiveTransform(n Node,r sourcePermissionTransformRule,bottomUp bool,active map[Node]bool)(Node,bool){
    if !sourcePermissionNodeProductAdmitted(n)||active[n]{return nil,false}
    active[n]=true
    defer delete(active,n)
    next:=func(child Node)(Node,bool){return sourcePermissionRecursiveTransform(child,r,bottomUp,active)}
    if bottomUp{
        // Actual BottomUp maps all product children and applies
        // withChildren BEFORE testing root rule on the result.
        mapped,known:=sourcePermissionTransformChildren(n,next)
        if !known{return nil,false}
        return r.execute(mapped)
    }
    // Actual Innermost rule before recursion; changed root reference
    // skips original child demand; same reference still descends.
    mapped,known:=r.execute(n)
    if !known{return nil,false}
    if mapped!=n{return mapped,true}
    return sourcePermissionTransformChildren(n,next)
}
func sourcePermissionRootTransform(n Node,r sourcePermissionTransformRule,bottomUp bool)(Node,bool){
    if r.defined==nil||r.apply==nil{return nil,false}
    result,known:=sourcePermissionRecursiveTransform(n,r,bottomUp,make(map[Node]bool))
    if !known||!sourcePermissionNodeProductAdmitted(result){return nil,false}
    // Original Strategy.selectStrat only changed whole root.
    if result!=n{result.InitProperties()}
    return result,true
}
func sourcePermissionInhaleExhaleRule(inhaling bool)sourcePermissionTransformRule{
    return sourcePermissionTransformRule{
        defined:func(n Node)(bool,bool){_,matched:=n.(*InhaleExhaleExp);return matched,true},
        apply:func(n Node)(Node,bool){
            x,ok:=n.(*InhaleExhaleExp)
            if !ok||!sourcePermissionNodeProductAdmitted(x){return nil,false}
            // Actual source case-class extracted operands from the
            // already BottomUp-rebuilt InhaleExhaleExp.
            in,ex:=x.In(),x.Ex()
            if inhaling{return in,sourcePermissionNodeProductAdmitted(in)}
            return ex,sourcePermissionNodeProductAdmitted(ex)
        },
    }
}
func(b *expBase)sourcePermissionView(inhaling bool)(Exp,bool){
    e,ok:=b.Self().(Exp)
    if !ok||!sourcePermissionNodeProductAdmitted(e){return nil,false}
    cell:=&b.whenExhaling
    flag:=&b.sourcePermissionWhenExhalingKnown
    if inhaling{cell=&b.whenInhaling;flag=&b.sourcePermissionWhenInhalingKnown}
    return cell.GetQualified(func()(Exp,bool){
        result,known:=sourcePermissionRootTransform(e,sourcePermissionInhaleExhaleRule(inhaling),true)
        if !known{return nil,false}
        exp,ok:=result.(Exp)
        if !ok{return nil,false}
        *flag=true
        return exp,true
    },func(result Exp)bool{return *flag&&sourcePermissionNodeProductAdmitted(result)})
}
func sourcePermissionView(e Exp,inhaling bool)(Exp,bool){
    if !sourcePermissionNodeProductAdmitted(e){return nil,false}
    owner,ok:=e.(interface{sourcePermissionView(bool)(Exp,bool)})
    if !ok{return nil,false}
    return owner.sourcePermissionView(inhaling)
}
func sourcePermissionReplace(root,original,replacement Node)(Node,bool){
    if !sourcePermissionNodeProductAdmitted(root)||!sourcePermissionNodeProductAdmitted(original)||!sourcePermissionNodeProductAdmitted(replacement){return nil,false}
    rule:=sourcePermissionTransformRule{
        defined:func(found Node)(bool,bool){return sourcePermissionNodeProductEqual(original,found)},
        apply:func(found Node)(Node,bool){
            // Stable identifier case's independent actual apply guard.
            same,known:=sourcePermissionNodeProductEqual(original,found)
            if !known||!same{return nil,false}
            return replacement,true
        },
    }
    return sourcePermissionRootTransform(root,rule,false)
}
