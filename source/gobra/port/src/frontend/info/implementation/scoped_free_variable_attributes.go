// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Enclosing.scala:258-304; BaseTyping.scala:43-45.
// Dormant retained source attributes, not a public TypeInfo facade.
package implementation

import (
    "unicode/utf8"

    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourcewritervec"
)

type scopedFreeVariableAttributes struct {
    owner *scopedLocalTypingOwner
    contained *scopedContainedAttribute
    free *sourcebase.ScopedCachedAttribute[ast.PNode,util.SourceWriterEffectVector[ast.PIdnNode]]
    declared *sourcebase.ScopedCachedAttribute[ast.PNode,util.SourceWriterEffectVector[ast.PIdnNode]]
    modified *sourcebase.ScopedCachedAttribute[ast.PNode,util.SourceWriterEffectVector[ast.PIdnNode]]
}

func newScopedFreeVariableAttributes(o *scopedLocalTypingOwner,contained *scopedContainedAttribute) *scopedFreeVariableAttributes {
    if o==nil||o.capture==nil||o.capture.scope==nil||o.capture.child==nil||contained==nil {
        panic("scoped free variables require the actual retained lexical and contained attributes")
    }
    v:=&scopedFreeVariableAttributes{owner:o,contained:contained}
    v.free=&sourcebase.ScopedCachedAttribute[ast.PNode,util.SourceWriterEffectVector[ast.PIdnNode]]{Name:"freeVariablesAttr",Node:nodeReceiver[ast.PNode],Compute:v.freeIn}
    v.declared=&sourcebase.ScopedCachedAttribute[ast.PNode,util.SourceWriterEffectVector[ast.PIdnNode]]{Name:"freeDeclaredAttr",Node:nodeReceiver[ast.PNode],Compute:v.declaredIn}
    v.modified=&sourcebase.ScopedCachedAttribute[ast.PNode,util.SourceWriterEffectVector[ast.PIdnNode]]{Name:"freeModifiedAttr",Node:nodeReceiver[ast.PNode],Compute:v.modifiedIn}
    return v
}

// Source allChildren constructs the entire preorder Vector before collect
// evaluates any entity or guard, excludes the subject itself, and does not
// deduplicate repeated children. Use the same concrete tree child relation.
func (v *scopedFreeVariableAttributes) allChildren(n ast.PNode) util.SourceWriterEffectVector[ast.PNode] {
    var children []ast.PNode
    var visit func(ast.PNode)
    visit=func(node ast.PNode) {
        for _,child:=range v.owner.capture.child.Apply(node) {
            children=append(children,child)
            visit(child)
        }
    }
    visit(n)
    return sourceFreeVector(children)
}

func sourceFreeVector[A any](values []A)util.SourceWriterEffectVector[A]{
    return util.SourceWriterVectorFromMappedResult(ast.SourceCanonicalVector0Reference(),values)
}
func scopedFreeDistinctByName(ids util.SourceWriterEffectVector[ast.PIdnNode])util.SourceWriterEffectVector[ast.PIdnNode] {
    ops,known:=scalachamp.NewOps(util.ScalaUTF16StringHash,func(a,b string)(bool,bool){
        if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false}
        return a==b,true
    },func(a,b string)(bool,bool){return false,false})
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual free variables String key law"})}
    distinct,known:=scalachamp.SourceStrictVectorDistinctBy(ids.Values(),func(id ast.PIdnNode)string{return id.GetName()},ops)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual free variables distinctBy"})}
    return sourceFreeVector(distinct)
}
func scopedFreeFilterByName(free,names util.SourceWriterEffectVector[ast.PIdnNode])util.SourceWriterEffectVector[ast.PIdnNode]{
    var kept []ast.PIdnNode
    for i:=0;i<free.Len();i++{
        left:=free.At(i)
        for j:=0;j<names.Len();j++{
            right:=names.At(j)
            // Original String.equals callback demands both getters in
            // actual left/right order on every predicate invocation.
            a,b:=left.GetName(),right.GetName()
            if !utf8.ValidString(a)||!utf8.ValidString(b){panic(scopedReceiverCollectionUnavailable{stage:"actual free variable name comparison"})}
            if a==b{kept=append(kept,left);break}
        }
    }
    if free.Len()<=32&&len(kept)==free.Len(){return free}
    return sourceFreeVector(kept)
}
func sourceFreeFlatten(groups util.SourceWriterEffectVector[util.SourceWriterEffectVector[ast.PIdnNode]])util.SourceWriterEffectVector[ast.PIdnNode]{
    var result []ast.PIdnNode
    for i:=0;i<groups.Len();i++{
        group:=groups.At(i)
        for j:=0;j<group.Len();j++{result=append(result,group.At(j))}
    }
    return sourceFreeVector(result)
}
func (v *scopedFreeVariableAttributes) freeIn(s *sourcebase.AttributeScope,node ast.PNode) util.SourceWriterEffectVector[ast.PIdnNode] {
    var result []ast.PIdnNode
    children:=v.allChildren(node)
    for i:=0;i<children.Len();i++{
        child:=children.At(i)
        id,ok:=child.(ast.PIdnNode)
        if !ok{continue}
        var free bool
        // Source uses enclosingScope(r.rep), NOT rep itself. Resolve the
        // actual entity and origin on the same caller scope. An unavailable
        // source contained relation fails technically, never counts a local
        // variable as either free or bound by guess.
        switch e:=v.owner.EntityIn(s,id).(type) {
        case *st.SingleLocalVariable:
            origin:=v.owner.capture.scope.ApplyIn(s,e.Rep())
            free=!v.contained.ContainedIn(s,origin,node)
        case *st.MultiLocalVariable:
            origin:=v.owner.capture.scope.ApplyIn(s,e.Rep())
            free=!v.contained.ContainedIn(s,origin,node)
        case *st.InParameter,*st.ReceiverParameter,*st.OutParameter:
            free=true
        }
        if free{result=append(result,id)}
    }
    return scopedFreeDistinctByName(sourceFreeVector(result))
}

func (v *scopedFreeVariableAttributes) declaredIn(s *sourcebase.AttributeScope,node ast.PNode) util.SourceWriterEffectVector[ast.PIdnNode]{
    var groups []util.SourceWriterEffectVector[ast.PIdnNode]
    children:=v.allChildren(node)
    for i:=0;i<children.Len();i++{
        switch decl:=children.At(i).(type){
        case *ast.PVarDecl:
            left:=decl.Left
            var result []ast.PIdnNode
            for j:=0;j<left.Len();j++{if id,ok:=left.At(j).(*ast.PIdnDef);ok{result=append(result,id)}}
            groups=append(groups,sourceFreeVector(result))
        case *ast.PShortVarDecl:
            left:=decl.Left
            var result []ast.PIdnNode
            for j:=0;j<left.Len();j++{if id,ok:=left.At(j).(*ast.PIdnUnk);ok&&v.owner.IsDefIn(s,id){result=append(result,id)}}
            groups=append(groups,sourceFreeVector(result))
        case *ast.PAssignSuchThat:
            groups=append(groups,sourceFreeVector([]ast.PIdnNode{decl.Left}))
        }
    }
    allDeclared:=scopedFreeDistinctByName(sourceFreeFlatten(sourceFreeVector(groups)))
    return scopedFreeFilterByName(v.free.ApplyIn(s,node),allDeclared)
}

func scopedFreeModifiedAssignee(ass ast.PAssignee) ast.SourceAstOption[ast.PIdnNode]{
    switch x:=ass.(type){
    case *ast.PNamedOperand:return ast.NewSourceAstSome[ast.PIdnNode](x.Id)
    case *ast.PDot:
        _,id:=x.Base,x.Id
        return ast.NewSourceAstSome[ast.PIdnNode](id)
    default:return ast.NewSourceAstNone[ast.PIdnNode]()
    }
}
func (v *scopedFreeVariableAttributes) modifiedIn(s *sourcebase.AttributeScope,node ast.PNode) util.SourceWriterEffectVector[ast.PIdnNode]{
    var groups []util.SourceWriterEffectVector[ast.PIdnNode]
    children:=v.allChildren(node)
    for i:=0;i<children.Len();i++{
        switch ass:=children.At(i).(type){
        case *ast.PAssignment:
            left:=ass.Left
            var result []ast.PIdnNode
            for j:=0;j<left.Len();j++{
                opt:=scopedFreeModifiedAssignee(left.At(j))
                if opt.IsDefined(){result=append(result,opt.Get())}
            }
            groups=append(groups,sourceFreeVector(result))
        case *ast.PAssignmentWithOp:
            opt:=scopedFreeModifiedAssignee(ass.Left)
            var result []ast.PIdnNode
            if opt.IsDefined(){result=append(result,opt.Get())}
            groups=append(groups,sourceFreeVector(result))
        case *ast.PShortVarDecl:
            left:=ass.Left
            var result []ast.PIdnNode
            for j:=0;j<left.Len();j++{if id,ok:=left.At(j).(*ast.PIdnUnk);ok&&!v.owner.IsDefIn(s,id){result=append(result,id)}}
            groups=append(groups,sourceFreeVector(result))
        }
    }
    // Actual complete outer collect then flatten before independent
    // freeDeclared cache demand and original Vector concatenation.
    flat:=sourceFreeFlatten(sourceFreeVector(groups))
    declared:=v.declared.ApplyIn(s,node)
    concat,known:=sourcewritervec.Concat(flat,declared)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual free modified Vector concat"})}
    allModified:=scopedFreeDistinctByName(concat)
    return scopedFreeFilterByName(v.free.ApplyIn(s,node),allModified)
}
