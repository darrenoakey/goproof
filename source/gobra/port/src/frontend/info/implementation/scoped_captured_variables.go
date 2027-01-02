// Source: Enclosing.scala:25,152-156,307-320 at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/rt"
    "unicode/utf8"
)
type scopedCapturedVariables struct {
    parent,child scopedNodeRelation
    entity sourcebase.ScopedEval[ast.PIdnNode,st.Entity]
    scope *sourcebase.ScopedCachedAttribute[ast.PNode,ast.PScope]
    contained *scopedContainedAttribute
    captured *sourcebase.ScopedCachedAttribute[*ast.PFunctionLit,util.SourceWriterEffectVector[ast.PIdnNode]]
}
func newScopedCapturedVariables(t *scopedCapturedVariables,d *sourcebase.Decorators[ast.PNode]) *scopedCapturedVariables {
    t.scope=sourcebase.ScopedDown("enclosingScope",d,nodeReceiver[ast.PNode],func(_ *sourcebase.AttributeScope,_ ast.PNode) ast.PScope {
        util.Violation("node does not root in a scope"); return nil
    },func(_ *sourcebase.AttributeScope,n ast.PNode) (ast.PScope,bool) { x,ok:=n.(ast.PScope); return x,ok })
    // One retained Enclosing.contained source parameter attribute belongs
    // to this concrete owner and is also used by its free-variable queries.
    t.contained=newScopedContainedAttribute(t.parent)
    t.captured=&sourcebase.ScopedCachedAttribute[*ast.PFunctionLit,util.SourceWriterEffectVector[ast.PIdnNode]]{Name:"capturedVariablesAttr",Node:nodeReceiver[*ast.PFunctionLit],Compute:t.captureIn}
    return t
}
func (t *scopedCapturedVariables) CapturedSourceIn(s *sourcebase.AttributeScope,d *ast.PClosureDecl) util.SourceWriterEffectVector[ast.PIdnNode] {
    // Actual tree.parent(decl).head.asInstanceOf[PFunctionLit], same
    // concrete cached capturedVariablesAttr owner and receiver.
    parents:=t.parent.Apply(d)
    if len(parents)==0{panic(rt.NewNoSuchElementException("empty.head"))}
    lit:=rt.As[*ast.PFunctionLit](parents[0])
    return t.captured.ApplyIn(s,lit)
}
func (t *scopedCapturedVariables) CapturedIn(s *sourcebase.AttributeScope,d *ast.PClosureDecl) []ast.PIdnNode {
    return t.CapturedSourceIn(s,d).Values()
}
func (t *scopedCapturedVariables) captureIn(s *sourcebase.AttributeScope,l *ast.PFunctionLit) util.SourceWriterEffectVector[ast.PIdnNode] {
    // allChildren collects the whole subtree first, then resolves identifiers.
    var all []ast.PNode
    var descendants func(ast.PNode)
    descendants=func(n ast.PNode) {
        for _,c:=range t.child.Apply(n) { all=append(all,c); descendants(c) }
    }
    descendants(l.Decl)
    canonical:=ast.SourceCanonicalVector0Reference()
    // Existing selected tree child relation order; retain the actual
    // final allChildren Vector before any collect guard. Broader child
    // relation and intermediate Vector backing remain separate.
    children:=util.SourceWriterVectorFromMappedResult(canonical,all)
    var out []ast.PIdnNode
    for i:=0;i<children.Len();i++{
        node:=children.At(i)
        id,ok:=node.(ast.PIdnNode)
        if !ok { continue }
        switch e:=t.entity(s,id).(type) {
        case *st.GlobalVariable:
        case st.Variable:
            origin:=t.scope.ApplyIn(s,e.Rep())
            if !t.contained.ContainedIn(s,origin,l) { out=append(out,id) }
        }
    }
    // Actual complete collect Vector then strict distinctBy(_.name),
    // one name callback before each mutable.HashSet.add and first
    // representative; no native key map or identity guess.
    collected:=util.SourceWriterVectorFromMappedResult(canonical,out)
    ops,known:=scalachamp.NewOps(util.ScalaUTF16StringHash,
        func(a,b string)(bool,bool){
            if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false}
            return a==b,true
        },func(a,b string)(bool,bool){return false,false})
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual captured variable String key law"})}
    distinct,known:=scalachamp.SourceStrictVectorDistinctBy(collected.Values(),func(id ast.PIdnNode)string{return id.GetName()},ops)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual captured variables Vector.distinctBy"})}
    return util.SourceWriterVectorFromMappedResult(canonical,distinct)
}
