// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// NameResolution.scala:420-440, Enclosing.scala:63-64.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
)

type scopedUnorderedEnclosure struct {
    closest *sourcebase.ScopedCachedAttribute[ast.PNode,sourcebase.Option[ast.PUnorderedScope]]
}

func newScopedUnorderedEnclosure(d *sourcebase.Decorators[ast.PNode]) *scopedUnorderedEnclosure {
    return &scopedUnorderedEnclosure{
        closest:sourcebase.ScopedDownOpt(d,nodeReceiver[ast.PNode],func(_ *sourcebase.AttributeScope,n ast.PNode) (ast.PUnorderedScope,bool) {
            e,ok:=n.(ast.PUnorderedScope)
            return e,ok
        }),
    }
}

func (u *scopedUnorderedEnclosure) EnclosingIn(s *sourcebase.AttributeScope,n ast.PNode) (ast.PUnorderedScope,bool) {
    r:=u.closest.ApplyIn(s,n)
    return r.Value,r.Defined
}

func (o *scopedLocalTypingOwner) EmbeddedInterfaceMemberIn(s *sourcebase.AttributeScope,n *ast.PInterfaceType,name string) (found st.Entity,ok bool) {
    // Keep the recovery boundary as narrow as the upstream try expression.
    // Typed cycles correspond to Kiama IllegalStateException; normal lookup
    // absence is returned as None, and unrelated panics must not disappear.
    defer func(){
        if failure:=recover(); failure!=nil {
            if _,cycle:=failure.(sourcebase.ScopedAttributeCycleError); !cycle { panic(failure) }
            found,ok=nil,false
        }
    }()
    typ:=o.InterfaceSymbTypeIn(s,n)
    member,present,known:=o.methodSets.MemberSetIn(s,typ).PrepareLookup(name)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"embedded interface lookup"})}
    return member,present
}
