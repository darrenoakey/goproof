// Source-only candidate: pinned NameResolution.scala Entity and lookup order.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
)

// Required scoped dependencies. None of these may wrap a legacy evaluation.
type scopedEntityEdges struct {
    context st.ExternalTypeInfo
    parent scopedNodeRelation
    def sourcebase.ScopedEval[*ast.PIdnDef,st.Entity]
    dot func(*sourcebase.AttributeScope,ast.PExpressionOrType,*ast.PIdnUse) (st.Entity,bool)
    method func(*sourcebase.AttributeScope,ast.PType,*ast.PIdnUse) (st.Entity,bool)
    litType sourcebase.ScopedEval[*ast.PLiteralValue,st.Type]
    underlying sourcebase.ScopedEval[st.Type,st.Type]
    field func(*sourcebase.AttributeScope,*st.StructT,*ast.PIdnUse) (st.Entity,bool)
    adt func(*sourcebase.AttributeScope,*st.AdtT,*ast.PIdnUse) (st.Entity,bool)
    closureParam func(*sourcebase.AttributeScope,ast.PNameOrDot,*ast.PIdnUse) (st.ActualVariable,bool)
    enclosingClosure func(*sourcebase.AttributeScope,ast.PNode) (*ast.PClosureImplProof,bool)

    sequential sourcebase.ScopedChain[ast.PNode,env]
    unqualified sourcebase.ScopedEval[*ast.PIdnUse,st.Entity]
    unordered func(*sourcebase.AttributeScope,ast.PNode) (ast.PUnorderedScope,bool)
    dependent sourcebase.ScopedEval[ast.PUnorderedScope,env]
    // This edge must map the caught Scala IllegalStateException only; it
    // must not swallow arbitrary Go panics as old symbTableLookup does.
    embeddedInterfaceMember func(*sourcebase.AttributeScope,*ast.PInterfaceType,string) (st.Entity,bool)
    enclosingPackage func(*sourcebase.AttributeScope,ast.PNode) (*ast.PPackage,bool)
    lateEnvironments sourcebase.ScopedEval[*ast.PPackage,env]
}

func newScopedEntity(e scopedEntityEdges) *sourcebase.ScopedCachedAttribute[ast.PIdnNode,st.Entity] {
    return &sourcebase.ScopedCachedAttribute[ast.PIdnNode,st.Entity]{
        Name:"entity", Node:nodeReceiver[ast.PIdnNode], Compute:e.resolve,
    }
}

func (e scopedEntityEdges) directParent(n ast.PNode) ast.PNode {
    parents := e.parent.Apply(n)
    if len(parents)==1 { return parents[0] }
    return nil
}

func (e scopedEntityEdges) resolve(s *sourcebase.AttributeScope,n ast.PIdnNode) st.Entity {
    if w,ok := n.(*ast.PWildcard); ok {
        return st.NewWildcard(w,e.context)
    }
    parent := e.directParent(n)
    if id,ok := n.(*ast.PIdnDef); ok {
        if _,dependent := parent.(ast.PDependentDef); dependent {
            return e.def(s,id)
        }
    }
    if id,ok := n.(*ast.PIdnUse); ok {
        switch p := parent.(type) {
        case *ast.PDot:
            if result,ok := e.dot(s,p.Base,id); ok { return result }
            return st.NewUnknownEntity()
        case *ast.PMethodImplementationProof:
            if ip,ok := e.directParent(p).(*ast.PImplementationProof); ok {
                if result,ok := e.method(s,ip.SuperT,id); ok { return result }
                return st.NewUnknownEntity()
            }
        case *ast.PImplementationProofPredicateAlias:
            if ip,ok := e.directParent(p).(*ast.PImplementationProof); ok && p.Left==id {
                if result,ok := e.method(s,ip.SuperT,id); ok { return result }
                return st.NewUnknownEntity()
            }
        case *ast.PIdentifierKey:
            // Nested pinned extractors are pair(id, pair(key, parent(owner))):
            // first get the key's parent (the PKeyedElement), then its owner.
            container := e.directParent(p)
            if container == nil { break }
            switch owner := e.directParent(container).(type) {
            case *ast.PLiteralValue:
                switch typ := e.underlying(s,e.litType(s,owner)).(type) {
                case *st.StructT:
                    if result,ok := e.field(s,typ,id); ok { return result }
                    return st.NewUnknownEntity()
                case *st.AdtT:
                    if result,ok := e.adt(s,typ,id); ok { return result }
                    return st.NewUnknownEntity()
                default:
                    return e.lookup(s,n)
                }
            case *ast.PClosureSpecInstance:
                if v,ok := e.closureParam(s,owner.Func,id); ok {
                    if in,ok := v.(*st.InParameter); ok { return in }
                }
                return st.NewUnknownEntity()
            }
        }
        if proof,ok := e.enclosingClosure(s,n); ok {
            if v,ok := e.closureParam(s,proof.Impl.Spec.Func,id); ok {
                switch x := v.(type) {
                case *st.InParameter: return x
                case *st.OutParameter: return x
                }
            }
            return e.lookup(s,n)
        }
    }
    return e.lookup(s,n)
}

func scopedLookupEnv(scope env,name string) (st.Entity,bool) {
    result := st.SymbolEnvironment.Lookup(scope,name,func() st.Entity { return st.NewUnknownEntity() },false)
    if _,unknown := result.(*st.UnknownEntity); unknown { return nil,false }
    return result,true
}

func (e scopedEntityEdges) lookup(s *sourcebase.AttributeScope,n ast.PIdnNode) st.Entity {
    name := serialize(n)
    // Scala's sequentialDefenv(n) uses Chain.apply = out, not .in.
    if result,ok := scopedLookupEnv(e.sequential.ApplyIn(s,n),name); ok { return result }
    if id,ok := n.(*ast.PIdnUse); ok {
        result := e.unqualified(s,id)
        if _,unknown := result.(*st.UnknownEntity); !unknown { return result }
    }
    if scope,ok := e.unordered(s,n); ok {
        if result,ok := scopedLookupEnv(e.dependent(s,scope),name); ok { return result }
        if i,ok := scope.(*ast.PInterfaceType); ok {
            if result,ok := e.embeddedInterfaceMember(s,i,name); ok { return result }
        }
    }
    if p,ok := e.enclosingPackage(s,n); ok {
        if result,ok := scopedLookupEnv(e.lateEnvironments(s,p),name); ok { return result }
    }
    return st.NewUnknownEntity()
}
