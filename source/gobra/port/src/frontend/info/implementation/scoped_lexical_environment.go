// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// NameResolution.scala:119-290,323-337,405-462.
// Source-only lexical producer; package import ownership is separate.
package implementation

import (
    "fmt"
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

type scopedLexicalEnvironment struct {
    local st.ExternalTypeInfo
    parent scopedNodeRelation
    def sourcebase.ScopedEval[ast.PDefLikeId,st.Entity]
    enclosingScope sourcebase.ScopedEval[ast.PNode,ast.PScope]
    isGhostDef sourcebase.ScopedEval[ast.PNode,bool]

    sequential sourcebase.ScopedChain[ast.PNode,env]
    dependent *sourcebase.ScopedCachedAttribute[ast.PUnorderedScope,env]
    definitions *sourcebase.ScopedCachedAttribute[ast.PUnorderedScope,[]*ast.PIdnDef]
    addsEntry *sourcebase.ScopedCachedAttribute[*ast.PIdnDef,bool]
    unknown *sourcebase.ScopedCachedAttribute[*ast.PIdnUnk,st.Entity]
}

func newScopedLexicalEnvironment(local st.ExternalTypeInfo,parent scopedNodeRelation,d *sourcebase.Decorators[ast.PNode],
    def sourcebase.ScopedEval[ast.PDefLikeId,st.Entity],enclosing sourcebase.ScopedEval[ast.PNode,ast.PScope],ghost sourcebase.ScopedEval[ast.PNode,bool],
) *scopedLexicalEnvironment {
    l:=&scopedLexicalEnvironment{local:local,parent:parent,def:def,enclosingScope:enclosing,isGhostDef:ghost}
    l.addsEntry=&sourcebase.ScopedCachedAttribute[*ast.PIdnDef,bool]{Name:"doesAddEntry",Node:nodeReceiver[*ast.PIdnDef],
        Compute:func(_ *sourcebase.AttributeScope,n *ast.PIdnDef) bool {
            _,dependent:=l.up(n).(ast.PDependentDef)
            return !dependent
        },
    }
    l.definitions=&sourcebase.ScopedCachedAttribute[ast.PUnorderedScope,[]*ast.PIdnDef]{
        Name:"definitionsForScope",Node:nodeReceiver[ast.PUnorderedScope],Compute:scopedDefinitionsForScope,
    }
    l.unknown=&sourcebase.ScopedCachedAttribute[*ast.PIdnUnk,st.Entity]{Name:"unkEntity",Node:nodeReceiver[*ast.PIdnUnk],Compute:l.unkEntityIn}
    l.dependent=&sourcebase.ScopedCachedAttribute[ast.PUnorderedScope,env]{Name:"dependentDefenv",Node:nodeReceiver[ast.PUnorderedScope],
        Compute:func(s *sourcebase.AttributeScope,n ast.PUnorderedScope) env {
            return l.addToEnvIn(s,st.SymbolEnvironment.Rootenv(),l.selectedIn(s,n,false))
        },
    }
    l.sequential=sourcebase.NewScopedChain(d,nodeReceiver[ast.PNode],l.inUpdate,l.outUpdate)
    return l
}

func (l *scopedLexicalEnvironment) DependentIn(s *sourcebase.AttributeScope,n ast.PUnorderedScope) env {
    return l.dependent.ApplyIn(s,n)
}

func (l *scopedLexicalEnvironment) up(n ast.PNode) ast.PNode {
    p:=l.parent.Apply(n)
    if len(p)==1 { return p[0] }
    return nil
}

func (l *scopedLexicalEnvironment) scopeSpecialCaseWithNoNewScope(n ast.PScope) bool {
    if _,block:=n.(*ast.PBlock); !block { return false }
    switch l.up(n).(type) {
    case *ast.PMethodDecl,*ast.PFunctionDecl: return true
    default: return false
    }
}

func (l *scopedLexicalEnvironment) initialEnv(p *ast.PPackage) []struct{Name string; Entity st.Entity} {
    var bindings []struct{Name string; Entity st.Entity}
    for _,m:=range st.BuiltInMembers() {
        var entity st.Entity
        switch tag:=m.(type) {
        case st.BuiltInFunctionTag: entity=st.NewBuiltInFunction(tag,p,l.local)
        case st.BuiltInMethodTag: continue
        case st.BuiltInFPredicateTag: entity=st.NewBuiltInFPredicate(tag,p,l.local)
        case st.BuiltInMPredicateTag: entity=st.NewBuiltInMPredicate(tag,p,l.local)
        case st.BuiltInTypeTag: entity=st.NewBuiltInType(tag,p,l.local)
        default: util.Violation(fmt.Sprintf("unmatched builtin tag %v",tag))
        }
        bindings=append(bindings,struct{Name string; Entity st.Entity}{m.Identifier(),entity})
    }
    return bindings
}

func (l *scopedLexicalEnvironment) inUpdate(in sourcebase.ScopedEval[ast.PNode,env]) sourcebase.ScopedPartial[ast.PNode,env] {
    return func(s *sourcebase.AttributeScope,n ast.PNode) (env,bool) {
        switch scope:=n.(type) {
        case *ast.PPackage:
            r:=st.SymbolEnvironment.Rootenv(l.initialEnv(scope)...)
            return l.addToEnvIn(s,r,l.selectedIn(s,scope,true)),true
        case ast.PUnorderedScope:
            r:=st.SymbolEnvironment.Enter(in(s,n))
            return l.addToEnvIn(s,r,l.selectedIn(s,scope,true)),true
        case ast.PScope:
            if !l.scopeSpecialCaseWithNoNewScope(scope) { return st.SymbolEnvironment.Enter(in(s,n)),true }
        }
        return nil,false
    }
}

func (l *scopedLexicalEnvironment) outUpdate(out sourcebase.ScopedEval[ast.PNode,env]) sourcebase.ScopedPartial[ast.PNode,env] {
    return func(s *sourcebase.AttributeScope,n ast.PNode) (env,bool) {
        switch id:=n.(type) {
        case *ast.PIdnDef:
            if l.addsEntry.ApplyIn(s,id) && !l.isUnorderedDefIn(s,id) {
                return l.defineIfNewIn(s,out(s,id),id),true
            }
        case *ast.PIdnUnk:
            // Pinned guard uses the default OUT environment, not Chain.In
            // or the cached Out of this node. Evaluate it again in the body.
            if !st.SymbolEnvironment.IsDefinedInScope(out(s,id),id.GetName()) {
                return st.SymbolEnvironment.Define(out(s,id),id.GetName(),l.unknown.ApplyIn(s,id)),true
            }
        case ast.PScope:
            if !l.scopeSpecialCaseWithNoNewScope(id) { return st.SymbolEnvironment.Leave(out(s,n)),true }
        }
        return nil,false
    }
}

func (l *scopedLexicalEnvironment) isUnorderedDefIn(s *sourcebase.AttributeScope,id *ast.PIdnDef) bool {
    if p:=l.up(id);p!=nil {
        if g:=l.up(p);g!=nil {
            _,ok:=l.enclosingScope(s,g).(ast.PUnorderedScope)
            return ok
        }
    }
    util.Violation(fmt.Sprintf("Only the root has no parent, but got %v",id))
    return false
}

func (l *scopedLexicalEnvironment) selectedIn(s *sourcebase.AttributeScope,n ast.PUnorderedScope,entry bool) []*ast.PIdnDef {
    // Evaluate the full filter first; only then evaluate selected defs.
    var out []*ast.PIdnDef
    for _,id:=range l.definitions.ApplyIn(s,n) {
        if l.addsEntry.ApplyIn(s,id)==entry { out=append(out,id) }
    }
    return out
}

func (l *scopedLexicalEnvironment) addToEnvIn(s *sourcebase.AttributeScope,r env,ids []*ast.PIdnDef) env {
    for _,id:=range ids { r=l.defineIfNewIn(s,r,id) }
    return r
}

func (l *scopedLexicalEnvironment) defineIfNewIn(s *sourcebase.AttributeScope,r env,id *ast.PIdnDef) env {
    return st.SymbolEnvironment.DefineIfNew(r,id.GetName(),
        func() st.Entity { return st.NewMultipleEntity() },
        func() st.Entity { return l.def(s,id) })
}

func scopedDefinitionsForScope(_ *sourcebase.AttributeScope,n ast.PUnorderedScope) []*ast.PIdnDef {
    var ids []*ast.PIdnDef
    switch scope:=n.(type) {
    case *ast.PPackage:
        for _,m:=range scope.Declarations().Values() { ids=append(ids,scopedPackageLevelDefinitions(m)...) }
    case *ast.PProgram:
        for _,imp:=range scope.Imports.Values() {
            if q,ok:=imp.(*ast.PExplicitQualifiedImport); ok {
                if id,ok:=q.Qualifier.(*ast.PIdnDef); ok { ids=append(ids,id) }
            }
        }
    case *ast.PPreamble:
        util.Violation(fmt.Sprintf("unexpected preamble %v",scope))
    case *ast.PInterfaceType:
        for _,m:=range scope.MethSpecs.Values() { ids=append(ids,m.Id) }
        for _,p:=range scope.PredSpecs.Values() { ids=append(ids,p.Id) }
    case *ast.PDomainType,*ast.PStructType,*ast.PAdtType,*ast.PAdtClause:
        // Domain members live at the package's late level. Other declarations
        // have no constructs referring to these local unordered bindings.
    default:
        util.Violation(fmt.Sprintf("unmatched unordered scope %v",n))
    }
    return ids
}

func scopedPackageLevelDefinitions(m ast.PMember) []*ast.PIdnDef {
    var ids []*ast.PIdnDef
    switch d:=m.(type) {
    case *ast.PConstDecl:
        for _,clause:=range d.Specs.Values() {
            for _,id:=range clause.Left.Values() { if x,ok:=id.(*ast.PIdnDef); ok { ids=append(ids,x) } }
        }
    case *ast.PVarDecl:
        for _,id:=range d.Left.Values() { if x,ok:=id.(*ast.PIdnDef); ok { ids=append(ids,x) } }
    case *ast.PFunctionDecl: return []*ast.PIdnDef{d.Id}
    case *ast.PTypeDef: return []*ast.PIdnDef{d.Left}
    case *ast.PTypeAlias: return []*ast.PIdnDef{d.Left}
    case *ast.PMethodDecl: return []*ast.PIdnDef{d.Id}
    case *ast.PImplementationProof:
    case *ast.PExplicitGhostMember: return scopedPackageLevelDefinitions(d.Actual)
    case *ast.PMPredicateDecl: return []*ast.PIdnDef{d.Id}
    case *ast.PFPredicateDecl: return []*ast.PIdnDef{d.Id}
    case *ast.PClosureSpecDecl: return []*ast.PIdnDef{d.Id}
    default: util.Violation(fmt.Sprintf("unmatched package member %v",m))
    }
    return ids
}

func scopedUnkIndex[A ast.PUnkLikeId](ids []A,n *ast.PIdnUnk) int {
    for i,id:=range ids {
        if ast.PNode(id)==ast.PNode(n) { return i }
    }
    return -1
}

func (l *scopedLexicalEnvironment) unkEntityIn(s *sourcebase.AttributeScope,id *ast.PIdnUnk) st.Entity {
    parent:=l.up(id)
    if parent==nil { util.Violation("PIdnUnk always has a parent") }
    ghost:=l.isGhostDef(s,id)
    switch d:=parent.(type) {
    case *ast.PShortVarDecl:
        i:=scopedUnkIndex(d.Left.Values(),id)
        switch property.StrictAssignMode(d.Left.Len(),d.Right.Len()) {
        case property.Single:
            return st.NewSingleLocalVariable(ast.NewSourceAstSome(d.Right.At(i)),
                ast.NewSourceAstNone[ast.PType](),d,ghost,d.Addressable.At(i),l.local)
        case property.Multi:
            return st.NewMultiLocalVariable(i,d.Right.At(0),ghost,d.Addressable.At(i),l.local)
        }
    case *ast.PShortForRange:
        i:=scopedUnkIndex(d.Shorts.Values(),id)
        return st.NewRangeVariable(i,d.Range,ghost,d.Addressable.At(i),l.local)
    case *ast.PSelectShortRecv:
        i:=scopedUnkIndex(d.Shorts.Values(),id)
        switch property.StrictAssignMode(d.Shorts.Len(),1) {
        case property.Single:
            return st.NewSingleLocalVariable(ast.NewSourceAstSome(d.Recv),
                ast.NewSourceAstNone[ast.PType](),d,ghost,false,l.local)
        case property.Multi:
            return st.NewMultiLocalVariable(i,d.Recv,ghost,false,l.local)
        }
    case *ast.PRange:
        return st.NewRangeEnumerateVariable(d,ghost,l.local)
    default:
        util.Violation("unexpected parent of unknown id")
    }
    return st.NewUnknownEntity()
}
