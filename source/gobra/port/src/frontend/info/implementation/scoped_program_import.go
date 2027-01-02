// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// ProgramTyping.scala:20-125, ImportTyping.scala:15-27,
// DependencyAnalysis.scala:39-126 and TypeInfoImpl.scala:107-116.
package implementation

import (
    "fmt"

    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
    "gobra-direct/viper/rt"
)

type scopedProgramImport struct {
    o *scopedLocalTypingOwner
    config Config
    root *ast.PPackage
    enclosingPackage *sourcebase.ScopedCachedAttribute[ast.PNode,sourcebase.Option[*ast.PPackage]]
    sortedByPosition *sourcebase.ScopedCachedAttribute[*ast.PProgram,[]*ast.PVarDecl]
    program ScopedWellDefinedness[*ast.PProgram]
    imp ScopedWellDefinedness[ast.PImport]
}

func newScopedProgramImport(o *scopedLocalTypingOwner,cfg Config,root *ast.PPackage,
    enclosing *sourcebase.ScopedCachedAttribute[ast.PNode,sourcebase.Option[*ast.PPackage]],
) *scopedProgramImport {
    p:=&scopedProgramImport{o:o,config:cfg,root:root,enclosingPackage:enclosing}
    p.sortedByPosition=&sourcebase.ScopedCachedAttribute[*ast.PProgram,[]*ast.PVarDecl]{
        Name:"globalVarDeclsSortedByPos",Node:nodeReceiver[*ast.PProgram],Compute:p.computeSortedByPosition,
    }
    p.program=ScopedWellDef("wellDefProgram",func(s *sourcebase.AttributeScope,n *ast.PProgram) bool {
        return o.children.visitChildren(s,n)
    },p.programIn)
    p.imp=ScopedWellDef("wellDefImport",func(s *sourcebase.AttributeScope,n ast.PImport) bool {
        return o.children.visitChildren(s,n)
    },p.importIn)
    return p
}

func (p *scopedProgramImport) friendClausesEnabled() bool {
    flag,defined:=p.config.EnableExperimentalFriendClauses()
    return defined && flag
}

func (p *scopedProgramImport) importIn(_ *sourcebase.AttributeScope,n ast.PImport) []sourcebase.Message {
    var out []sourcebase.Message
    switch x:=n.(type) {
    case *ast.PExplicitQualifiedImport,*ast.PUnqualifiedImport:
    case *ast.PImplicitQualifiedImport:
        out=sourceGhostError(x,"Explicit qualifier could not be derived",true).values()
    default:
        util.Violation(fmt.Sprintf("unexpected import %v",n))
    }
    pre:=n.ImportPres().Values()
    out=scopedAppendMessages(out,p.oldExpressionMessages(pre))
    return scopedAppendMessages(out,sourceGhostError(n,
        "Import preconditions are disallowed by default. Pass the flag --experimentalFriendClauses to allow it. This feature may change in the future.",
        !p.friendClausesEnabled() && n.ImportPres().Len()>0).values())
}

func (p *scopedProgramImport) programIn(s *sourcebase.AttributeScope,n *ast.PProgram) []sourcebase.Message {
    if !p.friendClausesEnabled() && n.Friends.Len()>0 {
        return sourceGhostError(n.Friends.At(0),"Usage of experimental 'friendPkg' clauses is disallowed by default. Pass the flag --experimentalFriendClauses to allow it. This feature may change in the future.",true).values()
    }
    decls:=p.sortedByPosition.ApplyIn(s,n)
    var ids []ast.PDefLikeId
    for _,decl:=range decls {ids=append(ids,decl.Left.Values()...)}
    var idErrors []sourcebase.Message
    for _,id:=range ids {idErrors=scopedAppendMessages(idErrors,p.o.idWellDef.OutIn(s,id))}
    if len(idErrors)>0 { return idErrors }
    out:=p.globalDeclSatisfiesDepOrderIn(s,decls)
    inv:=make([]ast.PExpression,0,n.PkgInvariants.Len())
    for _,i:=range n.PkgInvariants.Values() { inv=append(inv,i.Inv) }
    invariantMessages:=p.oldExpressionMessages(inv)
    friends:=make([]ast.PExpression,0,n.Friends.Len())
    for _,f:=range n.Friends.Values() { friends=append(friends,f.Assertion) }
    out=scopedAppendMessages(out,invariantMessages)
    return scopedAppendMessages(out,p.oldExpressionMessages(friends))
}

func (p *scopedProgramImport) allChildren(n ast.PNode) []ast.PNode {
    var out []ast.PNode
    var collect func(ast.PNode)
    collect=func(parent ast.PNode) {
        for _,child:=range p.o.children.child.Apply(parent) {
            out=append(out,child)
            collect(child)
        }
    }
    collect(n)
    return out
}

func (p *scopedProgramImport) oldExpressionMessages(posts []ast.PExpression) []sourcebase.Message {
    var out []sourcebase.Message
    for _,post:=range posts {
        old:=false
        // Pinned allChildren excludes post itself and this check is POld,
        // not PLabeledOld/PBefore, unlike separate pure/spec rules.
        for _,child:=range p.allChildren(post) {
            if _,yes:=child.(*ast.POld); yes { old=true; break }
        }
        out=scopedAppendMessages(out,sourceGhostError(post,
            "'old' expressions cannot occur in import-preconditions, friend clause assertions, and package invariants",old).values())
    }
    return out
}

func (p *scopedProgramImport) computeSortedByPosition(_ *sourcebase.AttributeScope,n *ast.PProgram) []*ast.PVarDecl {
    found:=false
    for _,program:=range p.root.Programs.Values() {
        if scopedGlobalProgramEqual(program,n) { found=true; break }
    }
    if !found { panic(rt.NewIllegalArgumentException("requirement failed")) }
    var decls []*ast.PVarDecl
    for _,member:=range n.Declarations.Values() {
        switch d:=member.(type) {
        case *ast.PVarDecl: decls=append(decls,d)
        case *ast.PExplicitGhostMember:
            if x,ok:=d.Actual.(*ast.PVarDecl); ok { decls=append(decls,x) }
        }
    }
    scopedSortGlobalDeclsByPosition(decls,func(decl *ast.PVarDecl) (int,int) {
        pos,ok:=p.root.Positions.GetStart(decl)
        if !ok { util.Violation(fmt.Sprintf("Could not find the position information of node %v.",decl)) }
        return pos.Line,pos.Column
    })
    return decls
}

func (p *scopedProgramImport) GlobalVarDeclsSortedByDepsIn(s *sourcebase.AttributeScope,n *ast.PProgram) []*ast.PVarDecl {
    decls:=p.sortedByPosition.ApplyIn(s,n)
    if reasons:=p.globalDeclSatisfiesDepOrderIn(s,decls); len(reasons)!=0 {
        panic(rt.NewAssertionError("assertion failed"))
    }
    return append([]*ast.PVarDecl(nil),decls...)
}

func (p *scopedProgramImport) globalDeclSatisfiesDepOrderIn(s *sourcebase.AttributeScope,decls []*ast.PVarDecl) []sourcebase.Message {
    // Source Set.empty[Entity] and repeated immutable +. Keep its
    // compact/CHAMP factory transitions and actual hash/equality law.
    ops,known:=scalachamp.NewOps(scopedGlobalDependencyHashKnown,scopedGlobalDependencyEqualKnown,scopedGlobalDependencySame)
    if !known { panic(&scopedGlobalDependencyCollectionUnavailable{}) }
    visited,known:=scalachamp.Empty(ops,scalachamp.SetFactory)
    if !known { panic(&scopedGlobalDependencyCollectionUnavailable{}) }
    var out []sourcebase.Message
    seenAll:=func(deps []*st.GlobalVariable) bool {
        for _,g:=range deps {
            present,known:=visited.Contains(g)
            if !known { panic(&scopedGlobalDependencyCollectionUnavailable{}) }
            if !present { return false }
        }
        return true
    }
    for _,d:=range decls {
        for i,id:=range d.Left.Values() {
            covered:=true
            regular,ok:=p.o.EntityIn(s,id).(st.Regular)
            if !ok { util.Violation("found non-regular entity") }
            switch x:=regular.(type) {
            case *st.GlobalVariable:
                covered=seenAll(p.SamePkgDepsOfGlobalVarIn(s,x))
                next,known:=visited.Add(x)
                if !known { panic(&scopedGlobalDependencyCollectionUnavailable{}) }
                visited=next
            case *st.Wildcard:
                if d.Right.Len()>0 {
                    var init ast.PExpression
                    switch property.StrictAssignMode(d.Left.Len(),d.Right.Len()) {
                    case property.Single: init=d.Right.At(i)
                    case property.Multi: init=d.Right.At(0)
                    default: util.Violation("Expected this assignment mode to be unreachable")
                    }
                    deps,_,ok:=p.GlobalsExprDependsOnIn(s,init)
                    covered=!ok || seenAll(deps)
                }
            default:
                util.Violation(fmt.Sprintf("Expected this case to be unreachable, but resolved %v as a %v.",id,x))
            }
            out=scopedAppendMessages(out,sourceGhostError(d,"Currently, Gobra requires dependencies of a global variable to be declared before it.",!covered).values())
        }
    }
    return out
}

func (p *scopedProgramImport) SamePkgDepsOfGlobalVarIn(s *sourcebase.AttributeScope,g *st.GlobalVariable) []*st.GlobalVariable {
    deps,err,ok:=p.globalDependenciesIn(s,g)
    if !ok { util.Violation(fmt.Sprintf("found errors while computing dependencies of %v: %s",g,err)) }
    return deps
}

func (p *scopedProgramImport) GlobalsExprDependsOnIn(s *sourcebase.AttributeScope,exp ast.PExpression) ([]*st.GlobalVariable,string,bool) {
    enclosing:=p.enclosingPackage.ApplyIn(s,exp)
    if !enclosing.Defined { panic(rt.NewNoSuchElementException("None.get")) }
    var visited []st.Regular
    var globals []*st.GlobalVariable
    stack:=[]ast.PNode{exp}
    foundError:=""
    hasError:=false
    local:=p.o.assignability.local

    // Preserve the source collection order: dependencies (only for a
    // GlobalVariable) before visitedEntities, then evaluate the source
    // declaration/representative getter and push it onto the LIFO stack.
    addGlobal:=func(g *st.GlobalVariable) {
        if scopedSeenDependency(visited,g) { return }
        globals=append(globals,g)
        visited=append(visited,g)
        stack=append(stack,g.Decl)
    }
    addFunction:=func(f *st.Function) {
        if scopedSeenDependency(visited,f) { return }
        visited=append(visited,f)
        stack=append(stack,f.Decl)
    }
    addMethod:=func(m st.Regular) {
        if scopedSeenDependency(visited,m) { return }
        visited=append(visited,m)
        stack=append(stack,m.Rep())
    }
    samePackage:=func(n ast.PNode) bool {
        e:=p.enclosingPackage.ApplyIn(s,n)
        return e.Defined && ast.ScopedAstCaseClassEqual(e.Value,enclosing.Value)
    }
    for len(stack)>0 && !hasError {
        n:=stack[len(stack)-1]
        stack=stack[:len(stack)-1]
        // The entire strict reflexiveAllChildren Vector precedes foreach;
        // finding an error stops the next stack iteration, not this vector.
        for _,c:=range append([]ast.PNode{n},p.allChildren(n)...) {
            switch x:=c.(type) {
            case *ast.PNamedOperand:
                resolved,ok:=p.o.ambiguity.ResolveIn(s,x)
                if !ok { continue }
                switch kind:=resolved.(type) {
                case *ap.GlobalVariable:
                    if !p.o.def.EnclosingGhostIn(s,x) && kind.Symb.Context()==local { addGlobal(kind.Symb) }
                case *ap.Function:
                    if !p.o.def.EnclosingGhostIn(s,x) && kind.Symb.Context()==local { addFunction(kind.Symb) }
                }
            case *ast.PDot:
                resolved,ok:=p.o.ambiguity.ResolveIn(s,x)
                if !ok { continue }
                switch kind:=resolved.(type) {
                case *ap.ReceivedMethod:
                    // Scala has two separate guarded patterns. A failed
                    // first guard restarts the ghost query before testing
                    // package and context; do not cache/hoist this query.
                    if !p.o.def.EnclosingGhostIn(s,x) {
                        _,dynamic:=p.o.underlying.UnderlyingTypeIn(s,p.o.ExprTypeIn(s,kind.Recv)).(*st.InterfaceT)
                        if dynamic && kind.Symb.Context()==local {
                            foundError=fmt.Sprintf("Calls to dynamically-bound non-ghost methods are not allowed in initialization code, but found %v.",x)
                            hasError=true
                            continue
                        }
                    }
                    if !p.o.def.EnclosingGhostIn(s,x) && samePackage(x) && kind.Symb.Context()==local { addMethod(kind.Symb) }
                case *ap.MethodExpr:
                    if !p.o.def.EnclosingGhostIn(s,x) {
                        _,dynamic:=p.o.underlying.UnderlyingTypeIn(s,p.o.SymbTypeIn(s,kind.Typ)).(*st.InterfaceT)
                        if dynamic && kind.Symb.Context()==local {
                            foundError=fmt.Sprintf("Calls to dynamically-bound non-ghost methods are not allowed in initialization code, but found %v.",x)
                            hasError=true
                            continue
                        }
                    }
                    if !p.o.def.EnclosingGhostIn(s,x) && samePackage(x) && kind.Symb.Context()==local { addMethod(kind.Symb) }
                }
            }
        }
    }
    if hasError { return nil,foundError,false }
    return globals,"",true
}

func scopedSeenDependency(visited []st.Regular,n st.Regular) bool {
    for _,e:=range visited { if scopedDependencyEntityEqual(e,n) { return true } }
    return false
}

// Seq.contains evaluates stored == incoming in source order; callers
// stop at the first true result. Do not translate unavailable syntax
// products into inequality or a successful semantic diagnostic.
type scopedGlobalDependencyCollectionUnavailable struct{}
func (*scopedGlobalDependencyCollectionUnavailable) Error() string {
    return "unresolved pinned global dependency collection product"
}

func scopedDependencyEntityEqual(a,b st.Regular) bool {
    equal,known:=scopedGlobalDependencyEqualKnown(a,b)
    if !known { panic(&scopedGlobalDependencyCollectionUnavailable{}) }
    return equal
}

// Shared pinned DependencyAnalysis rule for the independent ordinary global
// member checker. Wildcard declarations are not considered cyclic here.
func (p *scopedProgramImport) AcyclicGlobalDeclarationIn(s *sourcebase.AttributeScope,d *ast.PVarDecl) property.PropertyResult {
    result:=property.SuccessProp()
    for _,id:=range d.Left.Values() {
        switch x:=p.o.EntityIn(s,id).(type) {
        case *st.GlobalVariable:
            deps,err,ok:=p.globalDependenciesIn(s,x)
            if !ok {
                result=result.And(property.FailedProp(func() string { return err },true))
                continue
            }
            cyclic:=false
            for _,dep:=range deps { if scopedDependencyEntityEqual(dep,x) { cyclic=true; break } }
            result=result.And(property.FailedProp(func() string { return fmt.Sprintf("The declaration of %v is cyclical",id) },cyclic))
        case *st.Wildcard:
        default:
            util.Violation(fmt.Sprintf("Unexpected entity %v found",x))
        }
    }
    return result
}

func (p *scopedProgramImport) globalDependenciesIn(s *sourcebase.AttributeScope,g *st.GlobalVariable) ([]*st.GlobalVariable,string,bool) {
    if !g.ExpOpt.IsDefined() { return nil,"",true }
    return p.GlobalsExprDependsOnIn(s,g.ExpOpt.Get())
}


// Original acyclicGlobalDeclaration: strict left.map actual result
// for every declaration, including wildcard success occurrence, then
// PropertyResult.bigAnd folds the completed Vector through source And.
// Existing dependency traversal's independently bounded projection is
// not promoted to a broader source collection/identity certificate.
func(p *scopedProgramImport)sourceAcyclicGlobalDeclarationIn(s *sourcebase.AttributeScope,d *ast.PVarDecl)property.ScopedSourcePropertyResult{
    results:=make([]property.ScopedSourcePropertyResult,d.Left.Len())
    for i:=range results{
        id:=d.Left.At(i)
        switch x:=p.o.EntityIn(s,id).(type){
        case *st.GlobalVariable:
            deps,err,ok:=p.globalDependenciesIn(s,x)
            if !ok{
                results[i]=property.ScopedSourceFailedProp(func()string{return err},true)
                continue
            }
            cyclic:=false
            for _,dep:=range deps{if scopedDependencyEntityEqual(dep,x){cyclic=true;break}}
            if cyclic{results[i]=property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("The declaration of %v is cyclical",id)},true)}else{results[i]=property.ScopedSourceSuccessProp()}
        case *st.Wildcard:
            results[i]=property.ScopedSourceSuccessProp()
        default:
            util.Violation(fmt.Sprintf("Unexpected entity %v found",x))
        }
    }
    result:=property.ScopedSourceSuccessProp()
    for _,entry:=range results{result=result.And(entry)}
    return result
}
