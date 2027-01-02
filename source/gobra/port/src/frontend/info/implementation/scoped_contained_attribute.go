// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Enclosing.scala:150-157; Kiama 2.3.0 ParamAttributeKey.scala:17-32,
// AttributionCore.scala:94-138. Dormant contained attribute prerequisite.
package implementation

import (
    "sync"
    "unicode/utf8"

    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
)

type scopedContainedEqualityUnavailable struct{}
func (*scopedContainedEqualityUnavailable) Error() string {
    return "scoped contained attribute requires exact source AST structural parameter equality"
}

// These are actual admitted source case-class classes, not arbitrary native
// node implementations or a fallback dynamic type/Go pointer comparator.
// All admitted native carriers are concrete nonnil pointers. Equality of
// distinct values in the same class requires separate source evidence.
func scopedContainedClass(n ast.PNode) (uint8,bool) {
    switch v:=n.(type) {
    case *ast.PPackage:return 1,v!=nil
    case *ast.PProgram:return 2,v!=nil
    case *ast.PBlock:return 3,v!=nil
    case *ast.POutline:return 4,v!=nil
    case *ast.PFunctionDecl:return 5,v!=nil
    case *ast.PMethodDecl:return 6,v!=nil
    case *ast.PClosureDecl:return 7,v!=nil
    case *ast.PFunctionLit:return 8,v!=nil
    case *ast.PIfStmt:return 9,v!=nil
    case *ast.PForStmt:return 10,v!=nil
    case *ast.PShortForRange:return 11,v!=nil
    case *ast.PAssForRange:return 12,v!=nil
    case *ast.PIfClause:return 13,v!=nil
    default:return 0,false
    }
}

// Restricted case-class equality witness: same source occurrence is
// reflexive; distinct source constructor classes cannot be equal. For the
// same class admit only these exact constructor-field proofs. In particular
// a distinct Go address is NOT evidence of distinct Scala product value.
func scopedContainedEqual(a,b ast.PNode) (bool,bool) {
    ac,ak:=scopedContainedClass(a)
    bc,bk:=scopedContainedClass(b)
    if !ak||!bk{return false,false}
    if a==b{return true,true}
    if ac!=bc{return false,true}
    switch l:=a.(type) {
    case *ast.PBlock:
        r:=b.(*ast.PBlock)
        if l.Stmts.Len()!=r.Stmts.Len(){return false,true}
        // The source PBlock constructor has one Vector field; two empty
        // vectors are equal. Nonempty equal-length distinct blocks are not
        // admitted without their complete statement equality law.
        if l.Stmts.Len()==0{return true,true}
    case *ast.PFunctionDecl:
        r:=b.(*ast.PFunctionDecl)
        if l.Id!=nil&&r.Id!=nil&&utf8.ValidString(l.Id.Name)&&utf8.ValidString(r.Id.Name)&&l.Id.Name!=r.Id.Name{return false,true}
    case *ast.PMethodDecl:
        r:=b.(*ast.PMethodDecl)
        if l.Id!=nil&&r.Id!=nil&&utf8.ValidString(l.Id.Name)&&utf8.ValidString(r.Id.Name)&&l.Id.Name!=r.Id.Name{return false,true}
    }
    return false,false
}

// The source curried paramAttr takes l as its structural argument and r as
// the identity-keyed receiver. Keep the receiver with the native argument
// only so normalization can compare candidates for that receiver, never
// compare unrelated scopes or install a process-global interner.
type scopedContainedParam struct { left,receiver ast.PNode }
func (p scopedContainedParam) String() string { return p.left.String() }

type scopedContainedAttribute struct {
    parent scopedNodeRelation
    mu sync.Mutex
    // These representatives are retained only by this owner. Within the
    // admitted domain they normalize exactly structural-equal argument
    // classes for each identity receiver, and strongly own the known nodes
    // as the source key does. The owning concrete tree already retains them.
    keys map[ast.PNode][]ast.PNode
    param *sourcebase.ScopedParamAttribute[scopedContainedParam,ast.PNode,bool,ast.PNode]
}

func newScopedContainedAttribute(parent scopedNodeRelation) *scopedContainedAttribute {
    if parent==nil { panic("scoped contained attribute requires its concrete tree relation") }
    t:=&scopedContainedAttribute{parent:parent}
    t.param=&sourcebase.ScopedParamAttribute[scopedContainedParam,ast.PNode,bool,ast.PNode]{
        Name:"contained",Node:nodeReceiver[ast.PNode],Normalize:t.normalize,
        Compute:t.computeIn,AbandonNormalizedKey:t.abandon,
    }
    return t
}

// Normalize only within the current receiver's memo-key domain. The real
// scoped parameter attribute already holds that receiver's monitor. This
// owner-local lock protects the representative lists across receivers; it
// never encloses an attribute callback, formatting, or a tree query.
func (t *scopedContainedAttribute) normalize(arg scopedContainedParam) ast.PNode {
    if _,ok:=scopedContainedClass(arg.left);!ok { panic(&scopedContainedEqualityUnavailable{}) }
    if _,ok:=scopedContainedClass(arg.receiver);!ok { panic(&scopedContainedEqualityUnavailable{}) }
    t.mu.Lock()
    defer t.mu.Unlock()
    // A previously admitted equal reference is exact without consulting
    // any same-class unsupported candidate. Otherwise all retained keys
    // must have an exact equality witness before a new key is admitted.
    // Normalization is a pure selection: it does not retain a new candidate
    // before the actual memo has installed its incomplete entry.
    for _,prior:=range t.keys[arg.receiver] { if prior==arg.left { return prior } }
    for _,prior:=range t.keys[arg.receiver] {
        equal,known:=scopedContainedEqual(prior,arg.left)
        if !known { panic(&scopedContainedEqualityUnavailable{}) }
        if equal { return prior }
    }
    return arg.left
}

// This runs only in Compute of a newly claimed memo entry, under the same
// receiver monitor. A normalization hit cannot reach Compute: its key is
// still live (or incomplete and rejected as a cycle). No representative
// is retained if normalization or the claim transition fails before this.
func (t *scopedContainedAttribute) register(arg scopedContainedParam) {
    t.mu.Lock()
    defer t.mu.Unlock()
    if t.keys==nil { t.keys=make(map[ast.PNode][]ast.PNode) }
    t.keys[arg.receiver]=append(t.keys[arg.receiver],arg.left)
}

// The actual incomplete memo entry has already been removed, and its
// receiver monitor is still held. Retire that exact normalized key only;
// do not run structural comparison or disturb another representative, and
// clear the dead pointer in the backing slice.
func (t *scopedContainedAttribute) abandon(receiver,key ast.PNode) {
    t.mu.Lock()
    defer t.mu.Unlock()
    keys:=t.keys[receiver]
    for i,prior:=range keys {
        if prior!=key { continue }
        copy(keys[i:],keys[i+1:])
        keys[len(keys)-1]=nil
        keys=keys[:len(keys)-1]
        if len(keys)==0 { delete(t.keys,receiver) } else { t.keys[receiver]=keys }
        return
    }
}

func (t *scopedContainedAttribute) ContainedIn(s *sourcebase.AttributeScope,left,receiver ast.PNode) bool {
    if s==nil||t==nil||t.param==nil { panic(&scopedContainedEqualityUnavailable{}) }
    // Check before Node(receiver) in the actual parameter attribute.
    if _,known:=scopedContainedClass(receiver);!known { panic(&scopedContainedEqualityUnavailable{}) }
    return t.param.ApplyIn(s,scopedContainedParam{left:left,receiver:receiver},receiver)
}

func (t *scopedContainedAttribute) computeIn(s *sourcebase.AttributeScope,arg scopedContainedParam,receiver ast.PNode) bool {
    if arg.receiver!=receiver { panic(&scopedContainedEqualityUnavailable{}) }
    // The actual memo installed this invocation's incomplete claim before
    // entering Compute. From now on any failed evaluation or evidence
    // capture retires the claim and its representative together.
    t.register(arg)
    equal,known:=scopedContainedEqual(arg.left,receiver)
    if !known { panic(&scopedContainedEqualityUnavailable{}) }
    if equal { return true }
    // Scala stable pattern case `r` uses structural equality. Then the
    // extractor tree.parent(p) requires exactly one parent of l, not r.
    // Recursive call changes the parameter and retains the same receiver
    // and scope, including cycle detection and evidence replay.
    if parents:=t.parent.Apply(arg.left);len(parents)==1 {
        return t.ContainedIn(s,parents[0],receiver)
    }
    return false
}
