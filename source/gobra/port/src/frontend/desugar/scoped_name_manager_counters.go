// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// Desugar.scala:5210–5237, 5304–5310; Scala 2.13.18 immutable Map.
// Dormant source consumer: no current desugarer constructor installs
// scoped attribution. Unknown source key operations cannot fall back to
// the legacy pointer maps. No iteration law is claimed for identity hashes.
package desugar

import (
    "strconv"
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/info"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/rt"
)

type scopedNameManagerCounters struct {
    attribution *scopedLoweringAttribution
    nonceCounter scalachamp.Map[ast.PCodeRoot,int32]
    scopeCounter scalachamp.Map[ast.PCodeRoot,int32]
    scopeMap scalachamp.Map[ast.PScope,int32]
    dupInv int32
}

// The source AST keys are retained references to concrete case classes.
// This is solely CHAMP's source reference-equality optimization, never
// the Map key equality relation. Unsupported representations are unknown.
func scopedNameManagerReference(n ast.PNode) bool {
    switch n:=n.(type) {
    case *ast.PAdtClause: return n!=nil
    case *ast.PAdtType: return n!=nil
    case *ast.PAssForRange: return n!=nil
    case *ast.PBlock: return n!=nil
    case *ast.PClosureDecl: return n!=nil
    case *ast.PClosureImplProof: return n!=nil
    case *ast.PClosureSpecDecl: return n!=nil
    case *ast.PDomainAxiom: return n!=nil
    case *ast.PDomainFunction: return n!=nil
    case *ast.PDomainType: return n!=nil
    case *ast.PExists: return n!=nil
    case *ast.PExprSwitchStmt: return n!=nil
    case *ast.PFPredicateDecl: return n!=nil
    case *ast.PForStmt: return n!=nil
    case *ast.PForall: return n!=nil
    case *ast.PFunctionDecl: return n!=nil
    case *ast.PFunctionType: return n!=nil
    case *ast.PIfStmt: return n!=nil
    case *ast.PInterfaceType: return n!=nil
    case *ast.PLet: return n!=nil
    case *ast.PMPredicateDecl: return n!=nil
    case *ast.PMPredicateSig: return n!=nil
    case *ast.PMatchExpCase: return n!=nil
    case *ast.PMatchExpDefault: return n!=nil
    case *ast.PMatchStmtCase: return n!=nil
    case *ast.PMethodDecl: return n!=nil
    case *ast.PMethodImplementationProof: return n!=nil
    case *ast.PMethodSig: return n!=nil
    case *ast.PPackage: return n!=nil
    case *ast.PPreamble: return n!=nil
    case *ast.PProgram: return n!=nil
    case *ast.PSelectStmt: return n!=nil
    case *ast.PShortForRange: return n!=nil
    case *ast.PStructType: return n!=nil
    case *ast.PTypeSwitchStmt: return n!=nil
    default:return false
    }
}

func scopedNameCounterMap[K ast.PNode](domain *ast.SourceNameManagerKeyHashDomain) scalachamp.Map[K,int32] {
    keyOps,ok:=scalachamp.NewOps(
        func(n K)(uint32,bool){return domain.Hash(n)},
        func(a,b K)(bool,bool){return ast.ScopedAstExactProductEqual(a,b)},
        func(a,b K)(bool,bool){
            if !scopedNameManagerReference(a)||!scopedNameManagerReference(b){return false,false}
            return ast.PNode(a)==ast.PNode(b),true
        })
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:"NameManager key operations"})}
    ops,ok:=scalachamp.NewMapOps(keyOps,func(a,b int32)(bool,bool){
        // Actual source updates to a present key increment its Int value.
        // Distinct Int values cannot be the same boxed reference. An
        // unexpected equal update would require boxed identity evidence.
        return false,a!=b
    })
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:"NameManager map operations"})}
    result,ok:=scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:"NameManager empty map"})}
    return result
}

func newScopedNameManagerCounters(a *scopedLoweringAttribution) *scopedNameManagerCounters {
    if a==nil||a.scope==nil||a.generation==nil {
        panic(scopedLoweringAttributionUnavailable{stage:"NameManager request scope/generation"})
    }
    domain:=ast.NewSourceNameManagerKeyHashDomain()
    return &scopedNameManagerCounters{
        attribution:a,
        nonceCounter:scopedNameCounterMap[ast.PCodeRoot](domain),
        scopeCounter:scopedNameCounterMap[ast.PCodeRoot](domain),
        scopeMap:scopedNameCounterMap[ast.PScope](domain),
    }
}

// A manager cannot switch modes or generations after construction: that
// would silently discard source counter history. The ordinary constructor
// continues to allocate only its legacy maps until scoped activation.
func (m *nameManager) scopedCounters() *scopedNameManagerCounters {
    a:=m.owner.scopedAttribution
    c:=m.scopedNames
    if a==nil&&c==nil{return nil}
    if a==nil||c==nil||c.attribution!=a {
        panic(scopedLoweringAttributionUnavailable{stage:"NameManager construction mode"})
    }
    return c
}
func scopedNameCounterOrZero[K ast.PNode](m scalachamp.Map[K,int32],k K,stage string) int32 {
    v,ok:=m.GetOrElse(k,func()(int32,bool){return 0,true})
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:stage})}
    return v
}
func scopedNameCounterUpdated[K ast.PNode](m scalachamp.Map[K,int32],k K,v int32,stage string) scalachamp.Map[K,int32] {
    result,ok:=m.Updated(k,v)
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:stage})}
    return result
}

func (c *scopedNameManagerCounters) maybeRegister(d *desugarer,s ast.PScope,ctx info.ExternalTypeInfo) {
    present,ok:=c.scopeMap.Contains(s)
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:"NameManager scope membership"})}
    if !present {
        root:=ast.PCodeRoot(d.loweringCodeRoot(ctx,s))
        value:=scopedNameCounterOrZero(c.scopeCounter,root,"NameManager scope counter")
        c.scopeMap=scopedNameCounterUpdated(c.scopeMap,s,value,"NameManager scope insertion")
        c.scopeCounter=scopedNameCounterUpdated(c.scopeCounter,root,value+1,"NameManager scope counter increment")
    }
}
func (c *scopedNameManagerCounters) scopeID(s ast.PScope) int32 {
    value,present,known:=c.scopeMap.Get(s)
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"NameManager scope lookup"})}
    if !present{panic(rt.NewNoSuchElementException("key not found: "+s.String()))}
    return value
}
func (c *scopedNameManagerCounters) fresh(d *desugarer,s ast.PNode,ctx info.ExternalTypeInfo) string {
    root:=ast.PCodeRoot(d.loweringCodeRoot(ctx,s))
    value:=scopedNameCounterOrZero(c.nonceCounter,root,"NameManager nonce counter")
    result:="N"+strconv.Itoa(int(value))
    c.nonceCounter=scopedNameCounterUpdated(c.nonceCounter,root,value+1,"NameManager nonce increment")
    return result
}
