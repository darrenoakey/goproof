// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// Desugar.scala:199-205,373-389; Source.scala:24,71; Silver Position.scala:92-99.
// Dormant original FunctionContext identity and immutable Map domain.
// Scala 2.13.18 SyntheticMethods, MurmurHash3 and constructor/mixin order.
// No legacy pointer-key fallback or public activation.
package desugar

import (
    "unicode/utf8"

    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/frontend/info"
    "gobra-direct/frontend/info/implementation"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/reporting"
    "gobra-direct/util"
    "gobra-direct/viper/rt"
    vpr "gobra-direct/viper/silver"
)

// A fresh source Tuple2(Meta,TypeInfo) is represented by this fresh object.
// Meta is the actual Parser.Single from the declaring owner, not a pointer
// shortcut for entity.rep. Owner is the second actual getTypeInfo result.
type scopedFunctionIdentity struct {
    meta *reporting.ParserSingle
    owner *implementation.TypeInfoImpl
}

func (d *desugarer) scopedFunctionIdentity(id ast.PIdnNode,ti info.TypeInfo) *scopedFunctionIdentity {
    a:=d.scopedAttribution
    if a==nil {panic(scopedLoweringAttributionUnavailable{stage:"function identity scope"})}
    entity:=d.loweringRegular(ti,id)
    rep:=entity.Rep()
    metaOwner:=contextInfo(entity.Context()).GetTypeInfo()
    meta:=d.meta(rep,metaOwner)
    owner:=a.owner(contextInfo(entity.Context()).GetTypeInfo())
    return &scopedFunctionIdentity{meta:meta,owner:owner}
}

func scopedFunctionLineEqual(left,right vpr.HasLineColumn) (bool,bool) {
    l,lok:=left.(*vpr.LineColumnPosition)
    r,rok:=right.(*vpr.LineColumnPosition)
    if !lok||!rok||l==nil||r==nil{return false,false}
    for _,v:=range []int{l.Line(),l.Column(),r.Line(),r.Column()} {
        if int(int32(v))!=v{return false,false}
    }
    return l.Line()==r.Line()&&l.Column()==r.Column(),true
}

func scopedFunctionPositionEqual(left,right *vpr.SourcePosition) (bool,bool) {
    // SourcePosition is a concrete StructuralEquality class. Its defining
    // members are file,start,end. Identical retained file witnesses and
    // explicit nulls are known. Distinct admitted default Unix/Zip
    // paths use their actual provider equality; unresolved provider
    // identity or encoding is still an explicit technical refusal.
    if left==nil||right==nil{return left==right,true}
    if left==right{return true,true}
    lf,rf:=left.File(),right.File()
    if lf==nil||rf==nil {
        if lf!=rf{return false,true}
    }else if lf!=rf{
        equal,known:=rt.SourceCanonicalPathEqual(lf,rf)
        if !known||!equal{return equal,known}
    }
    equal,known:=scopedFunctionLineEqual(left.Start(),right.Start())
    if !known||!equal{return equal,known}
    le,lok:=left.End().Unpack()
    re,rok:=right.End().Unpack()
    if lok!=rok{return false,true}
    if !lok{return true,true}
    return scopedFunctionLineEqual(le,re)
}

func scopedFunctionIdentityEqual(left,right *scopedFunctionIdentity) (bool,bool) {
    if left==nil||right==nil||left.meta==nil||right.meta==nil||
        left.owner==nil||right.owner==nil{return false,false}
    if left==right{return true,true}
    // Parser.Single(pnode,src), unannotated Origin(pos,tag), then TypeInfo.
    // Source TypeInfoImpl is not a case class and has no equals override.
    equal,known:=ast.ScopedAstExactProductEqual(left.meta.PNode,right.meta.PNode)
    if !known||!equal{return equal,known}
    lo,lok:=left.meta.Src.(reporting.Origin)
    ro,rok:=right.meta.Src.(reporting.Origin)
    if !lok||!rok{return false,false}
    equal,known=scopedFunctionPositionEqual(lo.Pos,ro.Pos)
    if !known||!equal{return equal,known}
    if !utf8.ValidString(lo.SourceTag)||!utf8.ValidString(ro.SourceTag){return false,false}
    if lo.SourceTag!=ro.SourceTag{return false,true}
    return left.owner==right.owner,true
}

// SourcePosition is not a case class. Common.StructuralEquality declares an
// eager override val hashCode = generateHashCode(equalityDefiningMembers).
// Position.scala:98-99 initializes that ordinary class field to
// file :: start :: end :: Nil only in the class body. In the pinned
// Scala 2.13.18 compiler Erasure.scala:430-455 inserts trait constructors
// after superclass construction and before the rest; Constructors.scala:
// 643-659 emits non-PRESUPER, non-PARAMACCESSOR val initialization after
// that prefix. Thus the trait initializer reads the uninitialized null
// List field. Common.generateHashCode takes it as ONE vararg member,
// starts at zero and adds zero for null: the retained eager hash is 0.
// Equality still compares the later actual structural List and its
// concrete LineColumnPosition and Option products above. Do not recompute
// that List's nonzero hash after construction or substitute a case hash.
// A null origin position also has Scala Any.## == 0.
func scopedFunctionPositionHash(*vpr.SourcePosition) uint32 {return 0}

// Actual Scala Tuple2(Parser.Single(pnode,Origin(pos,tag)),TypeInfo).
// Each constructor hash consumes original field hashes in order. Reuse
// the existing named AST hash domain and the same generation-admitted
// legal native TypeInfo Object identity witness as the other source
// collections, not a new per-map seed or Go pointer address.
func scopedFunctionIdentityHash(key *scopedFunctionIdentity,domain *ast.SourceNameManagerKeyHashDomain,
    generation *info.ScopedTypeInfoGenerationID)(uint32,bool) {
    if key==nil||key.meta==nil||key.owner==nil||domain==nil{return 0,false}
    pnode,ok:=domain.Hash(key.meta.PNode)
    if !ok{return 0,false}
    origin,ok:=key.meta.Src.(reporting.Origin)
    if !ok{return 0,false}
    tag,ok:=util.ScalaUTF16StringHash(origin.SourceTag)
    if !ok{return 0,false}
    originHash,ok:=util.ScalaCaseClassValueHash("Origin",scopedFunctionPositionHash(origin.Pos),tag)
    if !ok{return 0,false}
    meta,ok:=util.ScalaCaseClassValueHash("Single",pnode,originHash)
    if !ok{return 0,false}
    owner,ok:=key.owner.ScopedSourceIdentityHash(generation)
    if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Tuple2",meta,owner)
}

// HashMap.updated tests AnyRef.eq on duplicate values, not case-class
// equals. The actual private FunctionContext.addSubst call sites supply
// precisely Parameter.In, Parameter.Out, LocalVar, Deref and BoundVar
// concrete reference objects (parameter/receiver, alias, captured pointer,
// switch binding, call alias and quantifier). All have nonzero-sized
// translated concrete pointer carriers. Check both before comparing; an
// unrelated native Expr embedding/interface or nil is not source evidence.
func scopedFunctionSubstitutionValueAdmitted(value in.Expr)bool {
    switch x:=value.(type){
    case *in.ParameterIn:return x!=nil
    case *in.ParameterOut:return x!=nil
    case *in.LocalVar:return x!=nil
    case *in.Deref:return x!=nil
    case *in.BoundVar:return x!=nil
    default:return false
    }
}
func scopedFunctionSubstitutionValueIdentity(left,right in.Expr)(bool,bool) {
    if !scopedFunctionSubstitutionValueAdmitted(left)||!scopedFunctionSubstitutionValueAdmitted(right){return false,false}
    return left==right,true
}

type scopedFunctionBindings struct {
    scope *sourcebase.AttributeScope
    generation *info.ScopedTypeInfoGenerationID
    values scalachamp.Map[*scopedFunctionIdentity,in.Expr]
}

func newScopedFunctionBindings(a *scopedLoweringAttribution) *scopedFunctionBindings {
    // Source Map.empty uses compact maps through four distinct keys then
    // its native immutable HashMap promotion using the exact product law.
    // No size limit; unresolved individual source hash/equality operands
    // still fail closed at the operation that demands them.
    domain:=ast.NewSourceNameManagerKeyHashDomain()
    keys,known:=scalachamp.NewOps(
        func(key *scopedFunctionIdentity)(uint32,bool){return scopedFunctionIdentityHash(key,domain,a.generation)},
        scopedFunctionIdentityEqual,
        func(x,y *scopedFunctionIdentity)(bool,bool){return x==y,true})
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"function identity domain"})}
    ops,known:=scalachamp.NewMapOps(keys,scopedFunctionSubstitutionValueIdentity)
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"function identity map ops"})}
    values,known:=scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"function identity map factory"})}
    return &scopedFunctionBindings{scope:a.scope,generation:a.generation,values:values}
}

func (d *desugarer) scopedFunctionBindings(ctx *functionContext) *scopedFunctionBindings {
    a:=d.scopedAttribution
    if a==nil||len(ctx.substitutions)!=0 {
        panic(scopedLoweringAttributionUnavailable{stage:"function context mixed attribution"})
    }
    b:=ctx.scopedSubstitutions
    if b==nil {return newScopedFunctionBindings(a)}
    if b.scope!=a.scope||b.generation!=a.generation {
        panic(scopedLoweringAttributionUnavailable{stage:"function context scope/generation"})
    }
    return b
}

func (d *desugarer) loweringLookupSubst(ctx *functionContext,id ast.PIdnNode,ti info.TypeInfo) (in.Expr,bool) {
    if d.scopedAttribution==nil {
        if ctx.scopedSubstitutions!=nil{panic(scopedLoweringAttributionUnavailable{stage:"function context ordinary lookup"})}
        return ctx.lookup(id,ti)
    }
    key:=d.scopedFunctionIdentity(id,ti)
    bindings:=d.scopedFunctionBindings(ctx)
    value,found,known:=bindings.values.Get(key)
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"function substitution lookup"})}
    return value,found
}

func (d *desugarer) loweringAddSubst(ctx *functionContext,id ast.PIdnNode,to in.Expr,ti info.TypeInfo) {
    if d.scopedAttribution==nil {
        if ctx.scopedSubstitutions!=nil{panic(scopedLoweringAttributionUnavailable{stage:"function context ordinary update"})}
        ctx.addSubst(id,to,ti)
        return
    }
    key:=d.scopedFunctionIdentity(id,ti)
    bindings:=d.scopedFunctionBindings(ctx)
    values,known:=bindings.values.Updated(key,to)
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"function substitution update or hash promotion"})}
    // Source copy shares persistent Map; only this context's variable
    // receives the new immutable map, never mutate an earlier context.
    ctx.scopedSubstitutions=&scopedFunctionBindings{scope:bindings.scope,generation:bindings.generation,values:values}
}
