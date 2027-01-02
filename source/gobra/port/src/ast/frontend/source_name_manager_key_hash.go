// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// Ast.scala named constructor products and Desugar.scala:5210–5237,
// 5304–5310. Scala 2.13.18 SyntheticMethods.scala and MurmurHash3.scala.
// Dormant NameManager and cache structural-key hash prerequisite.
// Exceptional source numeric hash cases remain explicitly unavailable.
package frontend

import (
    "hash/maphash"
    "gobra-direct/util"
)

// SourceNameManagerKeyHashDomain retains the same process-stable native
// identity-hash witness used by the concrete owner/receiver products.
// PositionManager and NumBase are ordinary reference classes in Scala;
// the same source object must have the same hash in each product, not a
// separate legal number per NameManager, cache or receiver. JVM numeric
// identity hashes remain unspecified across executions.
type SourceNameManagerKeyHashDomain struct { seed *maphash.Seed }

func NewSourceNameManagerKeyHashDomain() *SourceNameManagerKeyHashDomain {
    seed:=util.ScalaSourceObjectIdentitySeed()
    return &SourceNameManagerKeyHashDomain{seed:&seed}
}

func (d *SourceNameManagerKeyHashDomain) positionHash(p *PositionManager)(uint32,bool) {
    if d==nil||d.seed==nil||p==nil{return 0,false}
    return uint32(maphash.Comparable(*d.seed,p)),true
}
func (d *SourceNameManagerKeyHashDomain) numBaseHash(b util.NumBase)(uint32,bool) {
    if d==nil||d.seed==nil||!scopedExactAstNumBase(b){return 0,false}
    return uint32(maphash.Comparable(*d.seed,b)),true
}

// Source.scala PackageInfo's Objects.hash(id), not its pointer or ViperID.
func nameManagerPackageInfoHash(p *PackageInfo)(uint32,bool) {
    if p==nil||p.ID()!=p.UniquePath+" - "+p.Name{return 0,false}
    h,ok:=util.ScalaUTF16StringHash(p.ID())
    return 31+h,ok
}
type nameManagerHashField func()(uint32,bool)
type nameManagerASTHasher struct {
    domain *SourceNameManagerKeyHashDomain
    active map[PNode]bool
}

func (d *SourceNameManagerKeyHashDomain) Hash(n PNode)(uint32,bool) {
    if d==nil||d.seed==nil{return 0,false}
    h:=nameManagerASTHasher{domain:d,active:make(map[PNode]bool)}
    return h.node(n)
}

func nameManagerCaseHash(name string,fields ...nameManagerHashField)(uint32,bool) {
    hashes:=make([]uint32,0,len(fields))
    for _,field:=range fields {
        h,known:=field()
        if !known{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaCaseClassValueHash(name,hashes...)
}
func (h *nameManagerASTHasher) product(n PNode,name string,fields ...nameManagerHashField)(uint32,bool) {
    if h.active[n]{return 0,false}
    h.active[n]=true
    defer delete(h.active,n)
    return nameManagerCaseHash(name,fields...)
}
func nameManagerNodeVectorHash[T PNode](h *nameManagerASTHasher,values []T)(uint32,bool) {
    hashes:=make([]uint32,0,len(values))
    for _,n:=range values{
        v,ok:=h.node(n)
        if !ok{return 0,false}
        hashes=append(hashes,v)
    }
    return util.ScalaVectorValueHash(hashes),true
}
func nameManagerBoolHash(b bool)(uint32,bool) { if b{return 1231,true};return 1237,true }
func nameManagerBoolVectorHash(values []bool)(uint32,bool) {
    hashes:=make([]uint32,0,len(values))
    for _,b:=range values {v,_:=nameManagerBoolHash(b);hashes=append(hashes,v)}
    return util.ScalaVectorValueHash(hashes),true
}
func nameManagerStringVectorHash(values []string)(uint32,bool) {
    hashes:=make([]uint32,0,len(values))
    for _,s:=range values {v,ok:=util.ScalaUTF16StringHash(s);if !ok{return 0,false};hashes=append(hashes,v)}
    return util.ScalaVectorValueHash(hashes),true
}
func nameManagerNodeOptionHash[T PNode](h *nameManagerASTHasher,o SourceAstOption[T])(uint32,bool) {
    if o.IsEmpty(){return util.ScalaCaseClassValueHash("None")}
    v,ok:=h.node(o.Get())
    if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Some",v)
}
// Actual Ast.scala PPredConstructor field is Vector[Option[PExpression]];
// each Option product is hashed before the original Vector element hash.
func nameManagerNodeOptionVectorHash[T PNode](h *nameManagerASTHasher,values []SourceAstOption[T])(uint32,bool) {
    hashes:=make([]uint32,0,len(values))
    for _,o:=range values {
        v,ok:=nameManagerNodeOptionHash(h,o)
        if !ok{return 0,false}
        hashes=append(hashes,v)
    }
    return util.ScalaVectorValueHash(hashes),true
}
func nameManagerBodyHash(h *nameManagerASTHasher,o SourceAstOption[*SourceBodyPair])(uint32,bool) {
    if o.IsEmpty(){return util.ScalaCaseClassValueHash("None")}
    p:=o.Get()
    if p==nil{return 0,false}
    first,ok:=h.node(p.First())
    if !ok{return 0,false}
    second,ok:=h.node(p.Second())
    if !ok{return 0,false}
    pair,ok:=util.ScalaCaseClassValueHash("Tuple2",first,second)
    if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Some",pair)
}

func (h *nameManagerASTHasher) node(n PNode)(uint32,bool) {
    switch x:=n.(type){
    case *PNilLit:
        if x==nil{return 0,false}
        return h.product(x,"PNilLit")
    case *PIota:
        if x==nil{return 0,false}
        return h.product(x,"PIota")
    case *PEmptyStmt:
        if x==nil{return 0,false}
        return h.product(x,"PEmptyStmt")
    case *PWildcard:
        if x==nil{return 0,false}
        return h.product(x,"PWildcard")
    case *PFullPerm:
        if x==nil{return 0,false}
        return h.product(x,"PFullPerm")
    case *PNoPerm:
        if x==nil{return 0,false}
        return h.product(x,"PNoPerm")
    case *PBlankIdentifier:
        if x==nil{return 0,false}
        return h.product(x,"PBlankIdentifier")
    case *PExplicitGhostStatement:
        if x==nil{return 0,false}
        return h.product(x,"PExplicitGhostStatement",
            func()(uint32,bool){return h.node(x.Actual)},
        )
    case *PAssert:
        if x==nil{return 0,false}
        return h.product(x,"PAssert",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PAssertByProof:
        if x==nil{return 0,false}
        return h.product(x,"PAssertByProof",
            func()(uint32,bool){return h.node(x.Exp)},
            func()(uint32,bool){return h.node(x.Block)},
        )
    case *PAssertByContra:
        if x==nil{return 0,false}
        return h.product(x,"PAssertByContra",
            func()(uint32,bool){return h.node(x.Exp)},
            func()(uint32,bool){return h.node(x.Block)},
        )
    case *PRefute:
        if x==nil{return 0,false}
        return h.product(x,"PRefute",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PAssume:
        if x==nil{return 0,false}
        return h.product(x,"PAssume",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PExhale:
        if x==nil{return 0,false}
        return h.product(x,"PExhale",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PInhale:
        if x==nil{return 0,false}
        return h.product(x,"PInhale",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PFold:
        if x==nil{return 0,false}
        return h.product(x,"PFold",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PUnfold:
        if x==nil{return 0,false}
        return h.product(x,"PUnfold",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *POpenDupPkgInv:
        if x==nil{return 0,false}
        return h.product(x,"POpenDupPkgInv")
    case *PPackageWand:
        if x==nil{return 0,false}
        return h.product(x,"PPackageWand",
            func()(uint32,bool){return h.node(x.Wand)},
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.ProofScript)},
        )
    case *PApplyWand:
        if x==nil{return 0,false}
        return h.product(x,"PApplyWand",
            func()(uint32,bool){return h.node(x.Wand)},
        )
    case *PAssignSuchThat:
        if x==nil{return 0,false}
        return h.product(x,"PAssignSuchThat",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Typ)},
            func()(uint32,bool){return h.node(x.Cond)},
        )
    case *PMatchStatement:
        if x==nil{return 0,false}
        return h.product(x,"PMatchStatement",
            func()(uint32,bool){return h.node(x.Exp)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Clauses.Values())},
            func()(uint32,bool){return nameManagerBoolHash(x.Strict)},
        )
    case *PMatchStmtCase:
        if x==nil{return 0,false}
        return h.product(x,"PMatchStmtCase",
            func()(uint32,bool){return h.node(x.Pattern)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Stmt.Values())},
            func()(uint32,bool){return nameManagerBoolHash(x.Default)},
        )
    case *PMatchExp:
        if x==nil{return 0,false}
        return h.product(x,"PMatchExp",
            func()(uint32,bool){return h.node(x.Exp)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Clauses.Values())},
        )
    case *PMatchExpCase:
        if x==nil{return 0,false}
        return h.product(x,"PMatchExpCase",
            func()(uint32,bool){return h.node(x.Pattern)},
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PMatchExpDefault:
        if x==nil{return 0,false}
        return h.product(x,"PMatchExpDefault",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PMatchValue:
        if x==nil{return 0,false}
        return h.product(x,"PMatchValue",
            func()(uint32,bool){return h.node(x.Lit)},
        )
    case *PMatchBindVar:
        if x==nil{return 0,false}
        return h.product(x,"PMatchBindVar",
            func()(uint32,bool){return h.node(x.Idn)},
        )
    case *PMatchAdt:
        if x==nil{return 0,false}
        return h.product(x,"PMatchAdt",
            func()(uint32,bool){return h.node(x.Clause)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Fields.Values())},
        )
    case *PMatchWildcard:
        if x==nil{return 0,false}
        return h.product(x,"PMatchWildcard")
    case *PImplicitFullPerm:
        if x==nil{return 0,false}
        return h.product(x,"PImplicitFullPerm")
    case *PWildcardPerm:
        if x==nil{return 0,false}
        return h.product(x,"PWildcardPerm")
    case *POld:
        if x==nil{return 0,false}
        return h.product(x,"POld",
            func()(uint32,bool){return h.node(x.Operand)},
        )
    case *PLabeledOld:
        if x==nil{return 0,false}
        return h.product(x,"PLabeledOld",
            func()(uint32,bool){return h.node(x.Label)},
            func()(uint32,bool){return h.node(x.Operand)},
        )
    case *PBefore:
        if x==nil{return 0,false}
        return h.product(x,"PBefore",
            func()(uint32,bool){return h.node(x.Operand)},
        )
    case *PConditional:
        if x==nil{return 0,false}
        return h.product(x,"PConditional",
            func()(uint32,bool){return h.node(x.Cond)},
            func()(uint32,bool){return h.node(x.Thn)},
            func()(uint32,bool){return h.node(x.Els)},
        )
    case *PImplication:
        if x==nil{return 0,false}
        return h.product(x,"PImplication",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PAccess:
        if x==nil{return 0,false}
        return h.product(x,"PAccess",
            func()(uint32,bool){return h.node(x.Exp)},
            func()(uint32,bool){return h.node(x.Perm)},
        )
    case *PPredicateAccess:
        if x==nil{return 0,false}
        return h.product(x,"PPredicateAccess",
            func()(uint32,bool){return h.node(x.Pred)},
            func()(uint32,bool){return h.node(x.Perm)},
        )
    case *PForall:
        if x==nil{return 0,false}
        return h.product(x,"PForall",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Vars.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Triggers.Values())},
            func()(uint32,bool){return h.node(x.Body)},
        )
    case *PExists:
        if x==nil{return 0,false}
        return h.product(x,"PExists",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Vars.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Triggers.Values())},
            func()(uint32,bool){return h.node(x.Body)},
        )
    case *PTypeOf:
        if x==nil{return 0,false}
        return h.product(x,"PTypeOf",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PTypeExpr:
        if x==nil{return 0,false}
        return h.product(x,"PTypeExpr",
            func()(uint32,bool){return h.node(x.Typ)},
        )
    case *PIsComparable:
        if x==nil{return 0,false}
        return h.product(x,"PIsComparable",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PLow:
        if x==nil{return 0,false}
        return h.product(x,"PLow",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PLowContext:
        if x==nil{return 0,false}
        return h.product(x,"PLowContext")
    case *PRel:
        if x==nil{return 0,false}
        return h.product(x,"PRel",
            func()(uint32,bool){return h.node(x.Exp)},
            func()(uint32,bool){return h.node(x.Lit)},
        )
    case *PMagicWand:
        if x==nil{return 0,false}
        return h.product(x,"PMagicWand",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *POptionNone:
        if x==nil{return 0,false}
        return h.product(x,"POptionNone",
            func()(uint32,bool){return h.node(x.T)},
        )
    case *POptionSome:
        if x==nil{return 0,false}
        return h.product(x,"POptionSome",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *POptionGet:
        if x==nil{return 0,false}
        return h.product(x,"POptionGet",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PElem:
        if x==nil{return 0,false}
        return h.product(x,"PElem",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PMultiplicity:
        if x==nil{return 0,false}
        return h.product(x,"PMultiplicity",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PSequenceAppend:
        if x==nil{return 0,false}
        return h.product(x,"PSequenceAppend",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PSequenceConversion:
        if x==nil{return 0,false}
        return h.product(x,"PSequenceConversion",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PGhostCollectionUpdate:
        if x==nil{return 0,false}
        return h.product(x,"PGhostCollectionUpdate",
            func()(uint32,bool){return h.node(x.Col)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Clauses.Values())},
        )
    case *PGhostCollectionUpdateClause:
        if x==nil{return 0,false}
        return h.product(x,"PGhostCollectionUpdateClause",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PRangeSequence:
        if x==nil{return 0,false}
        return h.product(x,"PRangeSequence",
            func()(uint32,bool){return h.node(x.Low)},
            func()(uint32,bool){return h.node(x.High)},
        )
    case *PUnion:
        if x==nil{return 0,false}
        return h.product(x,"PUnion",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PIntersection:
        if x==nil{return 0,false}
        return h.product(x,"PIntersection",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PSetMinus:
        if x==nil{return 0,false}
        return h.product(x,"PSetMinus",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PSubset:
        if x==nil{return 0,false}
        return h.product(x,"PSubset",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PSetConversion:
        if x==nil{return 0,false}
        return h.product(x,"PSetConversion",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PMultisetConversion:
        if x==nil{return 0,false}
        return h.product(x,"PMultisetConversion",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PMathMapConversion:
        if x==nil{return 0,false}
        return h.product(x,"PMathMapConversion",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PMapKeys:
        if x==nil{return 0,false}
        return h.product(x,"PMapKeys",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PMapValues:
        if x==nil{return 0,false}
        return h.product(x,"PMapValues",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PSequenceType:
        if x==nil{return 0,false}
        return h.product(x,"PSequenceType",
            func()(uint32,bool){return h.node(x.Elem)},
        )
    case *PSetType:
        if x==nil{return 0,false}
        return h.product(x,"PSetType",
            func()(uint32,bool){return h.node(x.Elem)},
        )
    case *PMultisetType:
        if x==nil{return 0,false}
        return h.product(x,"PMultisetType",
            func()(uint32,bool){return h.node(x.Elem)},
        )
    case *PMathematicalMapType:
        if x==nil{return 0,false}
        return h.product(x,"PMathematicalMapType",
            func()(uint32,bool){return h.node(x.Keys)},
            func()(uint32,bool){return h.node(x.Values)},
        )
    case *POptionType:
        if x==nil{return 0,false}
        return h.product(x,"POptionType",
            func()(uint32,bool){return h.node(x.Elem)},
        )
    case *PGhostPointerType:
        if x==nil{return 0,false}
        return h.product(x,"PGhostPointerType",
            func()(uint32,bool){return h.node(x.Elem)},
        )
    case *PExplicitGhostStructType:
        if x==nil{return 0,false}
        return h.product(x,"PExplicitGhostStructType",
            func()(uint32,bool){return h.node(x.Actual)},
        )
    case *PAdtType:
        if x==nil{return 0,false}
        return h.product(x,"PAdtType",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Clauses.Values())},
        )
    case *PAdtClause:
        if x==nil{return 0,false}
        return h.product(x,"PAdtClause",
            func()(uint32,bool){return h.node(x.Id)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Args.Values())},
        )
    case *PGhostSliceType:
        if x==nil{return 0,false}
        return h.product(x,"PGhostSliceType",
            func()(uint32,bool){return h.node(x.Elem)},
        )
    case *PDomainType:
        if x==nil{return 0,false}
        return h.product(x,"PDomainType",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Funcs.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Axioms.Values())},
        )
    case *PDomainFunction:
        if x==nil{return 0,false}
        return h.product(x,"PDomainFunction",
            func()(uint32,bool){return h.node(x.Id)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Args.Values())},
            func()(uint32,bool){return h.node(x.Result)},
        )
    case *PDomainAxiom:
        if x==nil{return 0,false}
        return h.product(x,"PDomainAxiom",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PPredType:
        if x==nil{return 0,false}
        return h.product(x,"PPredType",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Args.Values())},
        )
    case *PBoundVariable:
        if x==nil{return 0,false}
        return h.product(x,"PBoundVariable",
            func()(uint32,bool){return h.node(x.Id)},
            func()(uint32,bool){return h.node(x.Typ)},
        )
    case *PTrigger:
        if x==nil{return 0,false}
        return h.product(x,"PTrigger",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Exps.Values())},
        )
    case *PExplicitGhostStructClause:
        if x==nil{return 0,false}
        return h.product(x,"PExplicitGhostStructClause",
            func()(uint32,bool){return h.node(x.Actual)},
        )
    case *PBoolType:
        if x==nil{return 0,false}
        return h.product(x,"PBoolType")
    case *PStringType:
        if x==nil{return 0,false}
        return h.product(x,"PStringType")
    case *PPermissionType:
        if x==nil{return 0,false}
        return h.product(x,"PPermissionType")
    case *PIntegerGhostType:
        if x==nil{return 0,false}
        return h.product(x,"PIntegerGhostType")
    case *PIntType:
        if x==nil{return 0,false}
        return h.product(x,"PIntType")
    case *PInt8Type:
        if x==nil{return 0,false}
        return h.product(x,"PInt8Type")
    case *PInt16Type:
        if x==nil{return 0,false}
        return h.product(x,"PInt16Type")
    case *PInt32Type:
        if x==nil{return 0,false}
        return h.product(x,"PInt32Type")
    case *PInt64Type:
        if x==nil{return 0,false}
        return h.product(x,"PInt64Type")
    case *PUIntType:
        if x==nil{return 0,false}
        return h.product(x,"PUIntType")
    case *PUInt8Type:
        if x==nil{return 0,false}
        return h.product(x,"PUInt8Type")
    case *PUInt16Type:
        if x==nil{return 0,false}
        return h.product(x,"PUInt16Type")
    case *PUInt32Type:
        if x==nil{return 0,false}
        return h.product(x,"PUInt32Type")
    case *PUInt64Type:
        if x==nil{return 0,false}
        return h.product(x,"PUInt64Type")
    case *PUIntPtr:
        if x==nil{return 0,false}
        return h.product(x,"PUIntPtr")
    case *PByte:
        if x==nil{return 0,false}
        return h.product(x,"PByte")
    case *PRune:
        if x==nil{return 0,false}
        return h.product(x,"PRune")
    case *PFloat32:
        if x==nil{return 0,false}
        return h.product(x,"PFloat32")
    case *PFloat64:
        if x==nil{return 0,false}
        return h.product(x,"PFloat64")
    case *PAddOp:
        if x==nil{return 0,false}
        return h.product(x,"PAddOp")
    case *PSubOp:
        if x==nil{return 0,false}
        return h.product(x,"PSubOp")
    case *PMulOp:
        if x==nil{return 0,false}
        return h.product(x,"PMulOp")
    case *PDivOp:
        if x==nil{return 0,false}
        return h.product(x,"PDivOp")
    case *PModOp:
        if x==nil{return 0,false}
        return h.product(x,"PModOp")
    case *PBitAndOp:
        if x==nil{return 0,false}
        return h.product(x,"PBitAndOp")
    case *PBitOrOp:
        if x==nil{return 0,false}
        return h.product(x,"PBitOrOp")
    case *PBitXorOp:
        if x==nil{return 0,false}
        return h.product(x,"PBitXorOp")
    case *PBitClearOp:
        if x==nil{return 0,false}
        return h.product(x,"PBitClearOp")
    case *PShiftLeftOp:
        if x==nil{return 0,false}
        return h.product(x,"PShiftLeftOp")
    case *PShiftRightOp:
        if x==nil{return 0,false}
        return h.product(x,"PShiftRightOp")
    case *PIdnDef:
        if x==nil{return 0,false}
        return h.product(x,"PIdnDef",
            func()(uint32,bool){return util.ScalaUTF16StringHash(x.Name)},
        )
    case *PIdnUse:
        if x==nil{return 0,false}
        return h.product(x,"PIdnUse",
            func()(uint32,bool){return util.ScalaUTF16StringHash(x.Name)},
        )
    case *PIdnUnk:
        if x==nil{return 0,false}
        return h.product(x,"PIdnUnk",
            func()(uint32,bool){return util.ScalaUTF16StringHash(x.Name)},
        )
    case *PLabelDef:
        if x==nil{return 0,false}
        return h.product(x,"PLabelDef",
            func()(uint32,bool){return util.ScalaUTF16StringHash(x.Name)},
        )
    case *PLabelUse:
        if x==nil{return 0,false}
        return h.product(x,"PLabelUse",
            func()(uint32,bool){return util.ScalaUTF16StringHash(x.Name)},
        )
    case *PPkgDef:
        if x==nil{return 0,false}
        return h.product(x,"PPkgDef",
            func()(uint32,bool){return util.ScalaUTF16StringHash(x.Name)},
        )
    case *PPkgUse:
        if x==nil{return 0,false}
        return h.product(x,"PPkgUse",
            func()(uint32,bool){return util.ScalaUTF16StringHash(x.Name)},
        )
    case *PPackage:
        if x==nil{return 0,false}
        return h.product(x,"PPackage",
            func()(uint32,bool){return h.node(x.PackageClause)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Programs.Values())},
            func()(uint32,bool){return h.domain.positionHash(x.Positions)},
            func()(uint32,bool){return nameManagerPackageInfoHash(x.Info)},
        )
    case *PProgram:
        if x==nil{return 0,false}
        return h.product(x,"PProgram",
            func()(uint32,bool){return h.node(x.PackageClause)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.PkgInvariants.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Imports.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Friends.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Declarations.Values())},
        )
    case *PPreamble:
        if x==nil{return 0,false}
        return h.product(x,"PPreamble",
            func()(uint32,bool){return h.node(x.PackageClause)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.PkgInvariants.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Imports.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Friends.Values())},
            func()(uint32,bool){return h.domain.positionHash(x.Positions)},
        )
    case *PPkgInvariant:
        if x==nil{return 0,false}
        return h.product(x,"PPkgInvariant",
            func()(uint32,bool){return h.node(x.Inv)},
            func()(uint32,bool){return nameManagerBoolHash(x.Duplicable)},
        )
    case *PPackageClause:
        if x==nil{return 0,false}
        return h.product(x,"PPackageClause",
            func()(uint32,bool){return h.node(x.ID)},
        )
    case *PExplicitQualifiedImport:
        if x==nil{return 0,false}
        return h.product(x,"PExplicitQualifiedImport",
            func()(uint32,bool){return h.node(x.Qualifier)},
            func()(uint32,bool){return util.ScalaUTF16StringHash(x.Path)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Pres.Values())},
        )
    case *PImplicitQualifiedImport:
        if x==nil{return 0,false}
        return h.product(x,"PImplicitQualifiedImport",
            func()(uint32,bool){return util.ScalaUTF16StringHash(x.Path)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Pres.Values())},
        )
    case *PUnqualifiedImport:
        if x==nil{return 0,false}
        return h.product(x,"PUnqualifiedImport",
            func()(uint32,bool){return util.ScalaUTF16StringHash(x.Path)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Pres.Values())},
        )
    case *PFriendPkgDecl:
        if x==nil{return 0,false}
        return h.product(x,"PFriendPkgDecl",
            func()(uint32,bool){return util.ScalaUTF16StringHash(x.Path)},
            func()(uint32,bool){return h.node(x.Assertion)},
        )
    case *PFunctionDecl:
        if x==nil{return 0,false}
        return h.product(x,"PFunctionDecl",
            func()(uint32,bool){return h.node(x.Id)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Args.Values())},
            func()(uint32,bool){return h.node(x.Result)},
            func()(uint32,bool){return h.node(x.Spec)},
            func()(uint32,bool){return nameManagerBodyHash(h,x.Body)},
        )
    case *PMethodDecl:
        if x==nil{return 0,false}
        return h.product(x,"PMethodDecl",
            func()(uint32,bool){return h.node(x.Id)},
            func()(uint32,bool){return h.node(x.Receiver)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Args.Values())},
            func()(uint32,bool){return h.node(x.Result)},
            func()(uint32,bool){return h.node(x.Spec)},
            func()(uint32,bool){return nameManagerBodyHash(h,x.Body)},
        )
    case *PClosureDecl:
        if x==nil{return 0,false}
        return h.product(x,"PClosureDecl",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Args.Values())},
            func()(uint32,bool){return h.node(x.Result)},
            func()(uint32,bool){return h.node(x.Spec)},
            func()(uint32,bool){return nameManagerBodyHash(h,x.Body)},
        )
    case *PFunctionLit:
        if x==nil{return 0,false}
        return h.product(x,"PFunctionLit",
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Id)},
            func()(uint32,bool){return h.node(x.Decl)},
        )
    case *PClosureSpecDecl:
        if x==nil{return 0,false}
        return h.product(x,"PClosureSpecDecl",
            func()(uint32,bool){return h.node(x.Id)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Args.Values())},
            func()(uint32,bool){return h.node(x.Result)},
            func()(uint32,bool){return h.node(x.Spec)},
            func()(uint32,bool){return nameManagerBoolHash(x.IsGhost)},
        )
    case *PFPredicateDecl:
        if x==nil{return 0,false}
        return h.product(x,"PFPredicateDecl",
            func()(uint32,bool){return h.node(x.Id)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Args.Values())},
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Body)},
        )
    case *PMPredicateDecl:
        if x==nil{return 0,false}
        return h.product(x,"PMPredicateDecl",
            func()(uint32,bool){return h.node(x.Id)},
            func()(uint32,bool){return h.node(x.Receiver)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Args.Values())},
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Body)},
        )
    case *PMPredicateSig:
        if x==nil{return 0,false}
        return h.product(x,"PMPredicateSig",
            func()(uint32,bool){return h.node(x.Id)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Args.Values())},
        )
    case *PMethodSig:
        if x==nil{return 0,false}
        return h.product(x,"PMethodSig",
            func()(uint32,bool){return h.node(x.Id)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Args.Values())},
            func()(uint32,bool){return h.node(x.Result)},
            func()(uint32,bool){return h.node(x.Spec)},
            func()(uint32,bool){return nameManagerBoolHash(x.IsGhost)},
        )
    case *PFunctionType:
        if x==nil{return 0,false}
        return h.product(x,"PFunctionType",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Args.Values())},
            func()(uint32,bool){return h.node(x.Result)},
        )
    case *PInterfaceType:
        if x==nil{return 0,false}
        return h.product(x,"PInterfaceType",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Embedded.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.MethSpecs.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.PredSpecs.Values())},
        )
    case *PInterfaceName:
        if x==nil{return 0,false}
        return h.product(x,"PInterfaceName",
            func()(uint32,bool){return h.node(x.Typ)},
        )
    case *PNamedParameter:
        if x==nil{return 0,false}
        return h.product(x,"PNamedParameter",
            func()(uint32,bool){return h.node(x.Id)},
            func()(uint32,bool){return h.node(x.Typ)},
        )
    case *PUnnamedParameter:
        if x==nil{return 0,false}
        return h.product(x,"PUnnamedParameter",
            func()(uint32,bool){return h.node(x.Typ)},
        )
    case *PUnnamedReceiver:
        if x==nil{return 0,false}
        return h.product(x,"PUnnamedReceiver",
            func()(uint32,bool){return h.node(x.Typ)},
        )
    case *PMethodReceiveName:
        if x==nil{return 0,false}
        return h.product(x,"PMethodReceiveName",
            func()(uint32,bool){return h.node(x.Typ)},
        )
    case *PMethodReceiveActualPointer:
        if x==nil{return 0,false}
        return h.product(x,"PMethodReceiveActualPointer",
            func()(uint32,bool){return h.node(x.Typ)},
        )
    case *PMethodReceiveGhostPointer:
        if x==nil{return 0,false}
        return h.product(x,"PMethodReceiveGhostPointer",
            func()(uint32,bool){return h.node(x.Typ)},
        )
    case *PNamedReceiver:
        if x==nil{return 0,false}
        return h.product(x,"PNamedReceiver",
            func()(uint32,bool){return h.node(x.Id)},
            func()(uint32,bool){return h.node(x.Typ)},
            func()(uint32,bool){return nameManagerBoolHash(x.Addressable)},
        )
    case *PExplicitGhostParameter:
        if x==nil{return 0,false}
        return h.product(x,"PExplicitGhostParameter",
            func()(uint32,bool){return h.node(x.Actual)},
        )
    case *PExplicitGhostMember:
        if x==nil{return 0,false}
        return h.product(x,"PExplicitGhostMember",
            func()(uint32,bool){return h.node(x.Actual)},
        )
    case *PResult:
        if x==nil{return 0,false}
        return h.product(x,"PResult",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Outs.Values())},
        )
    case *PFunctionSpec:
        if x==nil{return 0,false}
        return h.product(x,"PFunctionSpec",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Clauses.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.TerminationMeasures.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.BackendAnnotations.Values())},
            func()(uint32,bool){return nameManagerBoolHash(x.IsPure)},
            func()(uint32,bool){return nameManagerBoolHash(x.IsTrusted)},
            func()(uint32,bool){return nameManagerBoolHash(x.IsOpaque)},
            func()(uint32,bool){return nameManagerBoolHash(x.IsAtomic)},
            func()(uint32,bool){return nameManagerBoolHash(x.OpensInvs)},
            func()(uint32,bool){return nameManagerBoolHash(x.MayBeUsedInInit)},
        )
    case *PBackendAnnotation:
        if x==nil{return 0,false}
        return h.product(x,"PBackendAnnotation",
            func()(uint32,bool){return util.ScalaUTF16StringHash(x.Key)},
            func()(uint32,bool){return nameManagerStringVectorHash(x.Values.Values())},
        )
    case *PBodyParameterInfo:
        if x==nil{return 0,false}
        return h.product(x,"PBodyParameterInfo",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.ShareableParameters.Values())},
        )
    case *PWildcardMeasure:
        if x==nil{return 0,false}
        return h.product(x,"PWildcardMeasure",
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Cond)},
        )
    case *PTupleTerminationMeasure:
        if x==nil{return 0,false}
        return h.product(x,"PTupleTerminationMeasure",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Tuple.Values())},
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Cond)},
        )
    case *PRequires:
        if x==nil{return 0,false}
        return h.product(x,"PRequires",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PPreserves:
        if x==nil{return 0,false}
        return h.product(x,"PPreserves",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PEnsures:
        if x==nil{return 0,false}
        return h.product(x,"PEnsures",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PLoopSpec:
        if x==nil{return 0,false}
        return h.product(x,"PLoopSpec",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Invariants.Values())},
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.TerminationMeasure)},
        )
    case *PBlock:
        if x==nil{return 0,false}
        return h.product(x,"PBlock",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Stmts.Values())},
        )
    case *PSeq:
        if x==nil{return 0,false}
        return h.product(x,"PSeq",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Stmts.Values())},
        )
    case *PCritical:
        if x==nil{return 0,false}
        return h.product(x,"PCritical",
            func()(uint32,bool){return h.node(x.Expr)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Stmts.Values())},
        )
    case *PReturn:
        if x==nil{return 0,false}
        return h.product(x,"PReturn",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Exps.Values())},
        )
    case *PBreak:
        if x==nil{return 0,false}
        return h.product(x,"PBreak",
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Label)},
        )
    case *PContinue:
        if x==nil{return 0,false}
        return h.product(x,"PContinue",
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Label)},
        )
    case *PGoto:
        if x==nil{return 0,false}
        return h.product(x,"PGoto",
            func()(uint32,bool){return h.node(x.Label)},
        )
    case *PLabeledStmt:
        if x==nil{return 0,false}
        return h.product(x,"PLabeledStmt",
            func()(uint32,bool){return h.node(x.Label)},
            func()(uint32,bool){return h.node(x.Stmt)},
        )
    case *PIfStmt:
        if x==nil{return 0,false}
        return h.product(x,"PIfStmt",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Ifs.Values())},
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Els)},
        )
    case *PIfClause:
        if x==nil{return 0,false}
        return h.product(x,"PIfClause",
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Pre)},
            func()(uint32,bool){return h.node(x.Condition)},
            func()(uint32,bool){return h.node(x.Body)},
        )
    case *PForStmt:
        if x==nil{return 0,false}
        return h.product(x,"PForStmt",
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Pre)},
            func()(uint32,bool){return h.node(x.Cond)},
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Post)},
            func()(uint32,bool){return h.node(x.Spec)},
            func()(uint32,bool){return h.node(x.Body)},
        )
    case *PRange:
        if x==nil{return 0,false}
        return h.product(x,"PRange",
            func()(uint32,bool){return h.node(x.Exp)},
            func()(uint32,bool){return h.node(x.Enumerated)},
        )
    case *PAssForRange:
        if x==nil{return 0,false}
        return h.product(x,"PAssForRange",
            func()(uint32,bool){return h.node(x.Range)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Ass.Values())},
            func()(uint32,bool){return h.node(x.Spec)},
            func()(uint32,bool){return h.node(x.Body)},
        )
    case *PShortForRange:
        if x==nil{return 0,false}
        return h.product(x,"PShortForRange",
            func()(uint32,bool){return h.node(x.Range)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Shorts.Values())},
            func()(uint32,bool){return nameManagerBoolVectorHash(x.Addressable.Values())},
            func()(uint32,bool){return h.node(x.Spec)},
            func()(uint32,bool){return h.node(x.Body)},
        )
    case *PExpressionStmt:
        if x==nil{return 0,false}
        return h.product(x,"PExpressionStmt",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PGoStmt:
        if x==nil{return 0,false}
        return h.product(x,"PGoStmt",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PDeferStmt:
        if x==nil{return 0,false}
        return h.product(x,"PDeferStmt",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PAssignment:
        if x==nil{return 0,false}
        return h.product(x,"PAssignment",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Right.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Left.Values())},
        )
    case *PAssignmentWithOp:
        if x==nil{return 0,false}
        return h.product(x,"PAssignmentWithOp",
            func()(uint32,bool){return h.node(x.Right)},
            func()(uint32,bool){return h.node(x.Op)},
            func()(uint32,bool){return h.node(x.Left)},
        )
    case *PShortVarDecl:
        if x==nil{return 0,false}
        return h.product(x,"PShortVarDecl",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Right.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Left.Values())},
            func()(uint32,bool){return nameManagerBoolVectorHash(x.Addressable.Values())},
        )
    case *PConstDecl:
        if x==nil{return 0,false}
        return h.product(x,"PConstDecl",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Specs.Values())},
        )
    case *PConstSpec:
        if x==nil{return 0,false}
        return h.product(x,"PConstSpec",
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Typ)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Right.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Left.Values())},
        )
    case *PVarDecl:
        if x==nil{return 0,false}
        return h.product(x,"PVarDecl",
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Typ)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Right.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Left.Values())},
            func()(uint32,bool){return nameManagerBoolVectorHash(x.Addressable.Values())},
        )
    case *PTypeDef:
        if x==nil{return 0,false}
        return h.product(x,"PTypeDef",
            func()(uint32,bool){return h.node(x.Right)},
            func()(uint32,bool){return h.node(x.Left)},
        )
    case *PTypeAlias:
        if x==nil{return 0,false}
        return h.product(x,"PTypeAlias",
            func()(uint32,bool){return h.node(x.Right)},
            func()(uint32,bool){return h.node(x.Left)},
        )
    case *PNamedOperand:
        if x==nil{return 0,false}
        return h.product(x,"PNamedOperand",
            func()(uint32,bool){return h.node(x.Id)},
        )
    case *PBoolLit:
        if x==nil{return 0,false}
        return h.product(x,"PBoolLit",
            func()(uint32,bool){return nameManagerBoolHash(x.Lit)},
        )
    case *PFloatLit:
        if x==nil{return 0,false}
        return h.product(x,"PFloatLit",
            func()(uint32,bool){return nameManagerSourceFloatValueHash(x)},
        )
    case *PIntLit:
        if x==nil{return 0,false}
        return h.product(x,"PIntLit",
            func()(uint32,bool){return util.ScalaBigIntValueHash(x.Lit)},
            func()(uint32,bool){return h.domain.numBaseHash(x.Base)},
        )
    case *PStringLit:
        if x==nil{return 0,false}
        return h.product(x,"PStringLit",
            func()(uint32,bool){return uint32(x.Lit.HashCode()),true},
        )
    case *PEquals:
        if x==nil{return 0,false}
        return h.product(x,"PEquals",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PUnequals:
        if x==nil{return 0,false}
        return h.product(x,"PUnequals",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PGhostEquals:
        if x==nil{return 0,false}
        return h.product(x,"PGhostEquals",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PGhostUnequals:
        if x==nil{return 0,false}
        return h.product(x,"PGhostUnequals",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PAnd:
        if x==nil{return 0,false}
        return h.product(x,"PAnd",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *POr:
        if x==nil{return 0,false}
        return h.product(x,"POr",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PLess:
        if x==nil{return 0,false}
        return h.product(x,"PLess",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PAtMost:
        if x==nil{return 0,false}
        return h.product(x,"PAtMost",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PGreater:
        if x==nil{return 0,false}
        return h.product(x,"PGreater",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PAtLeast:
        if x==nil{return 0,false}
        return h.product(x,"PAtLeast",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PAdd:
        if x==nil{return 0,false}
        return h.product(x,"PAdd",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PSub:
        if x==nil{return 0,false}
        return h.product(x,"PSub",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PMul:
        if x==nil{return 0,false}
        return h.product(x,"PMul",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PDiv:
        if x==nil{return 0,false}
        return h.product(x,"PDiv",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PMod:
        if x==nil{return 0,false}
        return h.product(x,"PMod",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PBitAnd:
        if x==nil{return 0,false}
        return h.product(x,"PBitAnd",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PBitOr:
        if x==nil{return 0,false}
        return h.product(x,"PBitOr",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PBitXor:
        if x==nil{return 0,false}
        return h.product(x,"PBitXor",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PBitClear:
        if x==nil{return 0,false}
        return h.product(x,"PBitClear",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PShiftLeft:
        if x==nil{return 0,false}
        return h.product(x,"PShiftLeft",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PShiftRight:
        if x==nil{return 0,false}
        return h.product(x,"PShiftRight",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    case *PSendStmt:
        if x==nil{return 0,false}
        return h.product(x,"PSendStmt",
            func()(uint32,bool){return h.node(x.Channel)},
            func()(uint32,bool){return h.node(x.Msg)},
        )
    case *PExprSwitchStmt:
        if x==nil{return 0,false}
        return h.product(x,"PExprSwitchStmt",
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Pre)},
            func()(uint32,bool){return h.node(x.Exp)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Cases.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Dflt.Values())},
        )
    case *PExprSwitchDflt:
        if x==nil{return 0,false}
        return h.product(x,"PExprSwitchDflt",
            func()(uint32,bool){return h.node(x.Body)},
        )
    case *PTypeSwitchDflt:
        if x==nil{return 0,false}
        return h.product(x,"PTypeSwitchDflt",
            func()(uint32,bool){return h.node(x.Body)},
        )
    case *PSelectDflt:
        if x==nil{return 0,false}
        return h.product(x,"PSelectDflt",
            func()(uint32,bool){return h.node(x.Body)},
        )
    case *PExprSwitchCase:
        if x==nil{return 0,false}
        return h.product(x,"PExprSwitchCase",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Left.Values())},
            func()(uint32,bool){return h.node(x.Body)},
        )
    case *PTypeSwitchCase:
        if x==nil{return 0,false}
        return h.product(x,"PTypeSwitchCase",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Left.Values())},
            func()(uint32,bool){return h.node(x.Body)},
        )
    case *PTypeSwitchStmt:
        if x==nil{return 0,false}
        return h.product(x,"PTypeSwitchStmt",
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Pre)},
            func()(uint32,bool){return h.node(x.Exp)},
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Binder)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Cases.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Dflt.Values())},
        )
    case *PSelectStmt:
        if x==nil{return 0,false}
        return h.product(x,"PSelectStmt",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Send.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Rec.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.ARec.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.SRec.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Dflt.Values())},
        )
    case *PSelectSend:
        if x==nil{return 0,false}
        return h.product(x,"PSelectSend",
            func()(uint32,bool){return h.node(x.Send)},
            func()(uint32,bool){return h.node(x.Body)},
        )
    case *PSelectRecv:
        if x==nil{return 0,false}
        return h.product(x,"PSelectRecv",
            func()(uint32,bool){return h.node(x.Recv)},
            func()(uint32,bool){return h.node(x.Body)},
        )
    case *PSelectAssRecv:
        if x==nil{return 0,false}
        return h.product(x,"PSelectAssRecv",
            func()(uint32,bool){return h.node(x.Recv)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Ass.Values())},
            func()(uint32,bool){return h.node(x.Body)},
        )
    case *PSelectShortRecv:
        if x==nil{return 0,false}
        return h.product(x,"PSelectShortRecv",
            func()(uint32,bool){return h.node(x.Recv)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Shorts.Values())},
            func()(uint32,bool){return h.node(x.Body)},
        )
    case *POutline:
        if x==nil{return 0,false}
        return h.product(x,"POutline",
            func()(uint32,bool){return h.node(x.Body)},
            func()(uint32,bool){return h.node(x.Spec)},
        )
    case *PCompositeLit:
        if x==nil{return 0,false}
        return h.product(x,"PCompositeLit",
            func()(uint32,bool){return h.node(x.Typ)},
            func()(uint32,bool){return h.node(x.Lit)},
        )
    case *PCompositeLitOrPredConstructor:
        if x==nil{return 0,false}
        return h.product(x,"PCompositeLitOrPredConstructor",
            func()(uint32,bool){return h.node(x.Typ)},
            func()(uint32,bool){return h.node(x.Lit)},
        )
    case *PLiteralValue:
        if x==nil{return 0,false}
        return h.product(x,"PLiteralValue",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Elems.Values())},
        )
    case *PKeyedElement:
        if x==nil{return 0,false}
        return h.product(x,"PKeyedElement",
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Key)},
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PIdentifierKey:
        if x==nil{return 0,false}
        return h.product(x,"PIdentifierKey",
            func()(uint32,bool){return h.node(x.Id)},
        )
    case *PFPredBase:
        if x==nil{return 0,false}
        return h.product(x,"PFPredBase",
            func()(uint32,bool){return h.node(x.Id)},
        )
    case *PExpCompositeVal:
        if x==nil{return 0,false}
        return h.product(x,"PExpCompositeVal",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PLength:
        if x==nil{return 0,false}
        return h.product(x,"PLength",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PCapacity:
        if x==nil{return 0,false}
        return h.product(x,"PCapacity",
            func()(uint32,bool){return h.node(x.Exp)},
        )
    case *PLitCompositeVal:
        if x==nil{return 0,false}
        return h.product(x,"PLitCompositeVal",
            func()(uint32,bool){return h.node(x.Lit)},
        )
    case *PClosureSpecInstance:
        if x==nil{return 0,false}
        return h.product(x,"PClosureSpecInstance",
            func()(uint32,bool){return h.node(x.Func)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Params.Values())},
        )
    case *PClosureImplements:
        if x==nil{return 0,false}
        return h.product(x,"PClosureImplements",
            func()(uint32,bool){return h.node(x.Closure)},
            func()(uint32,bool){return h.node(x.Spec)},
        )
    case *PClosureImplProof:
        if x==nil{return 0,false}
        return h.product(x,"PClosureImplProof",
            func()(uint32,bool){return h.node(x.Impl)},
            func()(uint32,bool){return h.node(x.Block)},
        )
    case *PInvoke:
        if x==nil{return 0,false}
        return h.product(x,"PInvoke",
            func()(uint32,bool){return h.node(x.Base)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Args.Values())},
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Spec)},
            func()(uint32,bool){return nameManagerBoolHash(x.Reveal)},
        )
    case *PDot:
        if x==nil{return 0,false}
        return h.product(x,"PDot",
            func()(uint32,bool){return h.node(x.Base)},
            func()(uint32,bool){return h.node(x.Id)},
        )
    case *PIndexedExp:
        if x==nil{return 0,false}
        return h.product(x,"PIndexedExp",
            func()(uint32,bool){return h.node(x.Base)},
            func()(uint32,bool){return h.node(x.Index)},
        )
    case *PSliceExp:
        if x==nil{return 0,false}
        return h.product(x,"PSliceExp",
            func()(uint32,bool){return h.node(x.Base)},
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Low)},
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.High)},
            func()(uint32,bool){return nameManagerNodeOptionHash(h,x.Cap)},
        )
    case *PUnpackSlice:
        if x==nil{return 0,false}
        return h.product(x,"PUnpackSlice",
            func()(uint32,bool){return h.node(x.Elem)},
        )
    case *PTypeAssertion:
        if x==nil{return 0,false}
        return h.product(x,"PTypeAssertion",
            func()(uint32,bool){return h.node(x.Base)},
            func()(uint32,bool){return h.node(x.Typ)},
        )
    case *PReceive:
        if x==nil{return 0,false}
        return h.product(x,"PReceive",
            func()(uint32,bool){return h.node(x.Operand)},
        )
    case *PReference:
        if x==nil{return 0,false}
        return h.product(x,"PReference",
            func()(uint32,bool){return h.node(x.Operand)},
        )
    case *PNegation:
        if x==nil{return 0,false}
        return h.product(x,"PNegation",
            func()(uint32,bool){return h.node(x.Operand)},
        )
    case *PBitNegation:
        if x==nil{return 0,false}
        return h.product(x,"PBitNegation",
            func()(uint32,bool){return h.node(x.Operand)},
        )
    case *PDeref:
        if x==nil{return 0,false}
        return h.product(x,"PDeref",
            func()(uint32,bool){return h.node(x.Base)},
        )
    case *PUnfolding:
        if x==nil{return 0,false}
        return h.product(x,"PUnfolding",
            func()(uint32,bool){return h.node(x.Pred)},
            func()(uint32,bool){return h.node(x.Op)},
        )
    case *PAsserting:
        if x==nil{return 0,false}
        return h.product(x,"PAsserting",
            func()(uint32,bool){return h.node(x.Ass)},
            func()(uint32,bool){return h.node(x.Op)},
        )
    case *PLet:
        if x==nil{return 0,false}
        return h.product(x,"PLet",
            func()(uint32,bool){return h.node(x.Ass)},
            func()(uint32,bool){return h.node(x.Op)},
        )
    case *PMake:
        if x==nil{return 0,false}
        return h.product(x,"PMake",
            func()(uint32,bool){return h.node(x.Typ)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Args.Values())},
        )
    case *PNew:
        if x==nil{return 0,false}
        return h.product(x,"PNew",
            func()(uint32,bool){return h.node(x.Typ)},
        )
    case *PDottedBase:
        if x==nil{return 0,false}
        return h.product(x,"PDottedBase",
            func()(uint32,bool){return h.node(x.RecvWithId)},
        )
    case *PPredConstructor:
        if x==nil{return 0,false}
        return h.product(x,"PPredConstructor",
            func()(uint32,bool){return h.node(x.Id)},
            func()(uint32,bool){return nameManagerNodeOptionVectorHash(h,x.Args.Values())},
        )
    case *PArrayType:
        if x==nil{return 0,false}
        return h.product(x,"PArrayType",
            func()(uint32,bool){return h.node(x.Len)},
            func()(uint32,bool){return h.node(x.Elem)},
        )
    case *PImplicitSizeArrayType:
        if x==nil{return 0,false}
        return h.product(x,"PImplicitSizeArrayType",
            func()(uint32,bool){return h.node(x.Elem)},
        )
    case *PSliceType:
        if x==nil{return 0,false}
        return h.product(x,"PSliceType",
            func()(uint32,bool){return h.node(x.Elem)},
        )
    case *PVariadicType:
        if x==nil{return 0,false}
        return h.product(x,"PVariadicType",
            func()(uint32,bool){return h.node(x.Elem)},
        )
    case *PBiChannelType:
        if x==nil{return 0,false}
        return h.product(x,"PBiChannelType",
            func()(uint32,bool){return h.node(x.Elem)},
        )
    case *PSendChannelType:
        if x==nil{return 0,false}
        return h.product(x,"PSendChannelType",
            func()(uint32,bool){return h.node(x.Elem)},
        )
    case *PRecvChannelType:
        if x==nil{return 0,false}
        return h.product(x,"PRecvChannelType",
            func()(uint32,bool){return h.node(x.Elem)},
        )
    case *PMapType:
        if x==nil{return 0,false}
        return h.product(x,"PMapType",
            func()(uint32,bool){return h.node(x.Key)},
            func()(uint32,bool){return h.node(x.Elem)},
        )
    case *PStructType:
        if x==nil{return 0,false}
        return h.product(x,"PStructType",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Clauses.Values())},
        )
    case *PFieldDecls:
        if x==nil{return 0,false}
        return h.product(x,"PFieldDecls",
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Fields.Values())},
        )
    case *PFieldDecl:
        if x==nil{return 0,false}
        return h.product(x,"PFieldDecl",
            func()(uint32,bool){return h.node(x.Id)},
            func()(uint32,bool){return h.node(x.Typ)},
        )
    case *PEmbeddedDecl:
        if x==nil{return 0,false}
        return h.product(x,"PEmbeddedDecl",
            func()(uint32,bool){return h.node(x.Typ)},
            func()(uint32,bool){return h.node(x.Id)},
        )
    case *PEmbeddedName:
        if x==nil{return 0,false}
        return h.product(x,"PEmbeddedName",
            func()(uint32,bool){return h.node(x.Typ)},
        )
    case *PEmbeddedPointer:
        if x==nil{return 0,false}
        return h.product(x,"PEmbeddedPointer",
            func()(uint32,bool){return h.node(x.Typ)},
        )
    case *PImplementationProof:
        if x==nil{return 0,false}
        return h.product(x,"PImplementationProof",
            func()(uint32,bool){return h.node(x.SubT)},
            func()(uint32,bool){return h.node(x.SuperT)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Alias.Values())},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.MemberProofs.Values())},
        )
    case *PMethodImplementationProof:
        if x==nil{return 0,false}
        return h.product(x,"PMethodImplementationProof",
            func()(uint32,bool){return h.node(x.Id)},
            func()(uint32,bool){return h.node(x.Receiver)},
            func()(uint32,bool){return nameManagerNodeVectorHash(h,x.Args.Values())},
            func()(uint32,bool){return h.node(x.Result)},
            func()(uint32,bool){return nameManagerBoolHash(x.IsPure)},
            func()(uint32,bool){return nameManagerBodyHash(h,x.Body)},
        )
    case *PImplementationProofPredicateAlias:
        if x==nil{return 0,false}
        return h.product(x,"PImplementationProofPredicateAlias",
            func()(uint32,bool){return h.node(x.Left)},
            func()(uint32,bool){return h.node(x.Right)},
        )
    default: return 0,false
    }
}
