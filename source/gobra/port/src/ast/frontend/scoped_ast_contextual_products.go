// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06 Ast.scala;
// explicit source case-class equality for contextual expression/statement
// products. Untranslated nested source products are technical unknown.
package frontend

import (
    "unicode/utf8"
    "gobra-direct/util"
)

type scopedExactAstPair struct { left,right PNode }
type scopedExactAstComparison struct { active map[scopedExactAstPair]bool }

func newScopedExactAstComparison() *scopedExactAstComparison {
    return &scopedExactAstComparison{active:make(map[scopedExactAstPair]bool)}
}

// The explicit subset is closed over its recursively admitted products.
// A source-class mismatch against a known concrete constructor is false;
// two unadmitted constructor classes, or an unavailable nested comparison,
// are unknown, never compared by raw Go pointer inequality or reflection.
func (c *scopedExactAstComparison) compare(a,b PNode) (bool,bool,bool) {
    if a==nil||b==nil{return false,false,false}
    equal,known,handled:=c.one(a,b)
    if handled{return equal,known,true}
    // If only the right constructor is admitted, their distinct concrete
    // classes establish inequality without inspecting the unadmitted value.
    return c.one(b,a)
}
func (c *scopedExactAstComparison) nested(a,b PNode) (bool,bool) {
    equal,known,_:=c.compare(a,b)
    return equal,known
}

// Called only from an explicit actual Scala case-class constructor arm.
// A single retained case-class object is reflexively equal, independently
// of unsupported fields. Distinct native pointers are never evidence of
// inequality: compare original fields in order with recursive source laws.
func scopedExactAstCase[T interface{PNode;comparable}](c *scopedExactAstComparison,a T,b PNode,fields func(T,T)(bool,bool)) (bool,bool,bool) {
    var zero T
    if a==zero{return false,false,true}
    other,ok:=b.(T)
    if !ok{return false,true,true}
    if other==zero{return false,false,true}
    if a==other{return true,true,true}
    pair:=scopedExactAstPair{left:a,right:other}
    if c.active[pair]{return false,false,true}
    c.active[pair]=true
    defer delete(c.active,pair)
    equal,known:=fields(a,other)
    return equal,known,true
}

// Public exact partial contract, used by contextual stable-identifier
// patterns. There is no old generic comparator fallback within this domain.
func ScopedAstExactProductEqual(a,b PNode) (equal,known bool) {
    equal,known,_=newScopedExactAstComparison().compare(a,b)
    return equal,known
}

type scopedExactAstCheck func()(bool,bool)
func scopedExactAstFields(checks ...scopedExactAstCheck) (bool,bool) {
    for _,check:=range checks{
        equal,known:=check()
        if !known||!equal{return equal,known}
    }
    return true,true
}
func (c *scopedExactAstComparison) node(a,b PNode) scopedExactAstCheck {
    return func()(bool,bool){return c.nested(a,b)}
}
func scopedExactImportPresVector(c *scopedExactAstComparison,a,b SourceImportPresVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactShareableParametersVector(c *scopedExactAstComparison,a,b SourceShareableParametersVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactTriggerExpressionsVector(c *scopedExactAstComparison,a,b SourceTriggerExpressionsVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactDomainFunctionsVector(c *scopedExactAstComparison,a,b SourceDomainFunctionsVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactDomainAxiomsVector(c *scopedExactAstComparison,a,b SourceDomainAxiomsVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactInterfaceEmbeddedVector(c *scopedExactAstComparison,a,b SourceInterfaceEmbeddedVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactInterfaceMethodSpecsVector(c *scopedExactAstComparison,a,b SourceInterfaceMethodSpecsVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactInterfacePredSpecsVector(c *scopedExactAstComparison,a,b SourceInterfacePredSpecsVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactPredTypeArgsVector(c *scopedExactAstComparison,a,b SourcePredTypeArgsVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactMatchExpClausesVector(c *scopedExactAstComparison,a,b SourceMatchExpClausesVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactGhostCollectionUpdateClausesVector(c *scopedExactAstComparison,a,b SourceGhostCollectionUpdateClausesVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactIfClausesVector(c *scopedExactAstComparison,a,b SourceIfClausesVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactDefLikeIDsVector(c *scopedExactAstComparison,a,b SourceDefLikeIDsVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactSelectDfltVector(c *scopedExactAstComparison,a,b SourceSelectDfltVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactSelectShortRecvVector(c *scopedExactAstComparison,a,b SourceSelectShortRecvVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactSelectAssRecvVector(c *scopedExactAstComparison,a,b SourceSelectAssRecvVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactSelectRecvVector(c *scopedExactAstComparison,a,b SourceSelectRecvVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactSelectSendVector(c *scopedExactAstComparison,a,b SourceSelectSendVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactSwitchDefaultBlocksVector(c *scopedExactAstComparison,a,b SourceSwitchDefaultBlocksVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactTypeSwitchCasesVector(c *scopedExactAstComparison,a,b SourceTypeSwitchCasesVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactExprSwitchCasesVector(c *scopedExactAstComparison,a,b SourceExprSwitchCasesVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactMethodImplementationProofsVector(c *scopedExactAstComparison,a,b SourceMethodImplementationProofsVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactImplementationProofAliasesVector(c *scopedExactAstComparison,a,b SourceImplementationProofAliasesVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactConstSpecsVector(c *scopedExactAstComparison,a,b SourceConstSpecsVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactMatchPatternVector(c *scopedExactAstComparison,a,b SourceMatchPatternVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactTriggerListVector(c *scopedExactAstComparison,a,b SourceTriggerListVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactBoundVariablesVector(c *scopedExactAstComparison,a,b SourceBoundVariablesVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactPredArgsVector(c *scopedExactAstComparison,a,b SourcePredArgsVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactSourceAstOptionVector(c,a.Values(),b.Values())() }
}
func scopedExactMeasureTupleVector(c *scopedExactAstComparison,a,b SourceMeasureTupleVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactLoopInvariantsVector(c *scopedExactAstComparison,a,b SourceLoopInvariantsVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactResultOutsVector(c *scopedExactAstComparison,a,b SourceResultOutsVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactStatementVector(c *scopedExactAstComparison,a,b SourceStatementVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactClosureSpecParamsVector(c *scopedExactAstComparison,a,b SourceClosureSpecParamsVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactMatchStmtClausesVector(c *scopedExactAstComparison,a,b SourceMatchStmtClausesVector) scopedExactAstCheck {
    return func()(bool,bool) { return scopedExactAstVector(c,a.Values(),b.Values())() }
}
func scopedExactAstVector[T PNode](c *scopedExactAstComparison,a,b []T) scopedExactAstCheck {
    return func()(bool,bool){
        // Scala immutable Vector value equality, including empty vectors.
        if len(a)!=len(b){return false,true}
        for i,x:=range a{
            equal,known:=c.nested(x,b[i])
            if !known||!equal{return equal,known}
        }
        return true,true
    }
}
func scopedExactAstOption[T PNode](c *scopedExactAstComparison,a,b AstOption[T]) scopedExactAstCheck {
    return func()(bool,bool){
        // Compare Some/None constructors before their payload. A stale
        // native absent Value does not exist in Scala's None product.
        if a.Defined!=b.Defined{return false,true}
        if !a.Defined{return true,true}
        return c.nested(a.Value,b.Value)
    }
}
func scopedExactSourceAstNodeOption[T PNode](c *scopedExactAstComparison,a,b SourceAstOption[T]) scopedExactAstCheck {
    return func()(bool,bool){
        if a.IsDefined()!=b.IsDefined(){return false,true}
        if a.IsEmpty(){return true,true}
        return c.nested(a.Get(),b.Get())
    }
}
func scopedExactAstBool(a,b bool) scopedExactAstCheck {
    return func()(bool,bool){return a==b,true}
}
func scopedExactAstBools(a,b []bool) scopedExactAstCheck {
    return func()(bool,bool){
        if len(a)!=len(b){return false,true}
        for i,x:=range a{if x!=b[i]{return false,true}}
        return true,true
    }
}
func scopedExactAstString(a,b string) (bool,bool) {
    // Valid scalar encodings compare equal precisely when their JVM UTF16
    // code-unit sequences do. Invalid native text has no source witness.
    if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false}
    return a==b,true
}
func scopedExactAstNumBase(b util.NumBase) bool {
    switch b { case util.Binary,util.Octal,util.Hexadecimal,util.Decimal:return true }
    return false
}


// Package name/String vectors retain JVM String value equality (not
// reference equality). Invalid native Unicode has no source witness.
func scopedExactAstStringCheck(a,b string) scopedExactAstCheck {
    return func()(bool,bool){return scopedExactAstString(a,b)}
}
func scopedExactAstStrings(a,b []string) scopedExactAstCheck {
    return func()(bool,bool){
        if len(a)!=len(b){return false,true}
        for i,x:=range a{
            equal,known:=scopedExactAstString(x,b[i])
            if !known||!equal{return equal,known}
        }
        return true,true
    }
}

// PositionManager is the original ordinary reference class: Ast.scala
// extends Kiama Messaging and neither overrides equality. In contrast,
// Source.scala PackageInfo explicitly compares the immutable id String,
// not a native pointer or its IsBuiltIn flag/derived ViperID cache.
func scopedExactAstPositions(a,b *PositionManager) scopedExactAstCheck {
    return func()(bool,bool){
        if a==nil||b==nil{return false,false}
        return a==b,true
    }
}
func scopedExactAstPackageInfo(a,b *PackageInfo) scopedExactAstCheck {
    return func()(bool,bool){
        if a==nil||b==nil{return false,false}
        if a.ID()!=a.UniquePath+" - "+a.Name||b.ID()!=b.UniquePath+" - "+b.Name{return false,false}
        return scopedExactAstString(a.ID(),b.ID())
    }
}

// Source Option[(PBodyParameterInfo,PBlock)] retains the actual Tuple2.
// Its case-class equality compares the ordered tuple values, not its
// occurrence identity (which is used separately by Positions).
func scopedExactAstBody(c *scopedExactAstComparison,a,b SourceAstOption[*SourceBodyPair]) scopedExactAstCheck {
    return func()(bool,bool){
        if a.IsDefined()!=b.IsDefined(){return false,true}
        if a.IsEmpty(){return true,true}
        left,right:=a.Get(),b.Get()
        if left==right { return true,true }
        if left==nil || right==nil { return false,true }
        return scopedExactAstFields(c.node(left.First(),right.First()),c.node(left.Second(),right.Second()))
    }
}
func scopedExactSourceAstOptionVector[T PNode](c *scopedExactAstComparison,a,b []SourceAstOption[T]) scopedExactAstCheck {
    return func()(bool,bool){
        if len(a)!=len(b){return false,true}
        for i,x:=range a{
            equal,known:=scopedExactSourceAstNodeOption(c,x,b[i])()
            if !known||!equal{return equal,known}
        }
        return true,true
    }
}

// SyntheticMethods.scala equalsCore (Scala 2.13.18) checks primitive
// constructor fields first, then reference fields in declaration order.
// No positions, attribution monitors, lazy derived fields or source text.
func (c *scopedExactAstComparison) one(a,b PNode) (bool,bool,bool) {
    switch x:=a.(type){
    case *PNilLit:
        return scopedExactAstCase(c,x,b,func(a,b *PNilLit)(bool,bool){
            return true,true
        })
    case *PIota:
        return scopedExactAstCase(c,x,b,func(a,b *PIota)(bool,bool){
            return true,true
        })
    case *PEmptyStmt:
        return scopedExactAstCase(c,x,b,func(a,b *PEmptyStmt)(bool,bool){
            return true,true
        })
    case *PWildcard:
        return scopedExactAstCase(c,x,b,func(a,b *PWildcard)(bool,bool){
            return true,true
        })
    case *PFullPerm:
        return scopedExactAstCase(c,x,b,func(a,b *PFullPerm)(bool,bool){
            return true,true
        })
    case *PNoPerm:
        return scopedExactAstCase(c,x,b,func(a,b *PNoPerm)(bool,bool){
            return true,true
        })
    case *PBoolType:
        return scopedExactAstCase(c,x,b,func(a,b *PBoolType)(bool,bool){
            return true,true
        })
    case *PStringType:
        return scopedExactAstCase(c,x,b,func(a,b *PStringType)(bool,bool){
            return true,true
        })
    case *PPermissionType:
        return scopedExactAstCase(c,x,b,func(a,b *PPermissionType)(bool,bool){
            return true,true
        })
    case *PIntegerGhostType:
        return scopedExactAstCase(c,x,b,func(a,b *PIntegerGhostType)(bool,bool){
            return true,true
        })
    case *PIntType:
        return scopedExactAstCase(c,x,b,func(a,b *PIntType)(bool,bool){
            return true,true
        })
    case *PInt8Type:
        return scopedExactAstCase(c,x,b,func(a,b *PInt8Type)(bool,bool){
            return true,true
        })
    case *PInt16Type:
        return scopedExactAstCase(c,x,b,func(a,b *PInt16Type)(bool,bool){
            return true,true
        })
    case *PInt32Type:
        return scopedExactAstCase(c,x,b,func(a,b *PInt32Type)(bool,bool){
            return true,true
        })
    case *PInt64Type:
        return scopedExactAstCase(c,x,b,func(a,b *PInt64Type)(bool,bool){
            return true,true
        })
    case *PRune:
        return scopedExactAstCase(c,x,b,func(a,b *PRune)(bool,bool){
            return true,true
        })
    case *PUIntType:
        return scopedExactAstCase(c,x,b,func(a,b *PUIntType)(bool,bool){
            return true,true
        })
    case *PUInt8Type:
        return scopedExactAstCase(c,x,b,func(a,b *PUInt8Type)(bool,bool){
            return true,true
        })
    case *PUInt16Type:
        return scopedExactAstCase(c,x,b,func(a,b *PUInt16Type)(bool,bool){
            return true,true
        })
    case *PUInt32Type:
        return scopedExactAstCase(c,x,b,func(a,b *PUInt32Type)(bool,bool){
            return true,true
        })
    case *PUInt64Type:
        return scopedExactAstCase(c,x,b,func(a,b *PUInt64Type)(bool,bool){
            return true,true
        })
    case *PByte:
        return scopedExactAstCase(c,x,b,func(a,b *PByte)(bool,bool){
            return true,true
        })
    case *PUIntPtr:
        return scopedExactAstCase(c,x,b,func(a,b *PUIntPtr)(bool,bool){
            return true,true
        })
    case *PFloat32:
        return scopedExactAstCase(c,x,b,func(a,b *PFloat32)(bool,bool){
            return true,true
        })
    case *PFloat64:
        return scopedExactAstCase(c,x,b,func(a,b *PFloat64)(bool,bool){
            return true,true
        })
    case *PAddOp:
        return scopedExactAstCase(c,x,b,func(a,b *PAddOp)(bool,bool){
            return true,true
        })
    case *PSubOp:
        return scopedExactAstCase(c,x,b,func(a,b *PSubOp)(bool,bool){
            return true,true
        })
    case *PMulOp:
        return scopedExactAstCase(c,x,b,func(a,b *PMulOp)(bool,bool){
            return true,true
        })
    case *PDivOp:
        return scopedExactAstCase(c,x,b,func(a,b *PDivOp)(bool,bool){
            return true,true
        })
    case *PModOp:
        return scopedExactAstCase(c,x,b,func(a,b *PModOp)(bool,bool){
            return true,true
        })
    case *PBitAndOp:
        return scopedExactAstCase(c,x,b,func(a,b *PBitAndOp)(bool,bool){
            return true,true
        })
    case *PBitOrOp:
        return scopedExactAstCase(c,x,b,func(a,b *PBitOrOp)(bool,bool){
            return true,true
        })
    case *PBitXorOp:
        return scopedExactAstCase(c,x,b,func(a,b *PBitXorOp)(bool,bool){
            return true,true
        })
    case *PBitClearOp:
        return scopedExactAstCase(c,x,b,func(a,b *PBitClearOp)(bool,bool){
            return true,true
        })
    case *PShiftLeftOp:
        return scopedExactAstCase(c,x,b,func(a,b *PShiftLeftOp)(bool,bool){
            return true,true
        })
    case *PShiftRightOp:
        return scopedExactAstCase(c,x,b,func(a,b *PShiftRightOp)(bool,bool){
            return true,true
        })
    case *PIdnDef:
        return scopedExactAstCase(c,x,b,func(a,b *PIdnDef)(bool,bool){
            return scopedExactAstString(a.Name,b.Name)
        })
    case *PIdnUse:
        return scopedExactAstCase(c,x,b,func(a,b *PIdnUse)(bool,bool){
            return scopedExactAstString(a.Name,b.Name)
        })
    case *PIdnUnk:
        return scopedExactAstCase(c,x,b,func(a,b *PIdnUnk)(bool,bool){
            return scopedExactAstString(a.Name,b.Name)
        })
    case *PLabelDef:
        return scopedExactAstCase(c,x,b,func(a,b *PLabelDef)(bool,bool){
            return scopedExactAstString(a.Name,b.Name)
        })
    case *PLabelUse:
        return scopedExactAstCase(c,x,b,func(a,b *PLabelUse)(bool,bool){
            return scopedExactAstString(a.Name,b.Name)
        })
    case *PBoolLit:
        return scopedExactAstCase(c,x,b,func(a,b *PBoolLit)(bool,bool){
            return scopedExactAstFields(scopedExactAstBool(a.Lit,b.Lit))
        })
    case *PIntLit:
        return scopedExactAstCase(c,x,b,func(a,b *PIntLit)(bool,bool){
            if a.Lit==nil||b.Lit==nil{return false,false}
            if a.Lit.Cmp(b.Lit)!=0{return false,true}
            if !scopedExactAstNumBase(a.Base)||!scopedExactAstNumBase(b.Base){return false,false}
            return a.Base==b.Base,true
        })
    case *PFloatLit:
        return scopedExactAstCase(c,x,b,func(a,b *PFloatLit)(bool,bool){
            return EqualParsedSourceFloatLiterals(a,b)
        })
    case *PStringLit:
        return scopedExactAstCase(c,x,b,func(a,b *PStringLit)(bool,bool){
            return a.Lit.Equals(b.Lit),true
        })
    case *PNamedOperand:
        return scopedExactAstCase(c,x,b,func(a,b *PNamedOperand)(bool,bool){
            return scopedExactAstFields(c.node(a.Id,b.Id))
        })
    case *PIdentifierKey:
        return scopedExactAstCase(c,x,b,func(a,b *PIdentifierKey)(bool,bool){
            return scopedExactAstFields(c.node(a.Id,b.Id))
        })
    case *PUnfolding:
        return scopedExactAstCase(c,x,b,func(a,b *PUnfolding)(bool,bool){
            return scopedExactAstFields(c.node(a.Pred,b.Pred),c.node(a.Op,b.Op))
        })
    case *PAsserting:
        return scopedExactAstCase(c,x,b,func(a,b *PAsserting)(bool,bool){
            return scopedExactAstFields(c.node(a.Ass,b.Ass),c.node(a.Op,b.Op))
        })
    case *POld:
        return scopedExactAstCase(c,x,b,func(a,b *POld)(bool,bool){
            return scopedExactAstFields(c.node(a.Operand,b.Operand))
        })
    case *PBefore:
        return scopedExactAstCase(c,x,b,func(a,b *PBefore)(bool,bool){
            return scopedExactAstFields(c.node(a.Operand,b.Operand))
        })
    case *PReference:
        return scopedExactAstCase(c,x,b,func(a,b *PReference)(bool,bool){
            return scopedExactAstFields(c.node(a.Operand,b.Operand))
        })
    case *PReceive:
        return scopedExactAstCase(c,x,b,func(a,b *PReceive)(bool,bool){
            return scopedExactAstFields(c.node(a.Operand,b.Operand))
        })
    case *PNegation:
        return scopedExactAstCase(c,x,b,func(a,b *PNegation)(bool,bool){
            return scopedExactAstFields(c.node(a.Operand,b.Operand))
        })
    case *PBitNegation:
        return scopedExactAstCase(c,x,b,func(a,b *PBitNegation)(bool,bool){
            return scopedExactAstFields(c.node(a.Operand,b.Operand))
        })
    case *PLabeledOld:
        return scopedExactAstCase(c,x,b,func(a,b *PLabeledOld)(bool,bool){
            return scopedExactAstFields(c.node(a.Label,b.Label),c.node(a.Operand,b.Operand))
        })
    case *PPredicateAccess:
        return scopedExactAstCase(c,x,b,func(a,b *PPredicateAccess)(bool,bool){
            return scopedExactAstFields(c.node(a.Pred,b.Pred),c.node(a.Perm,b.Perm))
        })
    case *PAccess:
        return scopedExactAstCase(c,x,b,func(a,b *PAccess)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp),c.node(a.Perm,b.Perm))
        })
    case *PInvoke:
        return scopedExactAstCase(c,x,b,func(a,b *PInvoke)(bool,bool){
            return scopedExactAstFields(scopedExactAstBool(a.Reveal,b.Reveal),c.node(a.Base,b.Base),scopedExactMeasureTupleVector(c,a.Args,b.Args),scopedExactSourceAstNodeOption(c,a.Spec,b.Spec))
        })
    case *PClosureSpecInstance:
        return scopedExactAstCase(c,x,b,func(a,b *PClosureSpecInstance)(bool,bool){
            return scopedExactAstFields(c.node(a.Func,b.Func),scopedExactClosureSpecParamsVector(c,a.Params,b.Params))
        })
    case *PDot:
        return scopedExactAstCase(c,x,b,func(a,b *PDot)(bool,bool){
            return scopedExactAstFields(c.node(a.Base,b.Base),c.node(a.Id,b.Id))
        })
    case *PDeref:
        return scopedExactAstCase(c,x,b,func(a,b *PDeref)(bool,bool){
            return scopedExactAstFields(c.node(a.Base,b.Base))
        })
    case *PIndexedExp:
        return scopedExactAstCase(c,x,b,func(a,b *PIndexedExp)(bool,bool){
            return scopedExactAstFields(c.node(a.Base,b.Base),c.node(a.Index,b.Index))
        })
    case *PSliceExp:
        return scopedExactAstCase(c,x,b,func(a,b *PSliceExp)(bool,bool){
            return scopedExactAstFields(c.node(a.Base,b.Base),scopedExactSourceAstNodeOption(c,a.Low,b.Low),scopedExactSourceAstNodeOption(c,a.High,b.High),scopedExactSourceAstNodeOption(c,a.Cap,b.Cap))
        })
    case *PTypeAssertion:
        return scopedExactAstCase(c,x,b,func(a,b *PTypeAssertion)(bool,bool){
            return scopedExactAstFields(c.node(a.Base,b.Base),c.node(a.Typ,b.Typ))
        })
    case *PEquals:
        return scopedExactAstCase(c,x,b,func(a,b *PEquals)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PUnequals:
        return scopedExactAstCase(c,x,b,func(a,b *PUnequals)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PGhostEquals:
        return scopedExactAstCase(c,x,b,func(a,b *PGhostEquals)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PGhostUnequals:
        return scopedExactAstCase(c,x,b,func(a,b *PGhostUnequals)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PElem:
        return scopedExactAstCase(c,x,b,func(a,b *PElem)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PMultiplicity:
        return scopedExactAstCase(c,x,b,func(a,b *PMultiplicity)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PAnd:
        return scopedExactAstCase(c,x,b,func(a,b *PAnd)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *POr:
        return scopedExactAstCase(c,x,b,func(a,b *POr)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PLess:
        return scopedExactAstCase(c,x,b,func(a,b *PLess)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PAtMost:
        return scopedExactAstCase(c,x,b,func(a,b *PAtMost)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PGreater:
        return scopedExactAstCase(c,x,b,func(a,b *PGreater)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PAtLeast:
        return scopedExactAstCase(c,x,b,func(a,b *PAtLeast)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PAdd:
        return scopedExactAstCase(c,x,b,func(a,b *PAdd)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PSub:
        return scopedExactAstCase(c,x,b,func(a,b *PSub)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PMul:
        return scopedExactAstCase(c,x,b,func(a,b *PMul)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PMod:
        return scopedExactAstCase(c,x,b,func(a,b *PMod)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PDiv:
        return scopedExactAstCase(c,x,b,func(a,b *PDiv)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PImplication:
        return scopedExactAstCase(c,x,b,func(a,b *PImplication)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PConditional:
        return scopedExactAstCase(c,x,b,func(a,b *PConditional)(bool,bool){
            return scopedExactAstFields(c.node(a.Cond,b.Cond),c.node(a.Thn,b.Thn),c.node(a.Els,b.Els))
        })
    case *PGhostCollectionUpdate:
        return scopedExactAstCase(c,x,b,func(a,b *PGhostCollectionUpdate)(bool,bool){
            return scopedExactAstFields(c.node(a.Col,b.Col),scopedExactGhostCollectionUpdateClausesVector(c,a.Clauses,b.Clauses))
        })
    case *PGhostCollectionUpdateClause:
        return scopedExactAstCase(c,x,b,func(a,b *PGhostCollectionUpdateClause)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PLength:
        return scopedExactAstCase(c,x,b,func(a,b *PLength)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PCapacity:
        return scopedExactAstCase(c,x,b,func(a,b *PCapacity)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PMapKeys:
        return scopedExactAstCase(c,x,b,func(a,b *PMapKeys)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PMapValues:
        return scopedExactAstCase(c,x,b,func(a,b *PMapValues)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PExpCompositeVal:
        return scopedExactAstCase(c,x,b,func(a,b *PExpCompositeVal)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PCompositeLit:
        return scopedExactAstCase(c,x,b,func(a,b *PCompositeLit)(bool,bool){
            return scopedExactAstFields(c.node(a.Typ,b.Typ),c.node(a.Lit,b.Lit))
        })
    case *PCompositeLitOrPredConstructor:
        return scopedExactAstCase(c,x,b,func(a,b *PCompositeLitOrPredConstructor)(bool,bool){
            return scopedExactAstFields(c.node(a.Typ,b.Typ),c.node(a.Lit,b.Lit))
        })
    case *PLiteralValue:
        return scopedExactAstCase(c,x,b,func(a,b *PLiteralValue)(bool,bool){
            return scopedExactAstFields(scopedExactClosureSpecParamsVector(c,a.Elems,b.Elems))
        })
    case *PKeyedElement:
        return scopedExactAstCase(c,x,b,func(a,b *PKeyedElement)(bool,bool){
            return scopedExactAstFields(scopedExactSourceAstNodeOption(c,a.Key,b.Key),c.node(a.Exp,b.Exp))
        })
    case *PLitCompositeVal:
        return scopedExactAstCase(c,x,b,func(a,b *PLitCompositeVal)(bool,bool){
            return scopedExactAstFields(c.node(a.Lit,b.Lit))
        })
    case *PExpressionStmt:
        return scopedExactAstCase(c,x,b,func(a,b *PExpressionStmt)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PSendStmt:
        return scopedExactAstCase(c,x,b,func(a,b *PSendStmt)(bool,bool){
            return scopedExactAstFields(c.node(a.Channel,b.Channel),c.node(a.Msg,b.Msg))
        })
    case *PAssignment:
        return scopedExactAstCase(c,x,b,func(a,b *PAssignment)(bool,bool){
            return scopedExactAstFields(scopedExactMeasureTupleVector(c,a.Right,b.Right),scopedExactAstVector(c,a.Left.Values(),b.Left.Values()))
        })
    case *PAssignmentWithOp:
        return scopedExactAstCase(c,x,b,func(a,b *PAssignmentWithOp)(bool,bool){
            return scopedExactAstFields(c.node(a.Right,b.Right),c.node(a.Op,b.Op),c.node(a.Left,b.Left))
        })
    case *PShortVarDecl:
        return scopedExactAstCase(c,x,b,func(a,b *PShortVarDecl)(bool,bool){
            return scopedExactAstFields(scopedExactMeasureTupleVector(c,a.Right,b.Right),scopedExactAstVector(c,a.Left.Values(),b.Left.Values()),scopedExactAstBools(a.Addressable.Values(),b.Addressable.Values()))
        })
    case *PReturn:
        return scopedExactAstCase(c,x,b,func(a,b *PReturn)(bool,bool){
            return scopedExactAstFields(scopedExactMeasureTupleVector(c,a.Exps,b.Exps))
        })
    case *PBlock:
        return scopedExactAstCase(c,x,b,func(a,b *PBlock)(bool,bool){
            return scopedExactAstFields(scopedExactStatementVector(c,a.Stmts,b.Stmts))
        })
    case *PBreak:
        return scopedExactAstCase(c,x,b,func(a,b *PBreak)(bool,bool){
            if a.Label.IsDefined()!=b.Label.IsDefined() { return false,true }
            if a.Label.IsEmpty() { return true,true }
            return scopedExactAstFields(c.node(a.Label.Get(),b.Label.Get()))
        })
    case *PContinue:
        return scopedExactAstCase(c,x,b,func(a,b *PContinue)(bool,bool){
            if a.Label.IsDefined()!=b.Label.IsDefined() { return false,true }
            if a.Label.IsEmpty() { return true,true }
            return scopedExactAstFields(c.node(a.Label.Get(),b.Label.Get()))
        })
    case *PGoto:
        return scopedExactAstCase(c,x,b,func(a,b *PGoto)(bool,bool){
            return scopedExactAstFields(c.node(a.Label,b.Label))
        })
    case *PLabeledStmt:
        return scopedExactAstCase(c,x,b,func(a,b *PLabeledStmt)(bool,bool){
            return scopedExactAstFields(c.node(a.Label,b.Label),c.node(a.Stmt,b.Stmt))
        })
    case *PIfStmt:
        return scopedExactAstCase(c,x,b,func(a,b *PIfStmt)(bool,bool){
            return scopedExactAstFields(scopedExactIfClausesVector(c,a.Ifs,b.Ifs),scopedExactSourceAstNodeOption(c,a.Els,b.Els))
        })
    case *PIfClause:
        return scopedExactAstCase(c,x,b,func(a,b *PIfClause)(bool,bool){
            return scopedExactAstFields(scopedExactSourceAstNodeOption(c,a.Pre,b.Pre),c.node(a.Condition,b.Condition),c.node(a.Body,b.Body))
        })
    case *PExprSwitchStmt:
        return scopedExactAstCase(c,x,b,func(a,b *PExprSwitchStmt)(bool,bool){
            return scopedExactAstFields(scopedExactSourceAstNodeOption(c,a.Pre,b.Pre),c.node(a.Exp,b.Exp),scopedExactExprSwitchCasesVector(c,a.Cases,b.Cases),scopedExactSwitchDefaultBlocksVector(c,a.Dflt,b.Dflt))
        })
    case *PTypeSwitchStmt:
        return scopedExactAstCase(c,x,b,func(a,b *PTypeSwitchStmt)(bool,bool){
            return scopedExactAstFields(scopedExactSourceAstNodeOption(c,a.Pre,b.Pre),c.node(a.Exp,b.Exp),scopedExactSourceAstNodeOption(c,a.Binder,b.Binder),scopedExactTypeSwitchCasesVector(c,a.Cases,b.Cases),scopedExactSwitchDefaultBlocksVector(c,a.Dflt,b.Dflt))
        })
    case *PExprSwitchCase:
        return scopedExactAstCase(c,x,b,func(a,b *PExprSwitchCase)(bool,bool){
            return scopedExactAstFields(scopedExactMeasureTupleVector(c,a.Left,b.Left),c.node(a.Body,b.Body))
        })
    case *PTypeSwitchCase:
        return scopedExactAstCase(c,x,b,func(a,b *PTypeSwitchCase)(bool,bool){
            return scopedExactAstFields(scopedExactAstVector(c,a.Left.Values(),b.Left.Values()),c.node(a.Body,b.Body))
        })
    case *PExprSwitchDflt:
        return scopedExactAstCase(c,x,b,func(a,b *PExprSwitchDflt)(bool,bool){
            return scopedExactAstFields(c.node(a.Body,b.Body))
        })
    case *PTypeSwitchDflt:
        return scopedExactAstCase(c,x,b,func(a,b *PTypeSwitchDflt)(bool,bool){
            return scopedExactAstFields(c.node(a.Body,b.Body))
        })
    case *PConstDecl:
        return scopedExactAstCase(c,x,b,func(a,b *PConstDecl)(bool,bool){
            return scopedExactAstFields(scopedExactConstSpecsVector(c,a.Specs,b.Specs))
        })
    case *PConstSpec:
        return scopedExactAstCase(c,x,b,func(a,b *PConstSpec)(bool,bool){
            return scopedExactAstFields(scopedExactSourceAstNodeOption(c,a.Typ,b.Typ),scopedExactMeasureTupleVector(c,a.Right,b.Right),scopedExactDefLikeIDsVector(c,a.Left,b.Left))
        })
    case *PVarDecl:
        return scopedExactAstCase(c,x,b,func(a,b *PVarDecl)(bool,bool){
            return scopedExactAstFields(scopedExactSourceAstNodeOption(c,a.Typ,b.Typ),scopedExactMeasureTupleVector(c,a.Right,b.Right),scopedExactDefLikeIDsVector(c,a.Left,b.Left),scopedExactAstBools(a.Addressable.Values(),b.Addressable.Values()))
        })
    case *PTypeDef:
        return scopedExactAstCase(c,x,b,func(a,b *PTypeDef)(bool,bool){
            return scopedExactAstFields(c.node(a.Right,b.Right),c.node(a.Left,b.Left))
        })
    case *PTypeAlias:
        return scopedExactAstCase(c,x,b,func(a,b *PTypeAlias)(bool,bool){
            return scopedExactAstFields(c.node(a.Right,b.Right),c.node(a.Left,b.Left))
        })
    case *PArrayType:
        return scopedExactAstCase(c,x,b,func(a,b *PArrayType)(bool,bool){
            return scopedExactAstFields(c.node(a.Len,b.Len),c.node(a.Elem,b.Elem))
        })
    case *PImplicitSizeArrayType:
        return scopedExactAstCase(c,x,b,func(a,b *PImplicitSizeArrayType)(bool,bool){
            return scopedExactAstFields(c.node(a.Elem,b.Elem))
        })
    case *PSliceType:
        return scopedExactAstCase(c,x,b,func(a,b *PSliceType)(bool,bool){
            return scopedExactAstFields(c.node(a.Elem,b.Elem))
        })
    case *PVariadicType:
        return scopedExactAstCase(c,x,b,func(a,b *PVariadicType)(bool,bool){
            return scopedExactAstFields(c.node(a.Elem,b.Elem))
        })
    case *PBiChannelType:
        return scopedExactAstCase(c,x,b,func(a,b *PBiChannelType)(bool,bool){
            return scopedExactAstFields(c.node(a.Elem,b.Elem))
        })
    case *PSendChannelType:
        return scopedExactAstCase(c,x,b,func(a,b *PSendChannelType)(bool,bool){
            return scopedExactAstFields(c.node(a.Elem,b.Elem))
        })
    case *PRecvChannelType:
        return scopedExactAstCase(c,x,b,func(a,b *PRecvChannelType)(bool,bool){
            return scopedExactAstFields(c.node(a.Elem,b.Elem))
        })
    case *PSequenceType:
        return scopedExactAstCase(c,x,b,func(a,b *PSequenceType)(bool,bool){
            return scopedExactAstFields(c.node(a.Elem,b.Elem))
        })
    case *PSetType:
        return scopedExactAstCase(c,x,b,func(a,b *PSetType)(bool,bool){
            return scopedExactAstFields(c.node(a.Elem,b.Elem))
        })
    case *PMultisetType:
        return scopedExactAstCase(c,x,b,func(a,b *PMultisetType)(bool,bool){
            return scopedExactAstFields(c.node(a.Elem,b.Elem))
        })
    case *POptionType:
        return scopedExactAstCase(c,x,b,func(a,b *POptionType)(bool,bool){
            return scopedExactAstFields(c.node(a.Elem,b.Elem))
        })
    case *PGhostPointerType:
        return scopedExactAstCase(c,x,b,func(a,b *PGhostPointerType)(bool,bool){
            return scopedExactAstFields(c.node(a.Elem,b.Elem))
        })
    case *PGhostSliceType:
        return scopedExactAstCase(c,x,b,func(a,b *PGhostSliceType)(bool,bool){
            return scopedExactAstFields(c.node(a.Elem,b.Elem))
        })
    case *PMapType:
        return scopedExactAstCase(c,x,b,func(a,b *PMapType)(bool,bool){
            return scopedExactAstFields(c.node(a.Key,b.Key),c.node(a.Elem,b.Elem))
        })
    case *PMathematicalMapType:
        return scopedExactAstCase(c,x,b,func(a,b *PMathematicalMapType)(bool,bool){
            return scopedExactAstFields(c.node(a.Keys,b.Keys),c.node(a.Values,b.Values))
        })
    case *PPackage:
        return scopedExactAstCase(c,x,b,func(a,b *PPackage)(bool,bool){
            return scopedExactAstFields(c.node(a.PackageClause,b.PackageClause),scopedExactAstVector(c,a.Programs.Values(),b.Programs.Values()),scopedExactAstPositions(a.Positions,b.Positions),scopedExactAstPackageInfo(a.Info,b.Info))
        })
    case *PProgram:
        return scopedExactAstCase(c,x,b,func(a,b *PProgram)(bool,bool){
            return scopedExactAstFields(c.node(a.PackageClause,b.PackageClause),scopedExactAstVector(c,a.PkgInvariants.Values(),b.PkgInvariants.Values()),scopedExactAstVector(c,a.Imports.Values(),b.Imports.Values()),scopedExactAstVector(c,a.Friends.Values(),b.Friends.Values()),scopedExactAstVector(c,a.Declarations.Values(),b.Declarations.Values()))
        })
    case *PPreamble:
        return scopedExactAstCase(c,x,b,func(a,b *PPreamble)(bool,bool){
            return scopedExactAstFields(c.node(a.PackageClause,b.PackageClause),scopedExactAstVector(c,a.PkgInvariants.Values(),b.PkgInvariants.Values()),scopedExactAstVector(c,a.Imports.Values(),b.Imports.Values()),scopedExactAstVector(c,a.Friends.Values(),b.Friends.Values()),scopedExactAstPositions(a.Positions,b.Positions))
        })
    case *PPkgInvariant:
        return scopedExactAstCase(c,x,b,func(a,b *PPkgInvariant)(bool,bool){
            return scopedExactAstFields(scopedExactAstBool(a.Duplicable,b.Duplicable),c.node(a.Inv,b.Inv))
        })
    case *PPackageClause:
        return scopedExactAstCase(c,x,b,func(a,b *PPackageClause)(bool,bool){
            return scopedExactAstFields(c.node(a.ID,b.ID))
        })
    case *PPkgDef:
        return scopedExactAstCase(c,x,b,func(a,b *PPkgDef)(bool,bool){
            return scopedExactAstFields(scopedExactAstStringCheck(a.Name,b.Name))
        })
    case *PPkgUse:
        return scopedExactAstCase(c,x,b,func(a,b *PPkgUse)(bool,bool){
            return scopedExactAstFields(scopedExactAstStringCheck(a.Name,b.Name))
        })
    case *PExplicitQualifiedImport:
        return scopedExactAstCase(c,x,b,func(a,b *PExplicitQualifiedImport)(bool,bool){
            return scopedExactAstFields(c.node(a.Qualifier,b.Qualifier),scopedExactAstStringCheck(a.Path,b.Path),scopedExactImportPresVector(c,a.Pres,b.Pres))
        })
    case *PImplicitQualifiedImport:
        return scopedExactAstCase(c,x,b,func(a,b *PImplicitQualifiedImport)(bool,bool){
            return scopedExactAstFields(scopedExactAstStringCheck(a.Path,b.Path),scopedExactImportPresVector(c,a.Pres,b.Pres))
        })
    case *PUnqualifiedImport:
        return scopedExactAstCase(c,x,b,func(a,b *PUnqualifiedImport)(bool,bool){
            return scopedExactAstFields(scopedExactAstStringCheck(a.Path,b.Path),scopedExactImportPresVector(c,a.Pres,b.Pres))
        })
    case *PFriendPkgDecl:
        return scopedExactAstCase(c,x,b,func(a,b *PFriendPkgDecl)(bool,bool){
            return scopedExactAstFields(scopedExactAstStringCheck(a.Path,b.Path),c.node(a.Assertion,b.Assertion))
        })
    case *PStructType:
        return scopedExactAstCase(c,x,b,func(a,b *PStructType)(bool,bool){
            return scopedExactAstFields(scopedExactAstVector(c,a.Clauses.Values(),b.Clauses.Values()))
        })
    case *PFieldDecls:
        return scopedExactAstCase(c,x,b,func(a,b *PFieldDecls)(bool,bool){
            return scopedExactAstFields(scopedExactAstVector(c,a.Fields.Values(),b.Fields.Values()))
        })
    case *PFieldDecl:
        return scopedExactAstCase(c,x,b,func(a,b *PFieldDecl)(bool,bool){
            return scopedExactAstFields(c.node(a.Id,b.Id),c.node(a.Typ,b.Typ))
        })
    case *PEmbeddedDecl:
        return scopedExactAstCase(c,x,b,func(a,b *PEmbeddedDecl)(bool,bool){
            return scopedExactAstFields(c.node(a.Typ,b.Typ),c.node(a.Id,b.Id))
        })
    case *PExplicitGhostStructClause:
        return scopedExactAstCase(c,x,b,func(a,b *PExplicitGhostStructClause)(bool,bool){
            return scopedExactAstFields(c.node(a.Actual,b.Actual))
        })
    case *PExplicitGhostStructType:
        return scopedExactAstCase(c,x,b,func(a,b *PExplicitGhostStructType)(bool,bool){
            return scopedExactAstFields(c.node(a.Actual,b.Actual))
        })
    case *PEmbeddedName:
        return scopedExactAstCase(c,x,b,func(a,b *PEmbeddedName)(bool,bool){
            return scopedExactAstFields(c.node(a.Typ,b.Typ))
        })
    case *PEmbeddedPointer:
        return scopedExactAstCase(c,x,b,func(a,b *PEmbeddedPointer)(bool,bool){
            return scopedExactAstFields(c.node(a.Typ,b.Typ))
        })
    case *PMethodReceiveName:
        return scopedExactAstCase(c,x,b,func(a,b *PMethodReceiveName)(bool,bool){
            return scopedExactAstFields(c.node(a.Typ,b.Typ))
        })
    case *PMethodReceiveActualPointer:
        return scopedExactAstCase(c,x,b,func(a,b *PMethodReceiveActualPointer)(bool,bool){
            return scopedExactAstFields(c.node(a.Typ,b.Typ))
        })
    case *PMethodReceiveGhostPointer:
        return scopedExactAstCase(c,x,b,func(a,b *PMethodReceiveGhostPointer)(bool,bool){
            return scopedExactAstFields(c.node(a.Typ,b.Typ))
        })
    case *PFunctionType:
        return scopedExactAstCase(c,x,b,func(a,b *PFunctionType)(bool,bool){
            return scopedExactAstFields(scopedExactResultOutsVector(c,a.Args,b.Args),c.node(a.Result,b.Result))
        })
    case *PInterfaceType:
        return scopedExactAstCase(c,x,b,func(a,b *PInterfaceType)(bool,bool){
            return scopedExactAstFields(scopedExactInterfaceEmbeddedVector(c,a.Embedded,b.Embedded),scopedExactInterfaceMethodSpecsVector(c,a.MethSpecs,b.MethSpecs),scopedExactInterfacePredSpecsVector(c,a.PredSpecs,b.PredSpecs))
        })
    case *PInterfaceName:
        return scopedExactAstCase(c,x,b,func(a,b *PInterfaceName)(bool,bool){
            return scopedExactAstFields(c.node(a.Typ,b.Typ))
        })
    case *PMethodSig:
        return scopedExactAstCase(c,x,b,func(a,b *PMethodSig)(bool,bool){
            return scopedExactAstFields(scopedExactAstBool(a.IsGhost,b.IsGhost),c.node(a.Id,b.Id),scopedExactResultOutsVector(c,a.Args,b.Args),c.node(a.Result,b.Result),c.node(a.Spec,b.Spec))
        })
    case *PMPredicateSig:
        return scopedExactAstCase(c,x,b,func(a,b *PMPredicateSig)(bool,bool){
            return scopedExactAstFields(c.node(a.Id,b.Id),scopedExactResultOutsVector(c,a.Args,b.Args))
        })
    case *PNamedParameter:
        return scopedExactAstCase(c,x,b,func(a,b *PNamedParameter)(bool,bool){
            return scopedExactAstFields(c.node(a.Id,b.Id),c.node(a.Typ,b.Typ))
        })
    case *PUnnamedParameter:
        return scopedExactAstCase(c,x,b,func(a,b *PUnnamedParameter)(bool,bool){
            return scopedExactAstFields(c.node(a.Typ,b.Typ))
        })
    case *PExplicitGhostParameter:
        return scopedExactAstCase(c,x,b,func(a,b *PExplicitGhostParameter)(bool,bool){
            return scopedExactAstFields(c.node(a.Actual,b.Actual))
        })
    case *PNamedReceiver:
        return scopedExactAstCase(c,x,b,func(a,b *PNamedReceiver)(bool,bool){
            return scopedExactAstFields(scopedExactAstBool(a.Addressable,b.Addressable),c.node(a.Id,b.Id),c.node(a.Typ,b.Typ))
        })
    case *PUnnamedReceiver:
        return scopedExactAstCase(c,x,b,func(a,b *PUnnamedReceiver)(bool,bool){
            return scopedExactAstFields(c.node(a.Typ,b.Typ))
        })
    case *PResult:
        return scopedExactAstCase(c,x,b,func(a,b *PResult)(bool,bool){
            return scopedExactAstFields(scopedExactResultOutsVector(c,a.Outs,b.Outs))
        })
    case *PAdtType:
        return scopedExactAstCase(c,x,b,func(a,b *PAdtType)(bool,bool){
            return scopedExactAstFields(scopedExactAstVector(c,a.Clauses.Values(),b.Clauses.Values()))
        })
    case *PAdtClause:
        return scopedExactAstCase(c,x,b,func(a,b *PAdtClause)(bool,bool){
            return scopedExactAstFields(c.node(a.Id,b.Id),scopedExactAstVector(c,a.Args.Values(),b.Args.Values()))
        })
    case *PDomainType:
        return scopedExactAstCase(c,x,b,func(a,b *PDomainType)(bool,bool){
            return scopedExactAstFields(scopedExactDomainFunctionsVector(c,a.Funcs,b.Funcs),scopedExactDomainAxiomsVector(c,a.Axioms,b.Axioms))
        })
    case *PDomainFunction:
        return scopedExactAstCase(c,x,b,func(a,b *PDomainFunction)(bool,bool){
            return scopedExactAstFields(c.node(a.Id,b.Id),scopedExactResultOutsVector(c,a.Args,b.Args),c.node(a.Result,b.Result))
        })
    case *PDomainAxiom:
        return scopedExactAstCase(c,x,b,func(a,b *PDomainAxiom)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PPredType:
        return scopedExactAstCase(c,x,b,func(a,b *PPredType)(bool,bool){
            return scopedExactAstFields(scopedExactPredTypeArgsVector(c,a.Args,b.Args))
        })
    case *PFunctionDecl:
        return scopedExactAstCase(c,x,b,func(a,b *PFunctionDecl)(bool,bool){
            return scopedExactAstFields(c.node(a.Id,b.Id),scopedExactResultOutsVector(c,a.Args,b.Args),c.node(a.Result,b.Result),c.node(a.Spec,b.Spec),scopedExactAstBody(c,a.Body,b.Body))
        })
    case *PMethodDecl:
        return scopedExactAstCase(c,x,b,func(a,b *PMethodDecl)(bool,bool){
            return scopedExactAstFields(c.node(a.Id,b.Id),c.node(a.Receiver,b.Receiver),scopedExactResultOutsVector(c,a.Args,b.Args),c.node(a.Result,b.Result),c.node(a.Spec,b.Spec),scopedExactAstBody(c,a.Body,b.Body))
        })
    case *PClosureDecl:
        return scopedExactAstCase(c,x,b,func(a,b *PClosureDecl)(bool,bool){
            return scopedExactAstFields(scopedExactResultOutsVector(c,a.Args,b.Args),c.node(a.Result,b.Result),c.node(a.Spec,b.Spec),scopedExactAstBody(c,a.Body,b.Body))
        })
    case *PFunctionLit:
        return scopedExactAstCase(c,x,b,func(a,b *PFunctionLit)(bool,bool){
            return scopedExactAstFields(scopedExactSourceAstNodeOption(c,a.Id,b.Id),c.node(a.Decl,b.Decl))
        })
    case *PClosureSpecDecl:
        return scopedExactAstCase(c,x,b,func(a,b *PClosureSpecDecl)(bool,bool){
            return scopedExactAstFields(scopedExactAstBool(a.IsGhost,b.IsGhost),c.node(a.Id,b.Id),scopedExactResultOutsVector(c,a.Args,b.Args),c.node(a.Result,b.Result),c.node(a.Spec,b.Spec))
        })
    case *PClosureImplements:
        return scopedExactAstCase(c,x,b,func(a,b *PClosureImplements)(bool,bool){
            return scopedExactAstFields(c.node(a.Closure,b.Closure),c.node(a.Spec,b.Spec))
        })
    case *PClosureImplProof:
        return scopedExactAstCase(c,x,b,func(a,b *PClosureImplProof)(bool,bool){
            return scopedExactAstFields(c.node(a.Impl,b.Impl),c.node(a.Block,b.Block))
        })
    case *PFPredicateDecl:
        return scopedExactAstCase(c,x,b,func(a,b *PFPredicateDecl)(bool,bool){
            return scopedExactAstFields(c.node(a.Id,b.Id),scopedExactResultOutsVector(c,a.Args,b.Args),scopedExactSourceAstNodeOption(c,a.Body,b.Body))
        })
    case *PMPredicateDecl:
        return scopedExactAstCase(c,x,b,func(a,b *PMPredicateDecl)(bool,bool){
            return scopedExactAstFields(c.node(a.Id,b.Id),c.node(a.Receiver,b.Receiver),scopedExactResultOutsVector(c,a.Args,b.Args),scopedExactSourceAstNodeOption(c,a.Body,b.Body))
        })
    case *PExplicitGhostMember:
        return scopedExactAstCase(c,x,b,func(a,b *PExplicitGhostMember)(bool,bool){
            return scopedExactAstFields(c.node(a.Actual,b.Actual))
        })
    case *PExplicitGhostStatement:
        return scopedExactAstCase(c,x,b,func(a,b *PExplicitGhostStatement)(bool,bool){
            return scopedExactAstFields(c.node(a.Actual,b.Actual))
        })
    case *PImplementationProof:
        return scopedExactAstCase(c,x,b,func(a,b *PImplementationProof)(bool,bool){
            return scopedExactAstFields(c.node(a.SubT,b.SubT),c.node(a.SuperT,b.SuperT),scopedExactImplementationProofAliasesVector(c,a.Alias,b.Alias),scopedExactMethodImplementationProofsVector(c,a.MemberProofs,b.MemberProofs))
        })
    case *PMethodImplementationProof:
        return scopedExactAstCase(c,x,b,func(a,b *PMethodImplementationProof)(bool,bool){
            return scopedExactAstFields(scopedExactAstBool(a.IsPure,b.IsPure),c.node(a.Id,b.Id),c.node(a.Receiver,b.Receiver),scopedExactResultOutsVector(c,a.Args,b.Args),c.node(a.Result,b.Result),scopedExactAstBody(c,a.Body,b.Body))
        })
    case *PImplementationProofPredicateAlias:
        return scopedExactAstCase(c,x,b,func(a,b *PImplementationProofPredicateAlias)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PWildcardMeasure:
        return scopedExactAstCase(c,x,b,func(a,b *PWildcardMeasure)(bool,bool){
            return scopedExactAstFields(scopedExactSourceAstNodeOption(c,a.Cond,b.Cond))
        })
    case *PTupleTerminationMeasure:
        return scopedExactAstCase(c,x,b,func(a,b *PTupleTerminationMeasure)(bool,bool){
            return scopedExactAstFields(scopedExactMeasureTupleVector(c,a.Tuple,b.Tuple),scopedExactSourceAstNodeOption(c,a.Cond,b.Cond))
        })
    case *PRequires:
        return scopedExactAstCase(c,x,b,func(a,b *PRequires)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PPreserves:
        return scopedExactAstCase(c,x,b,func(a,b *PPreserves)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PEnsures:
        return scopedExactAstCase(c,x,b,func(a,b *PEnsures)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PFunctionSpec:
        return scopedExactAstCase(c,x,b,func(a,b *PFunctionSpec)(bool,bool){
            return scopedExactAstFields(scopedExactAstBool(a.IsPure,b.IsPure),scopedExactAstBool(a.IsTrusted,b.IsTrusted),scopedExactAstBool(a.IsOpaque,b.IsOpaque),scopedExactAstBool(a.IsAtomic,b.IsAtomic),scopedExactAstBool(a.OpensInvs,b.OpensInvs),scopedExactAstBool(a.MayBeUsedInInit,b.MayBeUsedInInit),scopedExactAstVector(c,a.Clauses.Values(),b.Clauses.Values()),scopedExactAstVector(c,a.TerminationMeasures.Values(),b.TerminationMeasures.Values()),scopedExactAstVector(c,a.BackendAnnotations.Values(),b.BackendAnnotations.Values()))
        })
    case *PBackendAnnotation:
        return scopedExactAstCase(c,x,b,func(a,b *PBackendAnnotation)(bool,bool){
            return scopedExactAstFields(scopedExactAstStringCheck(a.Key,b.Key),scopedExactAstStrings(a.Values.Values(),b.Values.Values()))
        })
    case *PBodyParameterInfo:
        return scopedExactAstCase(c,x,b,func(a,b *PBodyParameterInfo)(bool,bool){
            return scopedExactAstFields(scopedExactShareableParametersVector(c,a.ShareableParameters,b.ShareableParameters))
        })
    case *PLoopSpec:
        return scopedExactAstCase(c,x,b,func(a,b *PLoopSpec)(bool,bool){
            return scopedExactAstFields(scopedExactLoopInvariantsVector(c,a.Invariants,b.Invariants),scopedExactSourceAstNodeOption(c,a.TerminationMeasure,b.TerminationMeasure))
        })
    case *PBoundVariable:
        return scopedExactAstCase(c,x,b,func(a,b *PBoundVariable)(bool,bool){
            return scopedExactAstFields(c.node(a.Id,b.Id),c.node(a.Typ,b.Typ))
        })
    case *PTrigger:
        return scopedExactAstCase(c,x,b,func(a,b *PTrigger)(bool,bool){
            return scopedExactAstFields(scopedExactTriggerExpressionsVector(c,a.Exps,b.Exps))
        })
    case *PForall:
        return scopedExactAstCase(c,x,b,func(a,b *PForall)(bool,bool){
            return scopedExactAstFields(scopedExactBoundVariablesVector(c,a.Vars,b.Vars),scopedExactTriggerListVector(c,a.Triggers,b.Triggers),c.node(a.Body,b.Body))
        })
    case *PExists:
        return scopedExactAstCase(c,x,b,func(a,b *PExists)(bool,bool){
            return scopedExactAstFields(scopedExactBoundVariablesVector(c,a.Vars,b.Vars),scopedExactTriggerListVector(c,a.Triggers,b.Triggers),c.node(a.Body,b.Body))
        })
    case *PFPredBase:
        return scopedExactAstCase(c,x,b,func(a,b *PFPredBase)(bool,bool){
            return scopedExactAstFields(c.node(a.Id,b.Id))
        })
    case *PDottedBase:
        return scopedExactAstCase(c,x,b,func(a,b *PDottedBase)(bool,bool){
            return scopedExactAstFields(c.node(a.RecvWithId,b.RecvWithId))
        })
    case *PPredConstructor:
        return scopedExactAstCase(c,x,b,func(a,b *PPredConstructor)(bool,bool){
            return scopedExactAstFields(c.node(a.Id,b.Id),scopedExactPredArgsVector(c,a.Args,b.Args))
        })
    case *PForStmt:
        return scopedExactAstCase(c,x,b,func(a,b *PForStmt)(bool,bool){
            return scopedExactAstFields(scopedExactSourceAstNodeOption(c,a.Pre,b.Pre),c.node(a.Cond,b.Cond),scopedExactSourceAstNodeOption(c,a.Post,b.Post),c.node(a.Spec,b.Spec),c.node(a.Body,b.Body))
        })
    case *PAssForRange:
        return scopedExactAstCase(c,x,b,func(a,b *PAssForRange)(bool,bool){
            return scopedExactAstFields(c.node(a.Range,b.Range),scopedExactAstVector(c,a.Ass.Values(),b.Ass.Values()),c.node(a.Spec,b.Spec),c.node(a.Body,b.Body))
        })
    case *PShortForRange:
        return scopedExactAstCase(c,x,b,func(a,b *PShortForRange)(bool,bool){
            return scopedExactAstFields(c.node(a.Range,b.Range),scopedExactAstVector(c,a.Shorts.Values(),b.Shorts.Values()),scopedExactAstBools(a.Addressable.Values(),b.Addressable.Values()),c.node(a.Spec,b.Spec),c.node(a.Body,b.Body))
        })
    case *PRange:
        return scopedExactAstCase(c,x,b,func(a,b *PRange)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp),c.node(a.Enumerated,b.Enumerated))
        })
    case *PGoStmt:
        return scopedExactAstCase(c,x,b,func(a,b *PGoStmt)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PDeferStmt:
        return scopedExactAstCase(c,x,b,func(a,b *PDeferStmt)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PSelectStmt:
        return scopedExactAstCase(c,x,b,func(a,b *PSelectStmt)(bool,bool){
            return scopedExactAstFields(scopedExactSelectSendVector(c,a.Send,b.Send),scopedExactSelectRecvVector(c,a.Rec,b.Rec),scopedExactSelectAssRecvVector(c,a.ARec,b.ARec),scopedExactSelectShortRecvVector(c,a.SRec,b.SRec),scopedExactSelectDfltVector(c,a.Dflt,b.Dflt))
        })
    case *PSelectDflt:
        return scopedExactAstCase(c,x,b,func(a,b *PSelectDflt)(bool,bool){
            return scopedExactAstFields(c.node(a.Body,b.Body))
        })
    case *PSelectSend:
        return scopedExactAstCase(c,x,b,func(a,b *PSelectSend)(bool,bool){
            return scopedExactAstFields(c.node(a.Send,b.Send),c.node(a.Body,b.Body))
        })
    case *PSelectRecv:
        return scopedExactAstCase(c,x,b,func(a,b *PSelectRecv)(bool,bool){
            return scopedExactAstFields(c.node(a.Recv,b.Recv),c.node(a.Body,b.Body))
        })
    case *PSelectAssRecv:
        return scopedExactAstCase(c,x,b,func(a,b *PSelectAssRecv)(bool,bool){
            return scopedExactAstFields(c.node(a.Recv,b.Recv),scopedExactAstVector(c,a.Ass.Values(),b.Ass.Values()),c.node(a.Body,b.Body))
        })
    case *PSelectShortRecv:
        return scopedExactAstCase(c,x,b,func(a,b *PSelectShortRecv)(bool,bool){
            return scopedExactAstFields(c.node(a.Recv,b.Recv),scopedExactAstVector(c,a.Shorts.Values(),b.Shorts.Values()),c.node(a.Body,b.Body))
        })
    case *PBlankIdentifier:
        return scopedExactAstCase(c,x,b,func(a,b *PBlankIdentifier)(bool,bool){
            return true,true
        })
    case *PCritical:
        return scopedExactAstCase(c,x,b,func(a,b *PCritical)(bool,bool){
            return scopedExactAstFields(c.node(a.Expr,b.Expr),scopedExactStatementVector(c,a.Stmts,b.Stmts))
        })
    case *PSeq:
        return scopedExactAstCase(c,x,b,func(a,b *PSeq)(bool,bool){
            return scopedExactAstFields(scopedExactStatementVector(c,a.Stmts,b.Stmts))
        })
    case *POutline:
        return scopedExactAstCase(c,x,b,func(a,b *POutline)(bool,bool){
            return scopedExactAstFields(c.node(a.Body,b.Body),c.node(a.Spec,b.Spec))
        })
    case *PAssert:
        return scopedExactAstCase(c,x,b,func(a,b *PAssert)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PRefute:
        return scopedExactAstCase(c,x,b,func(a,b *PRefute)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PAssume:
        return scopedExactAstCase(c,x,b,func(a,b *PAssume)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PExhale:
        return scopedExactAstCase(c,x,b,func(a,b *PExhale)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PInhale:
        return scopedExactAstCase(c,x,b,func(a,b *PInhale)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PFold:
        return scopedExactAstCase(c,x,b,func(a,b *PFold)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PUnfold:
        return scopedExactAstCase(c,x,b,func(a,b *PUnfold)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PAssertByProof:
        return scopedExactAstCase(c,x,b,func(a,b *PAssertByProof)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp),c.node(a.Block,b.Block))
        })
    case *PAssertByContra:
        return scopedExactAstCase(c,x,b,func(a,b *PAssertByContra)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp),c.node(a.Block,b.Block))
        })
    case *POpenDupPkgInv:
        return scopedExactAstCase(c,x,b,func(a,b *POpenDupPkgInv)(bool,bool){
            return true,true
        })
    case *PPackageWand:
        return scopedExactAstCase(c,x,b,func(a,b *PPackageWand)(bool,bool){
            return scopedExactAstFields(c.node(a.Wand,b.Wand),scopedExactSourceAstNodeOption(c,a.ProofScript,b.ProofScript))
        })
    case *PApplyWand:
        return scopedExactAstCase(c,x,b,func(a,b *PApplyWand)(bool,bool){
            return scopedExactAstFields(c.node(a.Wand,b.Wand))
        })
    case *PAssignSuchThat:
        return scopedExactAstCase(c,x,b,func(a,b *PAssignSuchThat)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Typ,b.Typ),c.node(a.Cond,b.Cond))
        })
    case *PMagicWand:
        return scopedExactAstCase(c,x,b,func(a,b *PMagicWand)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PBitAnd:
        return scopedExactAstCase(c,x,b,func(a,b *PBitAnd)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PBitClear:
        return scopedExactAstCase(c,x,b,func(a,b *PBitClear)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PBitOr:
        return scopedExactAstCase(c,x,b,func(a,b *PBitOr)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PBitXor:
        return scopedExactAstCase(c,x,b,func(a,b *PBitXor)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PImplicitFullPerm:
        return scopedExactAstCase(c,x,b,func(a,b *PImplicitFullPerm)(bool,bool){
            return true,true
        })
    case *PIntersection:
        return scopedExactAstCase(c,x,b,func(a,b *PIntersection)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PIsComparable:
        return scopedExactAstCase(c,x,b,func(a,b *PIsComparable)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PLet:
        return scopedExactAstCase(c,x,b,func(a,b *PLet)(bool,bool){
            return scopedExactAstFields(c.node(a.Ass,b.Ass),c.node(a.Op,b.Op))
        })
    case *PLow:
        return scopedExactAstCase(c,x,b,func(a,b *PLow)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PLowContext:
        return scopedExactAstCase(c,x,b,func(a,b *PLowContext)(bool,bool){
            return true,true
        })
    case *PMake:
        return scopedExactAstCase(c,x,b,func(a,b *PMake)(bool,bool){
            return scopedExactAstFields(c.node(a.Typ,b.Typ),scopedExactMeasureTupleVector(c,a.Args,b.Args))
        })
    case *PMatchAdt:
        return scopedExactAstCase(c,x,b,func(a,b *PMatchAdt)(bool,bool){
            return scopedExactAstFields(c.node(a.Clause,b.Clause),scopedExactMatchPatternVector(c,a.Fields,b.Fields))
        })
    case *PMatchBindVar:
        return scopedExactAstCase(c,x,b,func(a,b *PMatchBindVar)(bool,bool){
            return scopedExactAstFields(c.node(a.Idn,b.Idn))
        })
    case *PMatchExp:
        return scopedExactAstCase(c,x,b,func(a,b *PMatchExp)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp),scopedExactMatchExpClausesVector(c,a.Clauses,b.Clauses))
        })
    case *PMatchExpCase:
        return scopedExactAstCase(c,x,b,func(a,b *PMatchExpCase)(bool,bool){
            return scopedExactAstFields(c.node(a.Pattern,b.Pattern),c.node(a.Exp,b.Exp))
        })
    case *PMatchExpDefault:
        return scopedExactAstCase(c,x,b,func(a,b *PMatchExpDefault)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PMatchStatement:
        return scopedExactAstCase(c,x,b,func(a,b *PMatchStatement)(bool,bool){
            return scopedExactAstFields(scopedExactAstBool(a.Strict,b.Strict),c.node(a.Exp,b.Exp),scopedExactMatchStmtClausesVector(c,a.Clauses,b.Clauses))
        })
    case *PMatchStmtCase:
        return scopedExactAstCase(c,x,b,func(a,b *PMatchStmtCase)(bool,bool){
            return scopedExactAstFields(scopedExactAstBool(a.Default,b.Default),c.node(a.Pattern,b.Pattern),scopedExactStatementVector(c,a.Stmt,b.Stmt))
        })
    case *PMatchValue:
        return scopedExactAstCase(c,x,b,func(a,b *PMatchValue)(bool,bool){
            return scopedExactAstFields(c.node(a.Lit,b.Lit))
        })
    case *PMatchWildcard:
        return scopedExactAstCase(c,x,b,func(a,b *PMatchWildcard)(bool,bool){
            return true,true
        })
    case *PMathMapConversion:
        return scopedExactAstCase(c,x,b,func(a,b *PMathMapConversion)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PMultisetConversion:
        return scopedExactAstCase(c,x,b,func(a,b *PMultisetConversion)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PNew:
        return scopedExactAstCase(c,x,b,func(a,b *PNew)(bool,bool){
            return scopedExactAstFields(c.node(a.Typ,b.Typ))
        })
    case *POptionGet:
        return scopedExactAstCase(c,x,b,func(a,b *POptionGet)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *POptionNone:
        return scopedExactAstCase(c,x,b,func(a,b *POptionNone)(bool,bool){
            return scopedExactAstFields(c.node(a.T,b.T))
        })
    case *POptionSome:
        return scopedExactAstCase(c,x,b,func(a,b *POptionSome)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PRangeSequence:
        return scopedExactAstCase(c,x,b,func(a,b *PRangeSequence)(bool,bool){
            return scopedExactAstFields(c.node(a.Low,b.Low),c.node(a.High,b.High))
        })
    case *PRel:
        return scopedExactAstCase(c,x,b,func(a,b *PRel)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp),c.node(a.Lit,b.Lit))
        })
    case *PSequenceAppend:
        return scopedExactAstCase(c,x,b,func(a,b *PSequenceAppend)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PSequenceConversion:
        return scopedExactAstCase(c,x,b,func(a,b *PSequenceConversion)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PSetConversion:
        return scopedExactAstCase(c,x,b,func(a,b *PSetConversion)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PSetMinus:
        return scopedExactAstCase(c,x,b,func(a,b *PSetMinus)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PShiftLeft:
        return scopedExactAstCase(c,x,b,func(a,b *PShiftLeft)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PShiftRight:
        return scopedExactAstCase(c,x,b,func(a,b *PShiftRight)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PSubset:
        return scopedExactAstCase(c,x,b,func(a,b *PSubset)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PTypeExpr:
        return scopedExactAstCase(c,x,b,func(a,b *PTypeExpr)(bool,bool){
            return scopedExactAstFields(c.node(a.Typ,b.Typ))
        })
    case *PTypeOf:
        return scopedExactAstCase(c,x,b,func(a,b *PTypeOf)(bool,bool){
            return scopedExactAstFields(c.node(a.Exp,b.Exp))
        })
    case *PUnion:
        return scopedExactAstCase(c,x,b,func(a,b *PUnion)(bool,bool){
            return scopedExactAstFields(c.node(a.Left,b.Left),c.node(a.Right,b.Right))
        })
    case *PUnpackSlice:
        return scopedExactAstCase(c,x,b,func(a,b *PUnpackSlice)(bool,bool){
            return scopedExactAstFields(c.node(a.Elem,b.Elem))
        })
    case *PWildcardPerm:
        return scopedExactAstCase(c,x,b,func(a,b *PWildcardPerm)(bool,bool){
            return true,true
        })
    default:return false,false,false
    }
}
