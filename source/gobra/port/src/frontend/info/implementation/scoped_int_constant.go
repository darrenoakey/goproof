// Source-only candidate: pinned ConstantEvaluation.scala integer attribution.
package implementation

import (
    "math/big"

    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

type scopedConstantContext interface {
    intConstantEvaluationSourceIn(*sourcebase.AttributeScope,ast.PExpression) ast.SourceAstOption[*big.Int]
}

type scopedIntConstant struct {
    memo *sourcebase.ScopedCachedAttribute[ast.PExpression,ast.SourceAstOption[*big.Int]]
    block *sourcebase.ScopedCachedAttribute[ast.PNode,ast.SourceAstOption[*ast.PConstDecl]]
    clause *sourcebase.ScopedCachedAttribute[ast.PNode,ast.SourceAstOption[*ast.PConstSpec]]
}

func newScopedIntConstant(d *sourcebase.Decorators[ast.PNode],
    resolve func(*sourcebase.AttributeScope,ast.PExpressionOrType) ast.SourceAstOption[ap.Pattern],
    underlying func(*sourcebase.AttributeScope,ast.PType) ast.SourceAstOption[ast.PType],
    exprType sourcebase.ScopedEval[ast.PExpression,st.Type],
    asExpr func(*sourcebase.AttributeScope,ast.PExpressionOrType) ast.SourceAstOption[ast.PExpression],
    entity sourcebase.ScopedEval[ast.PIdnNode,st.Entity],
) *scopedIntConstant {
    a := &scopedIntConstant{}
    node := nodeReceiver[ast.PNode]
    // Original enclosingPConstBlock and enclosingPConstDecl are separate
    // lazy down attributes, each shared by their actual owner consumers.
    // The local Some is retained through inherited parent results.
    a.block=sourcebase.ScopedDown("down",d,node,
        func(*sourcebase.AttributeScope,ast.PNode)ast.SourceAstOption[*ast.PConstDecl]{return ast.NewSourceAstNone[*ast.PConstDecl]()},
        func(_ *sourcebase.AttributeScope,x ast.PNode)(ast.SourceAstOption[*ast.PConstDecl],bool){
            if n,ok:=x.(*ast.PConstDecl);ok{return ast.NewSourceAstSome(n),true}
            return ast.SourceAstOption[*ast.PConstDecl]{},false
        })
    a.clause=sourcebase.ScopedDown("down",d,node,
        func(*sourcebase.AttributeScope,ast.PNode)ast.SourceAstOption[*ast.PConstSpec]{return ast.NewSourceAstNone[*ast.PConstSpec]()},
        func(_ *sourcebase.AttributeScope,x ast.PNode)(ast.SourceAstOption[*ast.PConstSpec],bool){
            if n,ok:=x.(*ast.PConstSpec);ok{return ast.NewSourceAstSome(n),true}
            return ast.SourceAstOption[*ast.PConstSpec]{},false
        })
    some := func(x *big.Int) ast.SourceAstOption[*big.Int] {
        if x==nil{panic(scopedReceiverCollectionUnavailable{stage:"actual integer constant value"})}
        return ast.NewSourceAstSome(x)
    }
    none := ast.NewSourceAstNone[*big.Int]()
    reference := func(s *sourcebase.AttributeScope,id ast.PIdnNode) ast.SourceAstOption[*big.Int] {
        if c,ok := entity(s,id).(*st.SingleConstant); ok {
            return c.Context().(scopedConstantContext).intConstantEvaluationSourceIn(s,c.Exp)
        }
        return none
    }
    a.memo = &sourcebase.ScopedCachedAttribute[ast.PExpression,ast.SourceAstOption[*big.Int]]{
        Name:"intConstantEval",Node:nodeReceiver[ast.PExpression],
        Compute:func(s *sourcebase.AttributeScope,x ast.PExpression) ast.SourceAstOption[*big.Int] {
            switch n := x.(type) {
            case *ast.PIntLit:
                return some(n.Lit)
            case *ast.PInvoke:
                p:=resolve(s,n)
                if !p.IsEmpty(){
                    if c,ok:=p.Get().(*ap.Conversion);ok{
                        u:=underlying(s,c.Typ)
                        if !u.IsEmpty(){if _,integer:=u.Get().(ast.PIntegerType);integer{return a.memo.ApplyIn(s,c.Arg)}}
                    }
                }
            case *ast.PBitNegation:
                operand:=n.Operand
                if t,ok:=exprType(s,operand).(*st.IntT);ok{
                    kind:=t.Kind()
                    v:=a.memo.ApplyIn(s,operand)
                    if v.IsEmpty(){return none}
                    value:=v.Get()
                    if kind==util.UnboundedInteger{return some(new(big.Int).Not(value))}
                    switch k:=kind.(type){
                    case util.Signed:return some(new(big.Int).Not(value))
                    case util.Unsigned:
                        inv:=new(big.Int).Not(value)
                        return some(inv.Mod(inv,new(big.Int).Add(k.Upper(),big.NewInt(1))))
                    default:util.Violation("integer negation: unknown integer kind")
                    }
                }
            case ast.PBinaryExp:
                lo:=asExpr(s,n.GetLeft());if lo.IsEmpty(){return none}
                l:=lo.Get()
                ro:=asExpr(s,n.GetRight());if ro.IsEmpty(){return none}
                r:=ro.Get()
                f:=scopedIntBinary(s,n,l,exprType)
                if f==nil{return none}
                lv:=a.memo.ApplyIn(s,l);if lv.IsEmpty(){return none}
                lhs:=lv.Get()
                rv:=a.memo.ApplyIn(s,r);if rv.IsEmpty(){return none}
                // Inner aux's Some is distinct from the outer
                // for-yield's Option.map(identity) successful Some.
                inner:=some(f(lhs,rv.Get()))
                return some(inner.Get())
            case *ast.PNamedOperand:
                return reference(s,n.Id)
            case *ast.PDot:
                return reference(s,n.Id)
            case *ast.PIota:
                result:=none
                b:=a.block.ApplyIn(s,n)
                if !b.IsEmpty(){
                    block:=b.Get()
                    c:=a.clause.ApplyIn(s,n)
                    if !c.IsEmpty(){
                        clause:=c.Get()
                        specs:=block.Specs
                        index:=-1
                        for i:=0;i<specs.Len();i++{
                            if specs.At(i)==clause{index=i;break}
                        }
                        result=some(big.NewInt(int64(index)))
                    }
                }
                if result.IsEmpty(){util.Violation("iota expression could not be found in a constant declaration")}
                return result
            }
            return none
        },
    }
    return a
}

func(a *scopedIntConstant)intConstantEvaluationSourceIn(s *sourcebase.AttributeScope,x ast.PExpression)ast.SourceAstOption[*big.Int]{
    return a.memo.ApplyIn(s,x)
}
func (a *scopedIntConstant) IntConstantEvaluationIn(s *sourcebase.AttributeScope,x ast.PExpression) (*big.Int,bool) {
    r:=a.intConstantEvaluationSourceIn(s,x)
    if r.IsEmpty(){return nil,false}
    // Existing native numeric projection protects the cached value.
    return new(big.Int).Set(r.Get()),true
}

type scopedIntOperator func(*big.Int,*big.Int) *big.Int

func scopedIntBinary(s *sourcebase.AttributeScope,op ast.PBinaryExp,l ast.PExpression,
    exprType sourcebase.ScopedEval[ast.PExpression,st.Type],
) scopedIntOperator {
    switch op.(type) {
    case *ast.PAdd: return new(big.Int).Add
    case *ast.PSub: return new(big.Int).Sub
    case *ast.PMul: return new(big.Int).Mul
    case *ast.PMod: return new(big.Int).Rem
    case *ast.PDiv: return new(big.Int).Quo
    case *ast.PBitAnd: return new(big.Int).And
    case *ast.PBitOr: return new(big.Int).Or
    case *ast.PBitXor: return new(big.Int).Xor
    case *ast.PBitClear: return new(big.Int).AndNot
    case *ast.PShiftLeft: return func(a,b *big.Int) *big.Int { return scopedSignedShift(a,b,true) }
    case *ast.PShiftRight:
        if x,ok := exprType(s,l).(*st.IntT); ok {
            switch x.Kind().(type) {
            case util.Unsigned:
                return func(a,b *big.Int) *big.Int {
                    util.ViolationCondition(a.Cmp(big.NewInt(1<<63-1))<=0,
                        func() string { return "left-hand operand bigger than expected" })
                    shift := scopedScalaShiftCount(b)
                    // Long conversion retains the low 64 bits; Java masks its shift.
                    low := new(big.Int).Mod(a,new(big.Int).Lsh(big.NewInt(1),64)).Uint64()
                    bits := low >> (uint32(shift)&63)
                    return big.NewInt(int64(bits))
                }
            case util.Signed:
                return func(a,b *big.Int) *big.Int { return scopedSignedShift(a,b,false) }
            default:
                if x.Kind()==util.UnboundedInteger {
                    return func(a,b *big.Int) *big.Int { return scopedSignedShift(a,b,false) }
                }
                util.Violation("integer shift: unknown integer kind")
            }
        }
    }
    return nil
}

func scopedScalaShiftCount(b *big.Int) int32 {
    util.ViolationCondition(b.Cmp(big.NewInt(1<<31-1))<=0,
        func() string { return "right-hand operand bigger than expected" })
    // BigInt.toInt truncates to the low 32 bits, including negative values.
    return int32(new(big.Int).Mod(b,new(big.Int).Lsh(big.NewInt(1),32)).Uint64())
}

func scopedSignedShift(a,b *big.Int,left bool) *big.Int {
    n := int64(scopedScalaShiftCount(b))
    if n<0 { n,left = -n,!left }
    if left { return new(big.Int).Lsh(a,uint(n)) }
    return new(big.Int).Rsh(a,uint(n))
}
