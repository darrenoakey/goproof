// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// ExprTyping.scala literal/iota/asserting; GhostExprTyping.scala old,
// before, conditional, implication, wand; GhostMiscTyping.scala assignableToSpec.
package implementation

import (
    "fmt"
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

type scopedExprSafety struct {
    owner *scopedLocalTypingOwner
    config Config
    parent scopedNodeRelation
    enclosingExpr *sourcebase.ScopedCachedAttribute[ast.PNode,sourcebase.Option[ast.PExpression]]
    strings *sourcebase.ScopedCachedAttribute[ast.PExpression,ast.SourceAstOption[util.GoString]]
    outline *sourcebase.ScopedCachedAttribute[ast.PNode,sourcebase.Option[*ast.POutline]]
    pureMember *sourcebase.ScopedCachedAttribute[ast.PNode,bool]
    critical *sourcebase.ScopedCachedAttribute[ast.PNode,bool]
    functionOrMethod *sourcebase.ScopedCachedAttribute[ast.PNode,sourcebase.Option[ast.PFunctionOrMethodDecl]]
    constant *sourcebase.ScopedCachedAttribute[ast.PNode,ast.SourceAstOption[*ast.PConstSpec]]
}

func newScopedExprSafety(o *scopedLocalTypingOwner,d *sourcebase.Decorators[ast.PNode],parent scopedNodeRelation,cfg Config) *scopedExprSafety {
    return &scopedExprSafety{
        owner:o,parent:parent,config:cfg,strings:o.additionalConstants.strings,
        pureMember:sourcebase.ScopedDown("isEnclosingPureMember",d,nodeReceiver[ast.PNode],func(_ *sourcebase.AttributeScope,_ ast.PNode) bool { return false },
            func(_ *sourcebase.AttributeScope,n ast.PNode) (bool,bool) {
                switch x:=n.(type) {
                case ast.PCodeRootWithSpec: return x.GetSpec().IsPure,true
                case *ast.PMethodImplementationProof: return x.IsPure(),true
                default: return false,false
                }
            }),
        critical:sourcebase.ScopedDown("isEnclosingCritical",d,nodeReceiver[ast.PNode],func(_ *sourcebase.AttributeScope,_ ast.PNode) bool { return false },
            func(_ *sourcebase.AttributeScope,n ast.PNode) (bool,bool) { _,ok:=n.(*ast.PCritical); return ok,ok }),
        functionOrMethod:sourcebase.ScopedDownOpt(d,nodeReceiver[ast.PNode],func(_ *sourcebase.AttributeScope,n ast.PNode) (ast.PFunctionOrMethodDecl,bool) {
            p,ok:=n.(ast.PFunctionOrMethodDecl); return p,ok
        }),
        enclosingExpr:sourcebase.ScopedDownOpt(d,nodeReceiver[ast.PNode],func(_ *sourcebase.AttributeScope,n ast.PNode) (ast.PExpression,bool) {
            e,ok:=n.(ast.PExpression); return e,ok
        }),
        outline:sourcebase.ScopedDownOpt(d,nodeReceiver[ast.PNode],func(_ *sourcebase.AttributeScope,n ast.PNode) (*ast.POutline,bool) {
            p,ok:=n.(*ast.POutline); return p,ok
        }),
    }
}

func (o *scopedLocalTypingOwner) AssignableToSpecIn(s *sourcebase.AttributeScope,e ast.PExpression) []sourcebase.Message {
    mayInit:=o.mayInit.MayInitIn(s,e)
    out:=o.typeSafety.isExpr.OutIn(s,e)
    out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(e,o.assignability.SourceAssignableResultIn(s,o.ExprTypeIn(s,e),st.AssertionT,mayInit)).values())
    return scopedAppendMessages(out,o.IsWeaklyPureExprIn(s,e))
}

// The bool reports source ownership, not validity. Unsupported arms still
// require their literal producer, injected at the one outer safety cache.
func (t *scopedExprSafety) localIn(s *sourcebase.AttributeScope,n ast.PExpression) ([]sourcebase.Message,bool) {
    o:=t.owner
    isExpr:=func(e ast.PExpression) []sourcebase.Message { return o.typeSafety.isExpr.OutIn(s,e) }
    pure:=func(e ast.PExpression) []sourcebase.Message { return o.IsPureExprIn(s,e) }
    switch x:=n.(type) {
    case *ast.PBoolLit,*ast.PNilLit,*ast.PStringLit:
        return sourcebase.NoMessages(),true
    case *ast.PIntLit:
        return o.intWithinBoundsIn(s,x,o.expressions.numericIn(s,x)),true
    case *ast.PReceive:
        out:=isExpr(x.Operand)
        ty:=o.ExprTypeIn(s,x.Operand)
        if ch,ok:=ty.(*st.ChannelT);ok{
            mod:=ch.Mod()
            if mod==st.Bi||mod==st.Recv{return out,true}
        }
        return scopedAppendMessages(out,sourceGhostError(x.Operand,fmt.Sprintf("expected receive-permitting channel but got %v",ty),true).values()),true
    case *ast.PReference:
        out:=isExpr(x.Operand)
        return scopedAppendMessages(out,sourceAssignmentPropertyMessages(x.Operand,o.addressability.sourceEffAddressableResultIn(s,x.Operand)).values()),true
    case *ast.PNegation:
        mayInit:=o.mayInit.MayInitIn(s,x)
        out:=isExpr(x.Operand)
        return scopedAppendMessages(out,sourceAssignmentPropertyMessages(x.Operand,o.assignability.SourceAssignableResultIn(s,o.ExprTypeIn(s,x.Operand),st.BooleanT,mayInit)).values()),true
    case *ast.PBitNegation:
        mayInit:=o.mayInit.MayInitIn(s,x)
        operandType:=o.ExprTypeIn(s,x.Operand)
        bad:=false
        if !o.isUntypedIntegerConstIn(s,x.Operand){
            expected:=st.NewIntT(util.UnboundedInteger)
            bad=scopedHasIntegerKind(operandType,expected.Kind())
        }
        unbounded:=sourceGhostError(x,"bitwise operations are not defined for the `integer` type",bad).values()
        out:=scopedAppendMessages(isExpr(x.Operand),sourceAssignmentPropertyMessages(x.Operand,o.assignability.SourceAssignableResultIn(s,operandType,o.expressions.untypedIntConst,mayInit)).values())
        return scopedAppendMessages(out,unbounded),true
    case ast.PBinaryExp:
        return t.binaryIn(s,x),true
    case *ast.PIota:
        return sourceGhostError(x,"cannot use iota outside of constant declaration",t.constant.ApplyIn(s,x).IsEmpty()).values(),true
    case *ast.PFloatLit:
        return sourceGhostError(x,"floating point literals are not yet supported.",true).values(),true
    case *ast.PFunctionLit:
        return t.functionLitIn(s,x),true
    case *ast.PCompositeLit:
        return t.compositeLiteralIn(s,x),true
    case *ast.PCompositeLitOrPredConstructor:
        return sourceGhostError(x,"internal error: unresolved composite-literal/predicate-constructor ambiguity at "+x.String(),true).values(),true
    case *ast.POld:
        return scopedAppendMessages(isExpr(x.Operand),pure(x.Operand)),true
    case *ast.PLabeledOld:
        out:=scopedAppendMessages(isExpr(x.Operand),pure(x.Operand))
        switch o.LabelIn(s,x.Label).(type) {
        case *st.Label,*st.WandLhsLabel:
            return out,true
        default:
            return scopedAppendMessages(out,sourceGhostError(x.Label,x.Label.String()+" is not a label in scope",true).values()),true
        }
    case *ast.PBefore:
        // Gobra deliberately checks the before expression itself here.
        out:=scopedAppendMessages(isExpr(x),pure(x))
        return scopedAppendMessages(out,sourceGhostError(x,"before expressions can only be used inside outline statements.",!t.outline.ApplyIn(s,x).Defined).values()),true
    case *ast.PConditional:
        mayInit:=o.mayInit.MayInitIn(s,x)
        out:=scopedAppendMessages(isExpr(x.Cond),isExpr(x.Thn))
        out=scopedAppendMessages(out,isExpr(x.Els))
        out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(x,o.assignability.SourceAssignableResultIn(s,o.ExprTypeIn(s,x.Cond),st.BooleanT,mayInit)).values())
        l,r:=o.ExprTypeIn(s,x.Thn),o.ExprTypeIn(s,x.Els)
        out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(x,o.identity.sourceMergeableResultIn(s,l,r)).values())
        out=scopedAppendMessages(out,pure(x.Cond))
        out=scopedAppendMessages(out,o.IsWeaklyPureExprIn(s,x.Thn))
        return scopedAppendMessages(out,o.IsWeaklyPureExprIn(s,x.Els)),true
    case *ast.PImplication:
        mayInit:=o.mayInit.MayInitIn(s,x)
        out:=scopedAppendMessages(isExpr(x.Left),isExpr(x.Right))
        out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(x,o.assignability.SourceAssignableResultIn(s,o.ExprTypeIn(s,x.Left),st.BooleanT,mayInit)).values())
        return scopedAppendMessages(out,o.AssignableToSpecIn(s,x.Right)),true
    case *ast.PForall:
        return t.quantifierIn(s,x,x.Body,x.Triggers,false),true
    case *ast.PExists:
        return t.quantifierIn(s,x,x.Body,x.Triggers,true),true
    case *ast.PLow:
        return scopedAppendMessages(isExpr(x.Exp),t.relationalPositionIn(s,x)),true
    case *ast.PLowContext:
        return t.relationalPositionIn(s,x),true
    case *ast.PRel:
        return t.relIn(s,x),true
    case *ast.PMagicWand:
        out:=scopedAppendMessages(isExpr(x.Left),isExpr(x.Right))
        out=scopedAppendMessages(out,o.AssignableToSpecIn(s,x.Left))
        return scopedAppendMessages(out,o.AssignableToSpecIn(s,x.Right)),true
    case *ast.PLength:
        out:=isExpr(x.Exp)
        return scopedAppendMessages(out,t.lengthSafetyIn(s,x.Exp)),true
    case *ast.PCapacity:
        out:=isExpr(x.Exp)
        return scopedAppendMessages(out,t.capacitySafetyIn(s,x.Exp)),true
    case *ast.PMake:
        return t.makeIn(s,x),true
    case *ast.PBlankIdentifier:
        return t.blankIn(x),true
    case *ast.PPredConstructor:
        return t.predConstructorIn(s,x),true
    case *ast.PUnfolding:
        return t.unfoldingIn(s,x),true
    case *ast.PNew:
        return sourcebase.NoMessages(),true
    case *ast.PUnpackSlice:
        typ:=o.underlying.UnderlyingTypeIn(s,o.ExprTypeIn(s,x.Elem))
        if _,slice:=typ.(*st.SliceT);slice{return sourceGhostEmptyMessages().values(),true}
        return sourceGhostError(x,"Tried to unpack value of type "+typ.String()+", which is not a slice type",true).values(),true
    case *ast.PIndexedExp:
        mayInit:=o.mayInit.MayInitIn(s,x)
        out:=scopedAppendMessages(isExpr(x.Base),isExpr(x.Index))
        return scopedAppendMessages(out,t.indexIn(s,x,mayInit)),true
    case *ast.PSliceExp:
        out:=isExpr(x.Base)
        for _,bound:=range []ast.SourceAstOption[ast.PExpression]{x.Low,x.High,x.Cap} {
            if bound.IsDefined() { out=scopedAppendMessages(out,isExpr(bound.Get())) }
        }
        return scopedAppendMessages(out,t.sliceIn(s,x)),true
    case *ast.PTypeAssertion:
        return t.typeAssertionIn(s,x),true
    case *ast.PInvoke:
        return t.invokeIn(s,x),true
    case *ast.PClosureImplements:
        return scopedAppendMessages(pure(x.Closure),t.closureMatchesIn(s,x.Closure,x.Spec)),true
    case *ast.PGhostCollectionUpdate:
        return t.collectionUpdateIn(s,x),true
    case *ast.PAccess:
        return t.accessIn(s,x),true
    case *ast.PPredicateAccess:
        return t.predicateAccessIn(s,x),true
    case *ast.PLet:
        return t.letIn(s,x),true
    case *ast.PMatchExp:
        return t.matchIn(s,x),true
    case *ast.PAsserting:
        out:=scopedAppendMessages(o.AssignableToSpecIn(s,x.Ass),isExpr(x.Op))
        return scopedAppendMessages(out,pure(x.Op)),true
    case ast.PExpressionAndType:
        return o.ambiguitySafety.wellDef.OutIn(s,x),true
    default:
        return t.ghostCollectionIn(s,n)
    }
}
