// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Desugar.scala:286-309,1840-1893; Gobra
// baa53cceb32035d0edf36bad9f132a92a16d8d06.
package desugar

import (
    "strings"
    "math/big"
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    "gobra-direct/frontend/info"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation"
    "gobra-direct/frontend/info/implementation/resolution"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/theory"
    "gobra-direct/util"
)

// Private lowering operation state. It belongs to the future synchronous
// ScopedRequestDesugar operation, not a shared TypeInfo or a cached job.
// No constructor sets this yet: all unconverted lowering paths must be
// replaced before an actual scoped caller can populate it.
type scopedLoweringAttribution struct {
    scope *sourcebase.AttributeScope
    generation *info.ScopedTypeInfoGenerationID
}

type scopedLoweringAttributionUnavailable struct{ stage string }
func (e scopedLoweringAttributionUnavailable) Error() string {
    return "scoped lowering source owner unavailable: "+e.stage
}

// Each original TypeInfo operand identifies the actual declaration owner,
// which may be a dependent package. Require the selected construction
// generation and the request's original token. Never substitute d.info,
// allocate a new scope, or fall back to a legacy owner in scoped mode.
func (a *scopedLoweringAttribution) owner(ti info.ExternalTypeInfo) *implementation.TypeInfoImpl {
    if a.scope==nil||a.generation==nil {
        panic(scopedLoweringAttributionUnavailable{stage:"request scope/generation"})
    }
    owner,ok:=ti.(*implementation.TypeInfoImpl)
    if !ok||!owner.ScopedTypeInfoReadyFor(a.generation,nil) {
        panic(scopedLoweringAttributionUnavailable{stage:"actual queried TypeInfo generation"})
    }
    return owner
}

func (d *desugarer) resolveLoweringPattern(ti info.TypeInfo,n ast.PExpressionOrType) (ap.Pattern,bool) {
    // Ordinary Desugar continues its existing direct call. A nonnil scoped
    // state is a distinct mode, whose unavailable owner is a hard failure,
    // not a source None or a reason to retry the ordinary query.
    if a:=d.scopedAttribution;a!=nil {
        return a.owner(ti).ScopedResolveIn(a.scope,n)
    }
    return ti.Resolve(n)
}

// The expression attribute, expression-or-type discriminator and
// addressability are distinct original queries. The existing source
// caller determines their order and whether each one is evaluated.
func (d *desugarer) loweringExprType(ti info.TypeInfo,n ast.PExpression) st.Type {
    if a:=d.scopedAttribution;a!=nil {
        return a.owner(ti).ExprTypeIn(a.scope,n)
    }
    return ti.TypOfExpr(n)
}

func (d *desugarer) loweringExprOrType(ti info.TypeInfo,n ast.PExpressionOrType) st.Type {
    if a:=d.scopedAttribution;a!=nil {
        return a.owner(ti).ScopedTypOfExprOrTypeIn(a.scope,n)
    }
    return ti.TypOfExprOrType(n)
}

func (d *desugarer) loweringAddressability(ti info.TypeInfo,n ast.PExpression) theory.Addressability {
    if a:=d.scopedAttribution;a!=nil {
        return a.owner(ti).ScopedAddressabilityIn(a.scope,n)
    }
    return ti.Addressability(n)
}

// Scala p.args.map(info.typ) and the native mapSlice both invoke the
// callback only for actual elements. Ordinary mode retains the original
// method value; scoped mode captures the same owner operand, but does not
// force a generation query until the actual map element is visited.
func (d *desugarer) loweringExprTypeFunction(ti info.TypeInfo) func(ast.PExpression) st.Type {
    if a:=d.scopedAttribution;a!=nil {
        return func(n ast.PExpression) st.Type {
            return a.owner(ti).ExprTypeIn(a.scope,n)
        }
    }
    return ti.TypOfExpr
}

// Type query for the builtin method-expression source arm. The concrete
// operand remains the actual TypeInfo, not a substituted package owner.
func (d *desugarer) loweringSymbType(ti info.ExternalTypeInfo,n ast.PType) st.Type {
    if a:=d.scopedAttribution;a!=nil {
        return a.owner(ti).SymbTypeIn(a.scope,n)
    }
    return ti.SymbType(n)
}

func (d *desugarer) loweringBuiltinType(ti info.TypeInfo,tag st.BuiltInMemberTag) *st.AbstractType {
    if a:=d.scopedAttribution;a!=nil {
        return a.owner(ti).ScopedTypOfBuiltInMemberTagIn(a.scope,tag)
    }
    return ti.TypOfBuiltInMemberTag(tag)
}

// Source isDefinedAt and apply are two independent calls on the same
// actual PF. Ordinary TypeInfoImpl's native concrete builtInMemberPartialTyping
// supplies Apply (and checks its own pattern). The scoped PF has the actual
// explicit-token ApplyIn. Do not call Lift, re-create the abstract type or
// repeat the initial guard in the second helper.
// Desugar.scala2198–2208,4994–5005: original guard, Violation, apply
// are distinct demands of the same PF and the same retained argument
// Vector. A typed result retains the actual source body argument owner.
func(d *desugarer)loweringSourceBuiltinApply(a *st.AbstractType,args st.ScopedSourceFrontendTypeVector,tag func()st.BuiltInMemberTag)*st.FunctionT{
    s:=d.scopedAttribution
    if s==nil{panic(scopedLoweringAttributionUnavailable{stage:"actual builtin apply scope"})}
    util.ViolationCondition(implementation.ScopedBuiltinAbstractDefinedVectorIn(s.scope,a,args),func()string{
        return "cannot type built-in member "+builtinTagProductName(tag())+" as it is not defined for arguments "+builtinTypeVectorString(args.ScopedSourceValues())
    })
    f,ok:=implementation.ScopedBuiltinAbstractApplyVectorIn(s.scope,a,args)
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:"builtin apply MatchError rendering"})}
    return f
}
func (d *desugarer) loweringBuiltinDefined(a *st.AbstractType,args []st.Type) bool {
    if s:=d.scopedAttribution;s!=nil {
        return implementation.ScopedBuiltinAbstractDefinedIn(s.scope,a,args)
    }
    return a.Typing().IsDefinedAt(args)
}
func (d *desugarer) loweringBuiltinApply(a *st.AbstractType,args []st.Type) *st.FunctionT {
    if s:=d.scopedAttribution;s!=nil {
        f,ok:=implementation.ScopedBuiltinAbstractApplyIn(s.scope,a,args)
        if !ok {panic(scopedLoweringAttributionUnavailable{stage:"builtin apply MatchError rendering"})}
        return f
    }
    typing,ok:=a.Typing().(interface{ Apply([]st.Type) *st.FunctionT })
    if !ok {panic(scopedLoweringAttributionUnavailable{stage:"ordinary builtin partial-function apply"})}
    return typing.Apply(args)
}

// Scala interpolation uses the case-object product name, not identifier
// or debug name. InvariantFunctionTag is the one admitted non-type tag
// whose debug name differs from its case-object name.
func builtinTagProductName(t st.BuiltInMemberTag) string {
    switch t {
    case st.InvariantFunctionTag:
        return "InvariantFunctionTag"
    case st.CloseFunctionTag,st.AppendFunctionTag,st.CopyFunctionTag,st.PredTrueFPredTag,
        st.BufferSizeMethodTag,st.SendGivenPermMethodTag,st.SendGotPermMethodTag,
        st.RecvGivenPermMethodTag,st.RecvGotPermMethodTag,st.InitChannelMethodTag,
        st.CreateDebtChannelMethodTag,st.RedeemChannelMethodTag,st.IsChannelMPredTag,
        st.SendChannelMPredTag,st.RecvChannelMPredTag,st.ClosedMPredTag,
        st.ClosureDebtMPredTag,st.TokenMPredTag:
        return t.Name()
    default:
        panic(scopedLoweringAttributionUnavailable{stage:"builtin tag product rendering"})
    }
}

// Each actual source sealed Type carrier supplies its String body; the
// marker interface does not expose it. Invoke the actual method directly,
// not fmt.Sprint's panic-swallowing formatter or a Go struct rendering.
func builtinTypeVectorString(args []st.Type) string {
    parts:=make([]string,len(args))
    for i,t:=range args {
        if t==nil {parts[i]="null"} else {parts[i]=t.(interface{String() string}).String()}
    }
    return "Vector("+strings.Join(parts,", ")+")"
}

// Declared symbolic type is its own original canonical attribute, not
// symbType(decl.rhs). Preserve the source declaration occurrence and owner.
func (d *desugarer) loweringDeclaredSymbType(ti info.ExternalTypeInfo,n ast.PTypeDecl) *st.DeclaredT {
    if a:=d.scopedAttribution;a!=nil {
        return a.owner(ti).DeclaredSymbTypeIn(a.scope,n)
    }
    return ti.DeclaredSymbType(n)
}

// Struct is an ExternalTypeInfo query, and field lowering uses the actual
// member's declaring context. Retain source Option independently from
// symbType; the caller evaluates its field pair before reading struct.get.
func (d *desugarer) loweringStruct(ti info.ExternalTypeInfo,n ast.PNode) (*st.StructT,bool) {
    if a:=d.scopedAttribution;a!=nil {
        return a.owner(ti).ScopedStructIn(a.scope,n)
    }
    return ti.Struct(n)
}

// TypeInfo and ExternalTypeInfo share these source overloads. The
// caller retains the actual symbol/declaration context operand, including
// the original contextInfo conversion when the symbol supplies its
// narrower base.ExternalTypeInfo. Do not derive an owner from d.info.
func (d *desugarer) loweringIdType(ti info.ExternalTypeInfo,n ast.PIdnNode) st.Type {
    if a:=d.scopedAttribution;a!=nil {
        return a.owner(ti).ScopedTypOfIdIn(a.scope,n)
    }
    return ti.TypOfId(n)
}
func (d *desugarer) loweringMiscType(ti info.ExternalTypeInfo,n ast.PMisc) st.Type {
    if a:=d.scopedAttribution;a!=nil {
        return a.owner(ti).MiscTypeIn(a.scope,n)
    }
    return ti.TypOfMisc(n)
}

// Original constant declarations ask the constant's actual ExternalTypeInfo
// context, not necessarily the currently lowered package. Each source
// Option remains separate from technical owner unavailability.
func (d *desugarer) loweringBoolConstant(ti info.ExternalTypeInfo,n ast.PExpression) (bool,bool) {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).BoolConstantEvaluationIn(a.scope,n)}
    return ti.BoolConstantEvaluation(n)
}
func (d *desugarer) loweringIntConstant(ti info.ExternalTypeInfo,n ast.PExpression) (*big.Int,bool) {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).IntConstantEvaluationIn(a.scope,n)}
    return ti.IntConstantEvaluation(n)
}
func (d *desugarer) loweringStringConstant(ti info.ExternalTypeInfo,n ast.PExpression) (util.GoString,bool) {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedStringConstantEvaluationIn(a.scope,n)}
    return ti.StringConstantEvaluation(n)
}
func (d *desugarer) loweringPermConstant(ti info.ExternalTypeInfo,n ast.PExpression) (*big.Int,*big.Int,bool) {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedPermConstantEvaluationIn(a.scope,n)}
    return ti.PermConstantEvaluation(n)
}
func (d *desugarer) loweringAddressableVar(ti info.TypeInfo,n ast.PIdnNode) theory.Addressability {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedAddressableVarIn(a.scope,n)}
    return ti.AddressableVar(n)
}
func (d *desugarer) loweringRegular(ti info.TypeInfo,n ast.PIdnNode) st.Regular {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedRegularIn(a.scope,n)}
    return ti.Regular(n)
}

func (d *desugarer) loweringIsDef(ti info.TypeInfo,n *ast.PIdnUnk) bool {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedIsDefIn(a.scope,n)}
    return ti.IsDef(n)
}

func (d *desugarer) loweringIsPureExpression(ti info.TypeInfo,n ast.PExpression) bool {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedIsPureExpressionIn(a.scope,n)}
    return ti.IsPureExpression(n)
}

func (d *desugarer) loweringIsEffectfulConversion(ti info.TypeInfo,n *ap.Conversion) bool {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedIsEffectfulConversionIn(a.scope,n)}
    return ti.IsEffectfulConversion(n)
}

func (d *desugarer) loweringEvalIntOrFail(ti info.TypeInfo,n ast.PExpression) *big.Int {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedEvalIntOrFailIn(a.scope,n)}
    return ti.EvalIntOrFail(n)
}

func (d *desugarer) loweringNilType(ti info.TypeInfo,n *ast.PNilLit) (st.Type,bool) {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedNilTypeIn(a.scope,n)}
    return ti.NilType(n)
}

func (d *desugarer) loweringKeyElementIndices(ti info.TypeInfo,n ast.SourceLiteralElemsVector) []*big.Int {
    if a:=d.scopedAttribution;a!=nil{return a.owner(ti).ScopedKeyElementIndicesForLiteralIn(a.scope,n)}
    return ti.KeyElementIndices(n.Values())
}

func (d *desugarer) loweringScope(ti info.ExternalTypeInfo,n ast.PIdnNode) ast.PScope {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedScopeIn(a.scope,n)}
    return ti.Scope(n)
}

func (d *desugarer) loweringCodeRoot(ti info.ExternalTypeInfo,n ast.PNode) ast.PCodeRootWithScope {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedCodeRootIn(a.scope,n)}
    return ti.CodeRoot(n)
}

func (d *desugarer) loweringEnclosingFunctionOrMethod(ti info.ExternalTypeInfo,n ast.PNode) (ast.PFunctionOrMethodDecl,bool) {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedEnclosingFunctionOrMethodIn(a.scope,n)}
    return ti.EnclosingFunctionOrMethod(n)
}

func (d *desugarer) loweringContinueLabel(n ast.PGeneralForStmt,ti info.TypeInfo) string {
    if a:=d.scopedAttribution;a!=nil {
        value,ok:=d.nm.scopedContinueLabel(a.scope,a.generation,a.owner(ti),n)
        if !ok {panic(scopedLoweringAttributionUnavailable{stage:"continueLabel"})}
        return value
    }
    return d.nm.continueLabel(n,ti)
}

func (d *desugarer) loweringBreakLabel(n ast.PGeneralForStmt,ti info.TypeInfo) string {
    if a:=d.scopedAttribution;a!=nil {
        value,ok:=d.nm.scopedBreakLabel(a.scope,a.generation,a.owner(ti),n)
        if !ok {panic(scopedLoweringAttributionUnavailable{stage:"breakLabel"})}
        return value
    }
    return d.nm.breakLabel(n,ti)
}

func (d *desugarer) loweringFetchContinueLabel(n *ast.PContinue,ti info.TypeInfo) string {
    if a:=d.scopedAttribution;a!=nil {
        value,ok:=d.nm.scopedFetchContinueLabel(a.scope,a.generation,a.owner(ti),n)
        if !ok {panic(scopedLoweringAttributionUnavailable{stage:"fetchContinueLabel"})}
        return value
    }
    return d.nm.fetchContinueLabel(n,ti)
}

func (d *desugarer) loweringFetchBreakLabel(n *ast.PBreak,ti info.TypeInfo) string {
    if a:=d.scopedAttribution;a!=nil {
        value,ok:=d.nm.scopedFetchBreakLabel(a.scope,a.generation,a.owner(ti),n)
        if !ok {panic(scopedLoweringAttributionUnavailable{stage:"fetchBreakLabel"})}
        return value
    }
    return d.nm.fetchBreakLabel(n,ti)
}

func (d *desugarer) loweringRelativeIdEnclosingFuncOrMethodDecl(n ast.PNode,ti info.TypeInfo) string {
    if a:=d.scopedAttribution;a!=nil {
        value,ok:=d.nm.scopedRelativeIdEnclosingFuncOrMethodDecl(a.scope,a.generation,a.owner(ti),n)
        if !ok {panic(scopedLoweringAttributionUnavailable{stage:"relativeIdEnclosingFuncOrMethodDecl"})}
        return value
    }
    return d.nm.relativeIdEnclosingFuncOrMethodDecl(n,ti)
}

func (d *desugarer) loweringCapturedLocalVariables(ti info.TypeInfo,n *ast.PClosureDecl) []ast.PIdnNode {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedCapturedLocalVariablesIn(a.scope,n)}
    return ti.CapturedLocalVariables(n)
}

func (d *desugarer) loweringFreeDeclared(ti info.TypeInfo,n ast.PNode) []ast.PIdnNode {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedFreeDeclaredIn(a.scope,n)}
    return ti.FreeDeclared(n)
}

func (d *desugarer) loweringFreeVariables(ti info.TypeInfo,n ast.PNode) []ast.PIdnNode {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedFreeVariablesIn(a.scope,n)}
    return ti.FreeVariables(n)
}

func (d *desugarer) loweringFreeModified(ti info.TypeInfo,n ast.PNode) []ast.PIdnNode {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedFreeModifiedIn(a.scope,n)}
    return ti.FreeModified(n)
}

func (d *desugarer) loweringGetMember(ti info.TypeInfo,typ st.Type,name string) (st.TypeMember,[]resolution.MemberPath,bool) {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedGetMemberIn(a.scope,typ,name)}
    return ti.GetMember(typ,name)
}
func (d *desugarer) loweringMissingImplProofs(ti info.TypeInfo) []info.MissingImplProof {
    if a:=d.scopedAttribution;a!=nil {return a.owner(ti).ScopedMissingImplProofsIn(a.scope)}
    return ti.MissingImplProofs()
}

// Selected source name operations retain the current package's actual owner.
// The separately existing package-import obligation name still requires the
// actual typed collector's imported package witness and is not routed here.
func (d *desugarer) loweringMainFuncProofObligation(ti info.TypeInfo) string {
    if a:=d.scopedAttribution;a!=nil {
        name,ok:=d.nm.scopedMainFuncProofObligation(a.scope,a.generation,a.owner(ti))
        if !ok{panic(scopedLoweringAttributionUnavailable{stage:"main function proof name"})}
        return name
    }
    return d.nm.mainFuncProofObligation(ti)
}
func (d *desugarer) loweringProgramInit(p *ast.PProgram,ti info.TypeInfo) string {
    if a:=d.scopedAttribution;a!=nil {
        name,ok:=d.nm.scopedProgramInit(a.scope,a.generation,a.owner(ti),p)
        if !ok{panic(scopedLoweringAttributionUnavailable{stage:"program initialization name"})}
        return name
    }
    return d.nm.programInit(p,ti)
}

// Desugar.scala:4951-4953 chooses the actual source tree.root (not
// originalRoot) of this occurrence before duplicating positions for
// the newly allocated full-permission AST node.
func (d *desugarer) loweringTreeRootPackage(ti info.TypeInfo) *ast.PPackage {
    if a:=d.scopedAttribution;a!=nil {
        root,ok:=a.owner(ti).ScopedDesugarMainPackageIn(a.scope)
        if !ok||root.Positions==nil||root.Positions.Positions==nil {
            panic(scopedLoweringAttributionUnavailable{stage:"synthetic permission root positions"})
        }
        return root
    }
    return ti.Tree().Root().(*ast.PPackage)
}
