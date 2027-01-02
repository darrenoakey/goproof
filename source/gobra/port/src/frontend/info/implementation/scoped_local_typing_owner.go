// Private assembly of the already-staged TypeInfo source units.
// Not connected to any canonical creation/installation path.
package implementation

import (
    "math/big"
    "gobra-direct/frontend/info"
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

type scopedLocalTypingOwner struct {
    cacheGeneration *info.ScopedTypeInfoGenerationID
    statsTaskProvenance *info.ScopedRewrittenTaskProvenance
    ownerMonitor *sourcebase.AttributeNode
    checkErrors *scopedErrors
    programImport *scopedProgramImport
    stmtWellDef ScopedWellDefinedness[ast.PStatement]
    specWellDef ScopedWellDefinedness[ast.PSpecification]
    ambiguity *scopedAmbiguity
    members *scopedMemberLookup
    addressability *scopedAddressability
    mayInit *scopedMayInit
    enclosingSlice *scopedEnclosingSlice
    assignability *scopedAssignability
    identity *scopedTypeIdentity
    methodSets *scopedMethodSets
    demands *scopedImplementationDemands
    localImplementationProofs *sourcebase.ScopedOwnerLazy[[]*scopedLocalImplProof]
    def *scopedDefEntity
    labels *scopedLabelAttrs
    receiverSets *scopedReceiverSets
    memberTyping *scopedMemberTyping
    builtins *scopedBuiltInTyping
    implements *scopedImplements
    id *scopedIdTyping
    children *scopedChildValidity
    complexTypes *scopedComplexTypeChecks
    purity *scopedPurity
    methodTermination *scopedMethodTermination
    dataMembers *scopedDataMemberSets
    typeSafety *scopedTypeSafety
    ambiguitySafety *scopedAmbiguitySafety
    idWellDef ScopedWellDefinedness[ast.PIdnNode]
    labelWellDef ScopedWellDefinedness[ast.PLabelNode]
    sequential sourcebase.ScopedChain[ast.PNode,env]
    expressions *scopedExprTyping
    ghost *scopedGhostOwner
    closureProofRule *scopedClosureImplProofRule
    wildcard *scopedMatchWildcard
    constants *scopedIntConstant
    additionalConstants *scopedAdditionalConstants
    boolConstants *sourcebase.ScopedCachedAttribute[ast.PExpression,ast.SourceAstOption[bool]]
    misc *scopedMisc
    exprWellDef ScopedWellDefinedness[ast.PExpression]
    exprSafety *scopedExprSafety
    miscSafety *scopedMiscSafety
    capture *scopedCapturedVariables
    freeVariables *scopedFreeVariableAttributes
    typing *scopedTypeTyping
    declarations *scopedDeclarations
    underlying *scopedUnderlying
    entity *sourcebase.ScopedCachedAttribute[ast.PIdnNode,st.Entity]
    imports *scopedImportEnvironment
}

// Constructors only allocate closures/attributes; none evaluates a
// callback before the final owner is built. The initializer does not publish
// o until all cyclic references have valid owners.
func newScopedLocalTypingOwner(t *TypeInfoImpl) *scopedLocalTypingOwner {
    o := &scopedLocalTypingOwner{ownerMonitor:&t.scopedLazyMonitor}
    // Capture relation accessors, not their lazy relation values. No
    // Parent/Child traversal is forced while allocating the owner graph.
    parent := scopedNodeRelation(t.tree.Parent)
    o.enclosingSlice=newScopedEnclosingSlice(parent)
    child := scopedNodeRelation(t.tree.Child)
    // One source stringConstantEval and permConstantEval for the entire owner.
    o.additionalConstants=newScopedAdditionalConstants(o)
    exprSafety:=newScopedExprSafety(o,t.Decorators(),parent,t.config)
    o.exprSafety=exprSafety
    bounds := t.config.TypeBounds()
    // One contextual-type instance, shared by the ready statement rules (proof/root caches) and by
    // expression typing below: same-token semantics, a single cache, no second construction.
    contextual:=newScopedContextualType(o,bounds,parent,t.Decorators())
    o.exprWellDef=ScopedWellDef("wellDefExpr",func(s *sourcebase.AttributeScope,n ast.PExpression) bool {
        return o.children.visitChildren(s,n)
    },func(s *sourcebase.AttributeScope,n ast.PExpression) []sourcebase.Message {
        if out,owned:=exprSafety.localIn(s,n); owned { return out }
        util.Violation("unmatched expression in scoped wellDefExpr: "+n.String())
        return nil
    })
    o.underlying = newScopedUnderlying(t,o.EntityIn)
    o.ambiguity = &scopedAmbiguity{
        entity:o.EntityIn, symb:o.SymbTypeIn, underlying:o.underlying.UnderlyingTypeIn,
        expr:o.ExprTypeIn,
    }
    o.members = &scopedMemberLookup{localContext:t,wellDefExpr:o.exprWellDef.ValidIn,
        ambiguity:o.ambiguity,symb:o.SymbTypeIn,expr:o.ExprTypeIn}
    o.members.domainFunction=o.members.newPreparedDomainFunctions()
    o.addressability = newScopedAddressability(scopedGoAddressability{
        entity:o.EntityIn, ambiguity:o.ambiguity, expr:o.ExprTypeIn, underlying:o.underlying.UnderlyingTypeIn,
    })
    o.members.goEffAddressable = o.addressability.GoEffIn
    o.members.effAddressable = o.addressability.EffIn
    o.mayInit = newScopedMayInit(t.Decorators())
    values:=&scopedTypeValues{}
    o.demands=newScopedImplementationDemands()
    o.def=newScopedDefEntity(t,t.Decorators(),parent,o.mayInit)
    o.labels=newScopedLabels(t.Decorators(),parent,o.def.EnclosingGhostIn)
    o.receiverSets=newScopedReceiverSets(&scopedReceiverSets{
        root:t.tree.Root().(*ast.PPackage),context:t,def:o.def.DefIn,misc:o.MiscTypeIn,
        builtinDefined:o.ReceiverBuiltinDefinedIn,
    },o.ownerMonitor)
    o.methodSets=newScopedMethodSets(&scopedMethodSets{
        local:t,def:o.DefEntityIn,entity:o.EntityIn,receiver:o.receiverSets.ReceiverSetIn,
    })
    o.members.localReceiver=o
    o.identity = &scopedTypeIdentity{bounds:bounds,underlying:o.underlying.UnderlyingTypeIn,
        interfaceMembers:o.methodSets.InterfaceMembersIn,member:o.MemberTypeIn,rawTypeEqual:values.EqualIn}
    o.implements = &scopedImplements{underlying:o.underlying.UnderlyingTypeIn,
        memberSet:o.methodSets.MemberSetIn,member:o.MemberTypeIn,identical:o.identity.IdenticalIn,
        rawTypeEqual:values.EqualIn,demand:o.demands.RequireIn}
    o.assignability = &scopedAssignability{
        local:t,bounds:bounds,underlying:o.underlying.UnderlyingTypeIn,
        identical:o.identity.IdenticalIn,implements:o.implements.ResultIn,sourceImplements:o.implements.SourceResultIn,
    }
    o.builtins=&scopedBuiltInTyping{bounds:bounds,underlying:o.underlying.UnderlyingTypeIn,
        sourceInt:func()st.Type{
            if o.expressions==nil||o.expressions.intType==nil{panic(scopedReceiverCollectionUnavailable{stage:"actual ExprTyping.INT_TYPE owner"})}
            return o.expressions.intType
        },
        identical:o.identity.IdenticalIn,assignable:o.assignability.sourceAssignableIn,mayInit:o.mayInit.MayInitIn}
    o.memberTyping=newScopedMemberTyping(o.builtins.TypeIn)
    o.dataMembers=newScopedDataMemberSets(t,o)
    o.members.adtConstructor=o.dataMembers.adtConstructor
    o.members.field=o.dataMembers.FieldIn
    o.members.adtField=o.dataMembers.AdtIn
    o.ambiguity.dot = o.members.TryDotLookupSourceIn
    o.wildcard = &scopedMatchWildcard{parent:parent,symb:o.SymbTypeIn,
        expr:o.ExprTypeIn,underlying:o.underlying.UnderlyingTypeIn}
    o.declarations = newScopedDeclarations(t,parent,o.SymbTypeIn,o.MiscTypeIn,o.ambiguity.ResolveIn,o.demands)
    o.constants = newScopedIntConstant(t.Decorators(),o.ambiguity.resolveSourceIn,
        o.underlying.UnderlyingSourcePIn,o.ExprTypeIn,o.ambiguity.asSourceExprIn,o.EntityIn)
    exprSafety.constant=o.constants.clause
    o.boolConstants=newScopedBoolConstant(o)
    misc:=scopedMisc{
        parent:parent,bounds:bounds,symb:o.SymbTypeIn,underlying:o.underlying.UnderlyingTypeIn,
        expr:o.ExprTypeIn,exprOrType:o.ambiguity.ExprOrTypeTypeIn,id:o.IdTypeIn,resolve:o.ambiguity.ResolveIn,wildcard:o.wildcard.TypeIn,
    }
    litType:=func(s *sourcebase.AttributeScope,n *ast.PLiteralValue) st.Type {
        return o.misc.ExpectedMiscTypeIn(s,n)
    }
    // Allocate the single edge record before binding any of its producers.
    entities:=&scopedEntityEdges{}
    // Ancestry producers (tryEnclosingPackage / tryEnclosingClosureImplementationProof, Enclosing.scala:60/88)
    // allocated once for this decorated tree and installed before any value capture: the entity edges consume
    // enclosingPackage/enclosingClosure, so leaving them unset would be a nil-func stand-in.
    ancestry:=newScopedEntityAncestry(t.Decorators())
    // Bind the two existing entity-edge function fields to the one ancestry producer's method values.
    entities.enclosingPackage=ancestry.PackageIn
    entities.enclosingClosure=ancestry.ClosureProofIn
    // Capture and lexical resolution share the same pinned enclosingScope memo.
    // Both constructors allocate callbacks only; no Entity lookup is performed here.
    o.capture=newScopedCapturedVariables(&scopedCapturedVariables{
        parent:parent,child:child,entity:o.EntityIn,
    },t.Decorators())
    // Capture, lexical resolution and free-variable inference use the one
    // existing enclosingScope; capture and free inference share contained.
    // These constructors only allocate retained callbacks, before any use.
    o.freeVariables=newScopedFreeVariableAttributes(o,o.capture.contained)
    lexical:=newScopedLexicalEnvironment(t,parent,t.Decorators(),o.def.DefIn,o.capture.scope.ApplyIn,o.def.EnclosingGhostIn)
    entities.sequential=lexical.sequential
    entities.dependent=lexical.DependentIn
    // The remaining entity edges are bound on the same record.
    entities.context=t
    entities.parent=parent
    entities.def=o.DefEntityIn
    entities.litType=litType
    entities.underlying=o.underlying.UnderlyingTypeIn
    entities.dot=func(s *sourcebase.AttributeScope,n ast.PExpressionOrType,id *ast.PIdnUse) (st.Entity,bool) {
        found,_,ok:=o.members.TryDotLookupIn(s,n,id)
        return found,ok
    }
    entities.method=func(s *sourcebase.AttributeScope,n ast.PType,id *ast.PIdnUse) (st.Entity,bool) {
        typ:=o.SymbTypeIn(s,n)
        r:=o.members.receiverContext(typ).TryNonAddressableMethodLikeLookupIn(s,typ,id)
        if !r.present { return nil,false }
        return r.member,true
    }
    entities.field=func(s *sourcebase.AttributeScope,t *st.StructT,id *ast.PIdnUse) (st.Entity,bool) {
        m:=o.dataMembers.FieldIn(s,t,id)
        return m.member,m.present
    }
    entities.adt=func(s *sourcebase.AttributeScope,t *st.AdtT,id *ast.PIdnUse) (st.Entity,bool) {
        m:=o.dataMembers.AdtIn(s,t,id)
        return m.member,m.present
    }
    o.sequential=entities.sequential
    o.imports=newScopedImportEnvironment(t,o.ownerMonitor,o.def.DefIn,o.sequential)
    o.members.imports=o.imports
    entities.unqualified=o.imports.UnqualifiedIn
    entities.lateEnvironments=o.imports.LateEnvironmentsIn
    // The last two entity edges, each from its real producer: unordered enclosure (one scopedUnorderedEnclosure)
    // and embedded-interface member lookup (this owner's own method). No nil or stand-in edge remains.
    entities.unordered=newScopedUnorderedEnclosure(t.Decorators()).EnclosingIn
    entities.embeddedInterfaceMember=o.EmbeddedInterfaceMemberIn
    // Closure target lookup must use lexical symbTableLookup, not Entity or Resolve.
    // Snapshot the already complete lexical lookup edges; lookup never reads closureParam.
    closureParams:=scopedClosureParamLookup{symbol:entities.lookup,pkg:o.imports.PackageLookupIn}
    entities.closureParam=closureParams.LookupIn
    o.entity=newScopedEntity(*entities)
    // Bind the pinned statement/spec well-definedness to this owner's real rule sets.
    // newScopedStmtWellDef owns the single statement cache; its uncovered hook is the ready
    // continuation (declaration/plain/compound/switch/for/range/select/return/jump), never nil.
    // newScopedCompleteSpecSafety is FunctionSpec then LoopSpec with the same parent.
    readyStmt:=newScopedReadyStmtRules(o,t.Decorators(),parent,exprSafety,contextual)
    // The request root is the AttributeScope (the token), never an owner-wide slice. The scope is the
    // sole carrier: scopedErrorsResult.unresolved is set by ScopedOperationHasTechnicalEvidence(). The
    // TypeChecks, memo replay and later requests each have their own scope root. The kernel already
    // records the issue on the scope (RecordScopedTechnicalIssue) and replays it on memo hits into
    // the CURRENT scope. The recorder therefore retains nothing: it asserts the issue is on this
    // token's open frame. unresolved reads the scope's live frame, so a technical issue reaches
    // scopedErrorsResult.unresolved of the SAME request only, never a semantic message or a success.
    recordTechnical:=func(s *sourcebase.AttributeScope, issue scopedStmtTechnicalIssue){
        for _,e:=range s.CurrentScopedTechnicalIssues(){
            if e.Kind==sourcebase.ScopedClosureProofComparisonUnknown && e.MatchesOccurrence(issue.Proof.AttributeNode()){ return }
        }
        util.Violation("closure proof technical issue was not recorded on the evaluating scope")
    }
    o.closureProofRule=newScopedClosureImplProofRule(o)
    o.stmtWellDef=newScopedStmtWellDefWithClosure(o,readyStmt.LocalIn,o.closureProofRule,recordTechnical)
    o.specWellDef=newScopedCompleteSpecSafety(o,parent,values.EqualIn)
    o.children=&scopedChildValidity{
        child:child,stmt:o.stmtWellDef.ValidIn,exprAndType:o.IsExprAndTypeWellDefinedIn,
        expr:o.exprWellDef.ValidIn,typ:o.IsTypeWellDefinedIn,id:o.IsIdWellDefinedIn,
        label:o.IsLabelWellDefinedIn,misc:o.IsMiscWellDefinedIn,spec:o.specWellDef.ValidIn,isDef:o.IsDefIn,
    }
    o.ambiguitySafety=newScopedAmbiguitySafety(&scopedAmbiguitySafety{
        parent:parent,a:o.ambiguity,member:o.MemberTypeIn,expr:o.ExprTypeIn,symb:o.SymbTypeIn,
    },t.Decorators(),o.children)
    o.purity=newScopedPurity(&scopedPurity{a:o.ambiguity,entity:o.EntityIn,expr:o.ExprTypeIn,
        symb:o.SymbTypeIn,underlying:o.underlying.UnderlyingTypeIn,syntactic:o})
    o.methodTermination=&scopedMethodTermination{child:o.children.child,pure:o.purity}
    o.complexTypes=&scopedComplexTypeChecks{
        parent:parent,pointer:newScopedPointerSafety(o.underlying,o.ambiguity),u:o,underlying:o.underlying.UnderlyingTypeIn,
        symb:o.SymbTypeIn,decl:o.declarations,members:o.dataMembers,methods:o.methodSets,
        pureSpec:o.methodTermination.PureIn,ghostTermination:o.methodTermination.GhostIn,
    }
    o.typeSafety=newScopedTypeSafety(&scopedTypeSafety{
        parent:parent,children:o.children,ambiguity:o.ambiguity,constantInt:o.IntConstantEvaluationIn,
        adt:o.declarations.adtTypeIn,adtConstructorErrors:func(s *sourcebase.AttributeScope,a *st.AdtT,n *ast.PAdtType) []sourcebase.Message {
            return preparedAdtDuplicateErrors(o.members.adtConstructor.ApplyIn(s,a),n)
        },
        exprDef:o.exprWellDef,exprAndTypeDef:o.ambiguitySafety.wellDef,
        scopedTypeSafetyFrontier:scopedTypeSafetyFrontier{
            mapType:o.complexTypes.MapIn,structType:o.complexTypes.StructIn,iface:o.complexTypes.InterfaceIn,
            adtMemberErrors:func(s *sourcebase.AttributeScope,a *st.AdtT,n *ast.PAdtType) []sourcebase.Message {
                return preparedAdtDuplicateErrors(o.dataMembers.adt.ApplyIn(s,a),n)
            },
        },
    })
    o.complexTypes.safety=o.typeSafety
    o.miscSafety=newScopedMiscSafety(&scopedMiscSafety{
        child:o.children,parent:parent,types:o.typeSafety,a:o.ambiguity,purity:o.purity,assign:o.assignability,
        entity:o.EntityIn,expr:o.ExprTypeIn,symb:o.SymbTypeIn,misc:o.MiscTypeIn,underlying:o.underlying.UnderlyingTypeIn,
        mayInit:o.mayInit.MayInitIn,identical:o.identity.IdenticalIn,rawEqual:values.EqualIn,member:o.MemberTypeIn,
        hasMethod:func(s *sourcebase.AttributeScope,n st.Type,id *ast.PIdnUse) bool {
            return o.members.receiverContext(n).TryNonAddressableMethodLikeLookupIn(s,n,id).present
        },
        captured:o.capture.CapturedIn,
    })
    o.misc=newScopedMisc(misc,o.miscSafety.wellDef)
    checkedID:=&scopedIdSafety{
        local:t,child:o.children.child,entity:o.EntityIn,isDef:o.IsDefIn,typeSwitch:o.TypeSwitchConstraintIn,
        andType:o.typeSafety.andType,andExpr:o.typeSafety.andExpr,miscDef:o.IsMiscWellDefinedIn,
        miscType:o.MiscTypeIn,exprType:o.ExprTypeIn,
    }
    o.idWellDef=ScopedWellDefWithValidity("wellDefID",o.children.visitChildren,checkedID.checkIn)
    o.labelWellDef=scopedLabelWellDef(o.LabelIn,o.children.visitChildren)
    o.typing = newScopedTypeTyping(scopedTypeTypingEdges{
        bounds:bounds,constantInt:o.IntConstantEvaluationIn,
        structType:o.declarations.StructSymbTypeIn,iface:o.InterfaceSymbTypeIn,
        misc:o.MiscTypeIn,resolve:o.ambiguity.ResolveIn,ghost:o.declarations.GhostTypeIn,entity:o.EntityIn,
    },o.typeSafety.wellDef,o.idWellDef)
    o.id = newScopedIdTyping(&scopedIdTyping{
        parent:parent,bounds:bounds,entity:o.EntityIn,symb:o.SymbTypeIn,expr:o.ExprTypeIn,
        misc:o.MiscTypeIn,underlying:o.underlying.UnderlyingTypeIn,builtin:o.builtins.TypeIn,
    },o.idWellDef)
    exprEdges:=scopedExprEdges{
        contextual:contextual.TypeIn,
        ghostLocation:func(s *sourcebase.AttributeScope,n ast.PExpression) bool {
            return o.requireGhostOwner().locations.LocationIn(s,n)
        },
    }
    o.expressions = newScopedExprTyping(&scopedExprTyping{
        scopedExprEdges:exprEdges,a:o.ambiguity,bounds:bounds,blank:o.id.GetBlankIdTypeIn,
        enclosingGhost:o.def.EnclosingGhostIn,member:o.MemberTypeIn,abstract:scopedSourceAbstractApplyIn,
        addressable:o.addressability.AddressableIn,mayInit:o.mayInit.MayInitIn,assignable:o.assignability.sourceAssignableIn,merge:o.identity.MergeIn,
        literal:o.misc.ExpectedCompositeLitTypeIn,misc:o.MiscTypeIn,symb:o.SymbTypeIn,
        underlying:o.underlying.UnderlyingTypeIn,id:o.IdTypeIn,
    },o.exprWellDef,o.ambiguitySafety.wellDef)
    // Both closures are allocated before either is queried. The return
    // statement's proof/result-root and the one proof-call memo are shared.
    o.ghost=newScopedGhostOwner(t,o,readyStmt.returns,o.closureProofRule.call,scopedForeignParamGhostIn)
    // ---- Diagnostics carrier (dormant: assembled, not published) ----
    o.programImport=newScopedProgramImport(o,t.config,t.tree.Root().(*ast.PPackage),ancestry.pkg)
    member:=newScopedCompleteMemberSafety(o,
        newScopedOrdinaryImplementationProof(o),o.wellDefGhostMemberIn)
    o.localImplementationProofs=newScopedLocalImplementationProofs(o,t.tree.Root().(*ast.PPackage))
    finish:=newScopedFinishImplementationProofs(t,o,t.tree.Root().(*ast.PPackage),t.isMainContext)
    o.checkErrors=newScopedErrors(o,t.tree,o.ownerMonitor,member,o.ghost.separated,finish)
    return o
}

func (o *scopedLocalTypingOwner) EntityIn(s *sourcebase.AttributeScope,n ast.PIdnNode) st.Entity {
    return o.entity.ApplyIn(s,n)
}
func (o *scopedLocalTypingOwner) SymbTypeIn(s *sourcebase.AttributeScope,n ast.PType) st.Type {
    return o.typing.SymbTypeIn(s,n)
}
func (o *scopedLocalTypingOwner) MiscTypeIn(s *sourcebase.AttributeScope,n ast.PMisc) st.Type {
    return o.misc.MiscTypeIn(s,n)
}
func (o *scopedLocalTypingOwner) DeclaredSymbTypeIn(s *sourcebase.AttributeScope,n ast.PTypeDecl) *st.DeclaredT {
    return o.declarations.DeclaredSymbTypeIn(s,n)
}
func (o *scopedLocalTypingOwner) AdtClauseSymbTypeIn(s *sourcebase.AttributeScope,n *ast.PAdtClause) *st.AdtClauseT {
    return o.declarations.AdtClauseSymbTypeIn(s,n)
}
func (o *scopedLocalTypingOwner) InterfaceSymbTypeIn(s *sourcebase.AttributeScope,n *ast.PInterfaceType) *st.InterfaceT {
    return o.declarations.InterfaceSymbTypeIn(s,n)
}
func (o *scopedLocalTypingOwner) UnderlyingTypeWithCtxPIn(s *sourcebase.AttributeScope,n ast.PType) scopedUnderlyingResult {
    return o.underlying.UnderlyingTypeWithCtxPIn(s,n)
}
func (o *scopedLocalTypingOwner) IntConstantEvaluationIn(s *sourcebase.AttributeScope,n ast.PExpression) (*big.Int,bool) {
    return o.constants.IntConstantEvaluationIn(s,n)
}

func (o *scopedLocalTypingOwner) IdTypeIn(s *sourcebase.AttributeScope,n ast.PIdnNode) st.Type {
    return o.id.IdTypeIn(s,n)
}
func (o *scopedLocalTypingOwner) ExprTypeIn(s *sourcebase.AttributeScope,n ast.PExpression) st.Type {
    return o.expressions.ExprTypeIn(s,n)
}

func (o *scopedLocalTypingOwner) DefEntityIn(s *sourcebase.AttributeScope,n *ast.PIdnDef) st.Entity {
    return o.def.DefIn(s,n)
}
func (o *scopedLocalTypingOwner) CreateEmbbedIn(s *sourcebase.AttributeScope,n *ast.PEmbeddedDecl) *st.Embbed {
    return o.DefEntityIn(s,n.Id).(*st.Embbed)
}
func (o *scopedLocalTypingOwner) LocalInterfaceMethodSetIn(s *sourcebase.AttributeScope,t *st.InterfaceT) scopedMethodSet {
    return o.methodSets.LocalInterfaceMethodSetIn(s,t)
}
func (o *scopedLocalTypingOwner) LocalMemberSetIn(s *sourcebase.AttributeScope,t st.Type) scopedMethodSet {
    return o.methodSets.LocalMemberSetIn(s,t)
}
func (o *scopedLocalTypingOwner) TryAddressableMethodLikeLookupIn(s *sourcebase.AttributeScope,t st.Type,id *ast.PIdnUse) scopedLookup[st.TypeMember] {
    r:=o.methodSets.TryAddressableMethodLikeLookupIn(s,t,id)
    if r.present { o.imports.registerExternallyAccessedEntityIn(s,r.member) }
    return r
}
func (o *scopedLocalTypingOwner) TryNonAddressableMethodLikeLookupIn(s *sourcebase.AttributeScope,t st.Type,id *ast.PIdnUse) scopedLookup[st.TypeMember] {
    r:=o.methodSets.TryNonAddressableMethodLikeLookupIn(s,t,id)
    if r.present { o.imports.registerExternallyAccessedEntityIn(s,r.member) }
    return r
}
func (o *scopedLocalTypingOwner) ImplementationDemands() ([]scopedImplementationDemand,[]scopedImplementationDemand) {
    return o.demands.Snapshot()
}

func (o *scopedLocalTypingOwner) LabelIn(s *sourcebase.AttributeScope,n ast.PLabelNode) st.Entity {
    return o.labels.LabelIn(s,n)
}

func (o *scopedLocalTypingOwner) MemberTypeIn(s *sourcebase.AttributeScope,n st.TypeMember) st.Type {
    return o.memberTyping.TypeIn(s,n)
}
func (o *scopedLocalTypingOwner) ReceiverBuiltinDefinedIn(s *sourcebase.AttributeScope,tag st.BuiltInMemberTag,args []st.Type) bool {
    return o.builtins.IsDefinedAtIn(s,tag,args)
}
func (o *scopedLocalTypingOwner) BuiltinMessagesIn(s *sourcebase.AttributeScope,typ *st.AbstractType,n ast.PNode,args []st.Type) []sourcebase.Message {
    return scopedAbstractRuleOf(typ).MessagesIn(s,n,args)
}

func(o *scopedLocalTypingOwner)BuiltinSourceMessagesIn(s *sourcebase.AttributeScope,typ *st.AbstractType,n ast.PNode,args st.ScopedSourceFrontendTypeVector)[]sourcebase.Message{
    return scopedAbstractRuleOf(typ).SourceMessagesIn(s,n,args)
}

func (o *scopedLocalTypingOwner) IsTypeWellDefinedIn(s *sourcebase.AttributeScope,n ast.PType) bool {
    return o.typeSafety.wellDef.ValidIn(s,n)
}
func (o *scopedLocalTypingOwner) IsIdWellDefinedIn(s *sourcebase.AttributeScope,n ast.PIdnNode) bool {
    return o.idWellDef.ValidIn(s,n)
}
func (o *scopedLocalTypingOwner) IsLabelWellDefinedIn(s *sourcebase.AttributeScope,n ast.PLabelNode) bool {
    return o.labelWellDef.ValidIn(s,n)
}
func (o *scopedLocalTypingOwner) IsDefIn(s *sourcebase.AttributeScope,n *ast.PIdnUnk) bool {
    return !st.SymbolEnvironment.IsDefinedInScope(o.sequential.In(s,n),n.GetName())
}
func (o *scopedLocalTypingOwner) TypeSwitchConstraintIn(s *sourcebase.AttributeScope,n ast.PIdnNode) (ast.PType,bool) {
    return o.id.typeSwitchConstraintIn(s,n)
}

func (o *scopedLocalTypingOwner) IsExprAndTypeWellDefinedIn(s *sourcebase.AttributeScope,n ast.PExpressionAndType) bool {
    return o.ambiguitySafety.wellDef.ValidIn(s,n)
}

func (o *scopedLocalTypingOwner) CreateFieldIn(s *sourcebase.AttributeScope,n *ast.PFieldDecl) *st.Field {
    return o.DefEntityIn(s,n.Id).(*st.Field)
}

func (o *scopedLocalTypingOwner) IsPureExprIn(s *sourcebase.AttributeScope,n ast.PExpression) []sourcebase.Message {
    return o.purity.StrongIn(s,n)
}
func (o *scopedLocalTypingOwner) IsWeaklyPureExprIn(s *sourcebase.AttributeScope,n ast.PExpression) []sourcebase.Message {
    return o.purity.WeakIn(s,n)
}

func (o *scopedLocalTypingOwner) IsMiscWellDefinedIn(s *sourcebase.AttributeScope,n ast.PMisc) bool {
    return o.miscSafety.wellDef.ValidIn(s,n)
}
