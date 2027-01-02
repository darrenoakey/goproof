// Code generated from GobraParser.g4 by ANTLR 4.13.1. DO NOT EDIT.

package gobraantlr // GobraParser
import "github.com/antlr4-go/antlr/v4"

type BaseGobraParserVisitor struct {
	*antlr.BaseParseTreeVisitor
}

func (v *BaseGobraParserVisitor) VisitExprOnly(ctx *ExprOnlyContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitStmtOnly(ctx *StmtOnlyContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTypeOnly(ctx *TypeOnlyContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMaybeAddressableIdentifierList(ctx *MaybeAddressableIdentifierListContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMaybeAddressableIdentifier(ctx *MaybeAddressableIdentifierContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitFriendPkgDecl(ctx *FriendPkgDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSourceFile(ctx *SourceFileContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitPreamble(ctx *PreambleContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitImportPre(ctx *ImportPreContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitPkgInvariant(ctx *PkgInvariantContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitImportSpec(ctx *ImportSpecContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitImportDecl(ctx *ImportDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMember(ctx *MemberContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitGhostMember(ctx *GhostMemberContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitExplicitGhostStatement(ctx *ExplicitGhostStatementContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitFoldStatement(ctx *FoldStatementContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitProofStatement(ctx *ProofStatementContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitAssertStatement(ctx *AssertStatementContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMatchStmt_(ctx *MatchStmt_Context) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitPkgInvStatement(ctx *PkgInvStatementContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitAssignSuchThatStatement(ctx *AssignSuchThatStatementContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitAuxiliaryStatement(ctx *AuxiliaryStatementContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitStatementWithSpec(ctx *StatementWithSpecContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitOutlineStatement(ctx *OutlineStatementContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitGhostPrimaryExpr(ctx *GhostPrimaryExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitPermission(ctx *PermissionContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTypeExpr(ctx *TypeExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitBoundVariables(ctx *BoundVariablesContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitBoundVariableDecl(ctx *BoundVariableDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTriggers(ctx *TriggersContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTrigger(ctx *TriggerContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitPredicateAccess(ctx *PredicateAccessContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitOptionSome(ctx *OptionSomeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitOptionNone(ctx *OptionNoneContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitOptionGet(ctx *OptionGetContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSConversion(ctx *SConversionContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitOld(ctx *OldContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitOldLabelUse(ctx *OldLabelUseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitLabelUse(ctx *LabelUseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitBefore(ctx *BeforeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitIsComparable(ctx *IsComparableContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitLow(ctx *LowContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitLowc(ctx *LowcContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitHyperRelExpr(ctx *HyperRelExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTypeOf(ctx *TypeOfContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitAccess(ctx *AccessContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitRange(ctx *RangeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMatchExpr(ctx *MatchExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMatchExprClause(ctx *MatchExprClauseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSeqUpdExp(ctx *SeqUpdExpContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSeqUpdClause(ctx *SeqUpdClauseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitGhostTypeLit(ctx *GhostTypeLitContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitDomainType(ctx *DomainTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitDomainClause(ctx *DomainClauseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitAdtType(ctx *AdtTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitAdtClause(ctx *AdtClauseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitAdtFieldDecl(ctx *AdtFieldDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitGhostSliceType(ctx *GhostSliceTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitGhostPointerType(ctx *GhostPointerTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitGhostStructType(ctx *GhostStructTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitFieldDecl(ctx *FieldDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSqType(ctx *SqTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSpecification(ctx *SpecificationContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitBackendAnnotationEntry(ctx *BackendAnnotationEntryContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitListOfValues(ctx *ListOfValuesContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSingleBackendAnnotation(ctx *SingleBackendAnnotationContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitBackendAnnotationList(ctx *BackendAnnotationListContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitBackendAnnotation(ctx *BackendAnnotationContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSpecStatement(ctx *SpecStatementContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTerminationMeasure(ctx *TerminationMeasureContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitAssertion(ctx *AssertionContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMatchStmt(ctx *MatchStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMatchStmtClause(ctx *MatchStmtClauseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMatchCase(ctx *MatchCaseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMatchPatternBind(ctx *MatchPatternBindContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMatchPatternComposite(ctx *MatchPatternCompositeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMatchPatternValue(ctx *MatchPatternValueContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMatchPatternList(ctx *MatchPatternListContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitBlockWithBodyParameterInfo(ctx *BlockWithBodyParameterInfoContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitClosureSpecInstance(ctx *ClosureSpecInstanceContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitClosureSpecParams(ctx *ClosureSpecParamsContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitClosureSpecParam(ctx *ClosureSpecParamContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitClosureImplProofStmt(ctx *ClosureImplProofStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitImplementationProof(ctx *ImplementationProofContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMethodImplementationProof(ctx *MethodImplementationProofContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitNonLocalReceiver(ctx *NonLocalReceiverContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSelection(ctx *SelectionContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitImplementationProofPredicateAlias(ctx *ImplementationProofPredicateAliasContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMake(ctx *MakeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitNew_(ctx *New_Context) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSpecMember(ctx *SpecMemberContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitClosureSpecDecl(ctx *ClosureSpecDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitFunctionDecl(ctx *FunctionDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMethodDecl(ctx *MethodDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitExplicitGhostMember(ctx *ExplicitGhostMemberContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitFpredicateDecl(ctx *FpredicateDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitPredicateBody(ctx *PredicateBodyContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMpredicateDecl(ctx *MpredicateDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitVarSpec(ctx *VarSpecContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitShortVarDecl(ctx *ShortVarDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitReceiver(ctx *ReceiverContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitParameterDecl(ctx *ParameterDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitActualParameterDecl(ctx *ActualParameterDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitGhostParameterDecl(ctx *GhostParameterDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitParameterType(ctx *ParameterTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitClosureImplSpecExpr(ctx *ClosureImplSpecExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitPrimaryExpr_(ctx *PrimaryExpr_Context) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitQuantification(ctx *QuantificationContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitAsserting(ctx *AssertingContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitUnfolding(ctx *UnfoldingContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitOrExpr(ctx *OrExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitP41Expr(ctx *P41ExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitUnaryExpr(ctx *UnaryExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitP42Expr(ctx *P42ExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTernaryExpr(ctx *TernaryExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitAddExpr(ctx *AddExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitImplication(ctx *ImplicationContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMulExpr(ctx *MulExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitLet(ctx *LetContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitRelExpr(ctx *RelExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitAndExpr(ctx *AndExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitStatement(ctx *StatementContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitCriticalStmt(ctx *CriticalStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitApplyStmt(ctx *ApplyStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitPackageStmt(ctx *PackageStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSpecForStmt(ctx *SpecForStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitLoopSpec(ctx *LoopSpecContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitDeferStmt(ctx *DeferStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitBasicLit(ctx *BasicLitContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitNewExpr(ctx *NewExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMakeExpr(ctx *MakeExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitGhostPrimaryExpr_(ctx *GhostPrimaryExpr_Context) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitInvokePrimaryExprWithSpec(ctx *InvokePrimaryExprWithSpecContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitIndexPrimaryExpr(ctx *IndexPrimaryExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSeqUpdPrimaryExpr(ctx *SeqUpdPrimaryExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMethodPrimaryExpr(ctx *MethodPrimaryExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitPredConstrPrimaryExpr(ctx *PredConstrPrimaryExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitRevealInvokePrimaryExpr(ctx *RevealInvokePrimaryExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitInvokePrimaryExpr(ctx *InvokePrimaryExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitParenthesizedPredConstrPrimaryExpr(ctx *ParenthesizedPredConstrPrimaryExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitOperandPrimaryExpr(ctx *OperandPrimaryExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTypeAssertionPrimaryExpr(ctx *TypeAssertionPrimaryExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitBuiltInCallExpr(ctx *BuiltInCallExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSelectorPrimaryExpr(ctx *SelectorPrimaryExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitConversionPrimaryExpr(ctx *ConversionPrimaryExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSlicePrimaryExpr(ctx *SlicePrimaryExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitFunctionLit(ctx *FunctionLitContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitClosureDecl(ctx *ClosureDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitPredConstructArgs(ctx *PredConstructArgsContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitInterfaceType(ctx *InterfaceTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitPredicateSpec(ctx *PredicateSpecContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMethodSpec(ctx *MethodSpecContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitType_(ctx *Type_Context) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTypeLit(ctx *TypeLitContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitPredType(ctx *PredTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitPredTypeParams(ctx *PredTypeParamsContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitLiteralType(ctx *LiteralTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitImplicitArray(ctx *ImplicitArrayContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSlice_(ctx *Slice_Context) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitLowSliceArgument(ctx *LowSliceArgumentContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitHighSliceArgument(ctx *HighSliceArgumentContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitCapSliceArgument(ctx *CapSliceArgumentContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitAssign_op(ctx *Assign_opContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitRangeClause(ctx *RangeClauseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitPackageClause(ctx *PackageClauseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitImportPath(ctx *ImportPathContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitDeclaration(ctx *DeclarationContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitConstDecl(ctx *ConstDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitConstSpec(ctx *ConstSpecContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitIdentifierList(ctx *IdentifierListContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitExpressionList(ctx *ExpressionListContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTypeDecl(ctx *TypeDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTypeSpec(ctx *TypeSpecContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitVarDecl(ctx *VarDeclContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitBlock(ctx *BlockContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitStatementList(ctx *StatementListContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSimpleStmt(ctx *SimpleStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitExpressionStmt(ctx *ExpressionStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSendStmt(ctx *SendStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitIncDecStmt(ctx *IncDecStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitAssignment(ctx *AssignmentContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitEmptyStmt(ctx *EmptyStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitLabeledStmt(ctx *LabeledStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitReturnStmt(ctx *ReturnStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitBreakStmt(ctx *BreakStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitContinueStmt(ctx *ContinueStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitGotoStmt(ctx *GotoStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitFallthroughStmt(ctx *FallthroughStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitIfStmt(ctx *IfStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSwitchStmt(ctx *SwitchStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitExprSwitchStmt(ctx *ExprSwitchStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitExprCaseClause(ctx *ExprCaseClauseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitExprSwitchCase(ctx *ExprSwitchCaseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTypeSwitchStmt(ctx *TypeSwitchStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTypeSwitchGuard(ctx *TypeSwitchGuardContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTypeCaseClause(ctx *TypeCaseClauseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTypeSwitchCase(ctx *TypeSwitchCaseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTypeList(ctx *TypeListContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSelectStmt(ctx *SelectStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitCommClause(ctx *CommClauseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitCommCase(ctx *CommCaseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitRecvStmt(ctx *RecvStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitForStmt(ctx *ForStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitForClause(ctx *ForClauseContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitGoStmt(ctx *GoStmtContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTypeName(ctx *TypeNameContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitArrayType(ctx *ArrayTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitArrayLength(ctx *ArrayLengthContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitElementType(ctx *ElementTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitPointerType(ctx *PointerTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSliceType(ctx *SliceTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMapType(ctx *MapTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitChannelType(ctx *ChannelTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitFunctionType(ctx *FunctionTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitSignature(ctx *SignatureContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitResult(ctx *ResultContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitParameters(ctx *ParametersContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitConversion(ctx *ConversionContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitNonNamedType(ctx *NonNamedTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitOperand(ctx *OperandContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitLiteral(ctx *LiteralContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitInteger(ctx *IntegerContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitOperandName(ctx *OperandNameContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitQualifiedIdent(ctx *QualifiedIdentContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitCompositeLit(ctx *CompositeLitContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitLiteralValue(ctx *LiteralValueContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitElementList(ctx *ElementListContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitKeyedElement(ctx *KeyedElementContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitKey(ctx *KeyContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitElement(ctx *ElementContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitStructType(ctx *StructTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitString_(ctx *String_Context) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitEmbeddedField(ctx *EmbeddedFieldContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitIndex(ctx *IndexContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitTypeAssertion(ctx *TypeAssertionContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitArguments(ctx *ArgumentsContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitMethodExpr(ctx *MethodExprContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitReceiverType(ctx *ReceiverTypeContext) interface{} {
	return v.VisitChildren(ctx)
}

func (v *BaseGobraParserVisitor) VisitEos(ctx *EosContext) interface{} {
	return v.VisitChildren(ctx)
}
