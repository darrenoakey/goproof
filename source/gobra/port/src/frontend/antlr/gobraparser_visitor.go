// Code generated from GobraParser.g4 by ANTLR 4.13.1. DO NOT EDIT.

package gobraantlr // GobraParser
import "github.com/antlr4-go/antlr/v4"

// A complete Visitor for a parse tree produced by GobraParser.
type GobraParserVisitor interface {
	antlr.ParseTreeVisitor

	// Visit a parse tree produced by GobraParser#exprOnly.
	VisitExprOnly(ctx *ExprOnlyContext) interface{}

	// Visit a parse tree produced by GobraParser#stmtOnly.
	VisitStmtOnly(ctx *StmtOnlyContext) interface{}

	// Visit a parse tree produced by GobraParser#typeOnly.
	VisitTypeOnly(ctx *TypeOnlyContext) interface{}

	// Visit a parse tree produced by GobraParser#maybeAddressableIdentifierList.
	VisitMaybeAddressableIdentifierList(ctx *MaybeAddressableIdentifierListContext) interface{}

	// Visit a parse tree produced by GobraParser#maybeAddressableIdentifier.
	VisitMaybeAddressableIdentifier(ctx *MaybeAddressableIdentifierContext) interface{}

	// Visit a parse tree produced by GobraParser#friendPkgDecl.
	VisitFriendPkgDecl(ctx *FriendPkgDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#sourceFile.
	VisitSourceFile(ctx *SourceFileContext) interface{}

	// Visit a parse tree produced by GobraParser#preamble.
	VisitPreamble(ctx *PreambleContext) interface{}

	// Visit a parse tree produced by GobraParser#importPre.
	VisitImportPre(ctx *ImportPreContext) interface{}

	// Visit a parse tree produced by GobraParser#pkgInvariant.
	VisitPkgInvariant(ctx *PkgInvariantContext) interface{}

	// Visit a parse tree produced by GobraParser#importSpec.
	VisitImportSpec(ctx *ImportSpecContext) interface{}

	// Visit a parse tree produced by GobraParser#importDecl.
	VisitImportDecl(ctx *ImportDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#member.
	VisitMember(ctx *MemberContext) interface{}

	// Visit a parse tree produced by GobraParser#ghostMember.
	VisitGhostMember(ctx *GhostMemberContext) interface{}

	// Visit a parse tree produced by GobraParser#explicitGhostStatement.
	VisitExplicitGhostStatement(ctx *ExplicitGhostStatementContext) interface{}

	// Visit a parse tree produced by GobraParser#foldStatement.
	VisitFoldStatement(ctx *FoldStatementContext) interface{}

	// Visit a parse tree produced by GobraParser#proofStatement.
	VisitProofStatement(ctx *ProofStatementContext) interface{}

	// Visit a parse tree produced by GobraParser#assertStatement.
	VisitAssertStatement(ctx *AssertStatementContext) interface{}

	// Visit a parse tree produced by GobraParser#matchStmt_.
	VisitMatchStmt_(ctx *MatchStmt_Context) interface{}

	// Visit a parse tree produced by GobraParser#pkgInvStatement.
	VisitPkgInvStatement(ctx *PkgInvStatementContext) interface{}

	// Visit a parse tree produced by GobraParser#assignSuchThatStatement.
	VisitAssignSuchThatStatement(ctx *AssignSuchThatStatementContext) interface{}

	// Visit a parse tree produced by GobraParser#auxiliaryStatement.
	VisitAuxiliaryStatement(ctx *AuxiliaryStatementContext) interface{}

	// Visit a parse tree produced by GobraParser#statementWithSpec.
	VisitStatementWithSpec(ctx *StatementWithSpecContext) interface{}

	// Visit a parse tree produced by GobraParser#outlineStatement.
	VisitOutlineStatement(ctx *OutlineStatementContext) interface{}

	// Visit a parse tree produced by GobraParser#ghostPrimaryExpr.
	VisitGhostPrimaryExpr(ctx *GhostPrimaryExprContext) interface{}

	// Visit a parse tree produced by GobraParser#permission.
	VisitPermission(ctx *PermissionContext) interface{}

	// Visit a parse tree produced by GobraParser#typeExpr.
	VisitTypeExpr(ctx *TypeExprContext) interface{}

	// Visit a parse tree produced by GobraParser#boundVariables.
	VisitBoundVariables(ctx *BoundVariablesContext) interface{}

	// Visit a parse tree produced by GobraParser#boundVariableDecl.
	VisitBoundVariableDecl(ctx *BoundVariableDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#triggers.
	VisitTriggers(ctx *TriggersContext) interface{}

	// Visit a parse tree produced by GobraParser#trigger.
	VisitTrigger(ctx *TriggerContext) interface{}

	// Visit a parse tree produced by GobraParser#predicateAccess.
	VisitPredicateAccess(ctx *PredicateAccessContext) interface{}

	// Visit a parse tree produced by GobraParser#optionSome.
	VisitOptionSome(ctx *OptionSomeContext) interface{}

	// Visit a parse tree produced by GobraParser#optionNone.
	VisitOptionNone(ctx *OptionNoneContext) interface{}

	// Visit a parse tree produced by GobraParser#optionGet.
	VisitOptionGet(ctx *OptionGetContext) interface{}

	// Visit a parse tree produced by GobraParser#sConversion.
	VisitSConversion(ctx *SConversionContext) interface{}

	// Visit a parse tree produced by GobraParser#old.
	VisitOld(ctx *OldContext) interface{}

	// Visit a parse tree produced by GobraParser#oldLabelUse.
	VisitOldLabelUse(ctx *OldLabelUseContext) interface{}

	// Visit a parse tree produced by GobraParser#labelUse.
	VisitLabelUse(ctx *LabelUseContext) interface{}

	// Visit a parse tree produced by GobraParser#before.
	VisitBefore(ctx *BeforeContext) interface{}

	// Visit a parse tree produced by GobraParser#isComparable.
	VisitIsComparable(ctx *IsComparableContext) interface{}

	// Visit a parse tree produced by GobraParser#low.
	VisitLow(ctx *LowContext) interface{}

	// Visit a parse tree produced by GobraParser#lowc.
	VisitLowc(ctx *LowcContext) interface{}

	// Visit a parse tree produced by GobraParser#hyperRelExpr.
	VisitHyperRelExpr(ctx *HyperRelExprContext) interface{}

	// Visit a parse tree produced by GobraParser#typeOf.
	VisitTypeOf(ctx *TypeOfContext) interface{}

	// Visit a parse tree produced by GobraParser#access.
	VisitAccess(ctx *AccessContext) interface{}

	// Visit a parse tree produced by GobraParser#range.
	VisitRange(ctx *RangeContext) interface{}

	// Visit a parse tree produced by GobraParser#matchExpr.
	VisitMatchExpr(ctx *MatchExprContext) interface{}

	// Visit a parse tree produced by GobraParser#matchExprClause.
	VisitMatchExprClause(ctx *MatchExprClauseContext) interface{}

	// Visit a parse tree produced by GobraParser#seqUpdExp.
	VisitSeqUpdExp(ctx *SeqUpdExpContext) interface{}

	// Visit a parse tree produced by GobraParser#seqUpdClause.
	VisitSeqUpdClause(ctx *SeqUpdClauseContext) interface{}

	// Visit a parse tree produced by GobraParser#ghostTypeLit.
	VisitGhostTypeLit(ctx *GhostTypeLitContext) interface{}

	// Visit a parse tree produced by GobraParser#domainType.
	VisitDomainType(ctx *DomainTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#domainClause.
	VisitDomainClause(ctx *DomainClauseContext) interface{}

	// Visit a parse tree produced by GobraParser#adtType.
	VisitAdtType(ctx *AdtTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#adtClause.
	VisitAdtClause(ctx *AdtClauseContext) interface{}

	// Visit a parse tree produced by GobraParser#adtFieldDecl.
	VisitAdtFieldDecl(ctx *AdtFieldDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#ghostSliceType.
	VisitGhostSliceType(ctx *GhostSliceTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#ghostPointerType.
	VisitGhostPointerType(ctx *GhostPointerTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#ghostStructType.
	VisitGhostStructType(ctx *GhostStructTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#fieldDecl.
	VisitFieldDecl(ctx *FieldDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#sqType.
	VisitSqType(ctx *SqTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#specification.
	VisitSpecification(ctx *SpecificationContext) interface{}

	// Visit a parse tree produced by GobraParser#backendAnnotationEntry.
	VisitBackendAnnotationEntry(ctx *BackendAnnotationEntryContext) interface{}

	// Visit a parse tree produced by GobraParser#listOfValues.
	VisitListOfValues(ctx *ListOfValuesContext) interface{}

	// Visit a parse tree produced by GobraParser#singleBackendAnnotation.
	VisitSingleBackendAnnotation(ctx *SingleBackendAnnotationContext) interface{}

	// Visit a parse tree produced by GobraParser#backendAnnotationList.
	VisitBackendAnnotationList(ctx *BackendAnnotationListContext) interface{}

	// Visit a parse tree produced by GobraParser#backendAnnotation.
	VisitBackendAnnotation(ctx *BackendAnnotationContext) interface{}

	// Visit a parse tree produced by GobraParser#specStatement.
	VisitSpecStatement(ctx *SpecStatementContext) interface{}

	// Visit a parse tree produced by GobraParser#terminationMeasure.
	VisitTerminationMeasure(ctx *TerminationMeasureContext) interface{}

	// Visit a parse tree produced by GobraParser#assertion.
	VisitAssertion(ctx *AssertionContext) interface{}

	// Visit a parse tree produced by GobraParser#matchStmt.
	VisitMatchStmt(ctx *MatchStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#matchStmtClause.
	VisitMatchStmtClause(ctx *MatchStmtClauseContext) interface{}

	// Visit a parse tree produced by GobraParser#matchCase.
	VisitMatchCase(ctx *MatchCaseContext) interface{}

	// Visit a parse tree produced by GobraParser#matchPatternBind.
	VisitMatchPatternBind(ctx *MatchPatternBindContext) interface{}

	// Visit a parse tree produced by GobraParser#matchPatternComposite.
	VisitMatchPatternComposite(ctx *MatchPatternCompositeContext) interface{}

	// Visit a parse tree produced by GobraParser#matchPatternValue.
	VisitMatchPatternValue(ctx *MatchPatternValueContext) interface{}

	// Visit a parse tree produced by GobraParser#matchPatternList.
	VisitMatchPatternList(ctx *MatchPatternListContext) interface{}

	// Visit a parse tree produced by GobraParser#blockWithBodyParameterInfo.
	VisitBlockWithBodyParameterInfo(ctx *BlockWithBodyParameterInfoContext) interface{}

	// Visit a parse tree produced by GobraParser#closureSpecInstance.
	VisitClosureSpecInstance(ctx *ClosureSpecInstanceContext) interface{}

	// Visit a parse tree produced by GobraParser#closureSpecParams.
	VisitClosureSpecParams(ctx *ClosureSpecParamsContext) interface{}

	// Visit a parse tree produced by GobraParser#closureSpecParam.
	VisitClosureSpecParam(ctx *ClosureSpecParamContext) interface{}

	// Visit a parse tree produced by GobraParser#closureImplProofStmt.
	VisitClosureImplProofStmt(ctx *ClosureImplProofStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#implementationProof.
	VisitImplementationProof(ctx *ImplementationProofContext) interface{}

	// Visit a parse tree produced by GobraParser#methodImplementationProof.
	VisitMethodImplementationProof(ctx *MethodImplementationProofContext) interface{}

	// Visit a parse tree produced by GobraParser#nonLocalReceiver.
	VisitNonLocalReceiver(ctx *NonLocalReceiverContext) interface{}

	// Visit a parse tree produced by GobraParser#selection.
	VisitSelection(ctx *SelectionContext) interface{}

	// Visit a parse tree produced by GobraParser#implementationProofPredicateAlias.
	VisitImplementationProofPredicateAlias(ctx *ImplementationProofPredicateAliasContext) interface{}

	// Visit a parse tree produced by GobraParser#make.
	VisitMake(ctx *MakeContext) interface{}

	// Visit a parse tree produced by GobraParser#new_.
	VisitNew_(ctx *New_Context) interface{}

	// Visit a parse tree produced by GobraParser#specMember.
	VisitSpecMember(ctx *SpecMemberContext) interface{}

	// Visit a parse tree produced by GobraParser#closureSpecDecl.
	VisitClosureSpecDecl(ctx *ClosureSpecDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#functionDecl.
	VisitFunctionDecl(ctx *FunctionDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#methodDecl.
	VisitMethodDecl(ctx *MethodDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#explicitGhostMember.
	VisitExplicitGhostMember(ctx *ExplicitGhostMemberContext) interface{}

	// Visit a parse tree produced by GobraParser#fpredicateDecl.
	VisitFpredicateDecl(ctx *FpredicateDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#predicateBody.
	VisitPredicateBody(ctx *PredicateBodyContext) interface{}

	// Visit a parse tree produced by GobraParser#mpredicateDecl.
	VisitMpredicateDecl(ctx *MpredicateDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#varSpec.
	VisitVarSpec(ctx *VarSpecContext) interface{}

	// Visit a parse tree produced by GobraParser#shortVarDecl.
	VisitShortVarDecl(ctx *ShortVarDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#receiver.
	VisitReceiver(ctx *ReceiverContext) interface{}

	// Visit a parse tree produced by GobraParser#parameterDecl.
	VisitParameterDecl(ctx *ParameterDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#actualParameterDecl.
	VisitActualParameterDecl(ctx *ActualParameterDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#ghostParameterDecl.
	VisitGhostParameterDecl(ctx *GhostParameterDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#parameterType.
	VisitParameterType(ctx *ParameterTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#closureImplSpecExpr.
	VisitClosureImplSpecExpr(ctx *ClosureImplSpecExprContext) interface{}

	// Visit a parse tree produced by GobraParser#primaryExpr_.
	VisitPrimaryExpr_(ctx *PrimaryExpr_Context) interface{}

	// Visit a parse tree produced by GobraParser#quantification.
	VisitQuantification(ctx *QuantificationContext) interface{}

	// Visit a parse tree produced by GobraParser#asserting.
	VisitAsserting(ctx *AssertingContext) interface{}

	// Visit a parse tree produced by GobraParser#unfolding.
	VisitUnfolding(ctx *UnfoldingContext) interface{}

	// Visit a parse tree produced by GobraParser#orExpr.
	VisitOrExpr(ctx *OrExprContext) interface{}

	// Visit a parse tree produced by GobraParser#p41Expr.
	VisitP41Expr(ctx *P41ExprContext) interface{}

	// Visit a parse tree produced by GobraParser#unaryExpr.
	VisitUnaryExpr(ctx *UnaryExprContext) interface{}

	// Visit a parse tree produced by GobraParser#p42Expr.
	VisitP42Expr(ctx *P42ExprContext) interface{}

	// Visit a parse tree produced by GobraParser#ternaryExpr.
	VisitTernaryExpr(ctx *TernaryExprContext) interface{}

	// Visit a parse tree produced by GobraParser#addExpr.
	VisitAddExpr(ctx *AddExprContext) interface{}

	// Visit a parse tree produced by GobraParser#implication.
	VisitImplication(ctx *ImplicationContext) interface{}

	// Visit a parse tree produced by GobraParser#mulExpr.
	VisitMulExpr(ctx *MulExprContext) interface{}

	// Visit a parse tree produced by GobraParser#let.
	VisitLet(ctx *LetContext) interface{}

	// Visit a parse tree produced by GobraParser#relExpr.
	VisitRelExpr(ctx *RelExprContext) interface{}

	// Visit a parse tree produced by GobraParser#andExpr.
	VisitAndExpr(ctx *AndExprContext) interface{}

	// Visit a parse tree produced by GobraParser#statement.
	VisitStatement(ctx *StatementContext) interface{}

	// Visit a parse tree produced by GobraParser#criticalStmt.
	VisitCriticalStmt(ctx *CriticalStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#applyStmt.
	VisitApplyStmt(ctx *ApplyStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#packageStmt.
	VisitPackageStmt(ctx *PackageStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#specForStmt.
	VisitSpecForStmt(ctx *SpecForStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#loopSpec.
	VisitLoopSpec(ctx *LoopSpecContext) interface{}

	// Visit a parse tree produced by GobraParser#deferStmt.
	VisitDeferStmt(ctx *DeferStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#basicLit.
	VisitBasicLit(ctx *BasicLitContext) interface{}

	// Visit a parse tree produced by GobraParser#newExpr.
	VisitNewExpr(ctx *NewExprContext) interface{}

	// Visit a parse tree produced by GobraParser#makeExpr.
	VisitMakeExpr(ctx *MakeExprContext) interface{}

	// Visit a parse tree produced by GobraParser#ghostPrimaryExpr_.
	VisitGhostPrimaryExpr_(ctx *GhostPrimaryExpr_Context) interface{}

	// Visit a parse tree produced by GobraParser#invokePrimaryExprWithSpec.
	VisitInvokePrimaryExprWithSpec(ctx *InvokePrimaryExprWithSpecContext) interface{}

	// Visit a parse tree produced by GobraParser#indexPrimaryExpr.
	VisitIndexPrimaryExpr(ctx *IndexPrimaryExprContext) interface{}

	// Visit a parse tree produced by GobraParser#seqUpdPrimaryExpr.
	VisitSeqUpdPrimaryExpr(ctx *SeqUpdPrimaryExprContext) interface{}

	// Visit a parse tree produced by GobraParser#methodPrimaryExpr.
	VisitMethodPrimaryExpr(ctx *MethodPrimaryExprContext) interface{}

	// Visit a parse tree produced by GobraParser#predConstrPrimaryExpr.
	VisitPredConstrPrimaryExpr(ctx *PredConstrPrimaryExprContext) interface{}

	// Visit a parse tree produced by GobraParser#revealInvokePrimaryExpr.
	VisitRevealInvokePrimaryExpr(ctx *RevealInvokePrimaryExprContext) interface{}

	// Visit a parse tree produced by GobraParser#invokePrimaryExpr.
	VisitInvokePrimaryExpr(ctx *InvokePrimaryExprContext) interface{}

	// Visit a parse tree produced by GobraParser#parenthesizedPredConstrPrimaryExpr.
	VisitParenthesizedPredConstrPrimaryExpr(ctx *ParenthesizedPredConstrPrimaryExprContext) interface{}

	// Visit a parse tree produced by GobraParser#operandPrimaryExpr.
	VisitOperandPrimaryExpr(ctx *OperandPrimaryExprContext) interface{}

	// Visit a parse tree produced by GobraParser#typeAssertionPrimaryExpr.
	VisitTypeAssertionPrimaryExpr(ctx *TypeAssertionPrimaryExprContext) interface{}

	// Visit a parse tree produced by GobraParser#builtInCallExpr.
	VisitBuiltInCallExpr(ctx *BuiltInCallExprContext) interface{}

	// Visit a parse tree produced by GobraParser#selectorPrimaryExpr.
	VisitSelectorPrimaryExpr(ctx *SelectorPrimaryExprContext) interface{}

	// Visit a parse tree produced by GobraParser#conversionPrimaryExpr.
	VisitConversionPrimaryExpr(ctx *ConversionPrimaryExprContext) interface{}

	// Visit a parse tree produced by GobraParser#slicePrimaryExpr.
	VisitSlicePrimaryExpr(ctx *SlicePrimaryExprContext) interface{}

	// Visit a parse tree produced by GobraParser#functionLit.
	VisitFunctionLit(ctx *FunctionLitContext) interface{}

	// Visit a parse tree produced by GobraParser#closureDecl.
	VisitClosureDecl(ctx *ClosureDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#predConstructArgs.
	VisitPredConstructArgs(ctx *PredConstructArgsContext) interface{}

	// Visit a parse tree produced by GobraParser#interfaceType.
	VisitInterfaceType(ctx *InterfaceTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#predicateSpec.
	VisitPredicateSpec(ctx *PredicateSpecContext) interface{}

	// Visit a parse tree produced by GobraParser#methodSpec.
	VisitMethodSpec(ctx *MethodSpecContext) interface{}

	// Visit a parse tree produced by GobraParser#type_.
	VisitType_(ctx *Type_Context) interface{}

	// Visit a parse tree produced by GobraParser#typeLit.
	VisitTypeLit(ctx *TypeLitContext) interface{}

	// Visit a parse tree produced by GobraParser#predType.
	VisitPredType(ctx *PredTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#predTypeParams.
	VisitPredTypeParams(ctx *PredTypeParamsContext) interface{}

	// Visit a parse tree produced by GobraParser#literalType.
	VisitLiteralType(ctx *LiteralTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#implicitArray.
	VisitImplicitArray(ctx *ImplicitArrayContext) interface{}

	// Visit a parse tree produced by GobraParser#slice_.
	VisitSlice_(ctx *Slice_Context) interface{}

	// Visit a parse tree produced by GobraParser#lowSliceArgument.
	VisitLowSliceArgument(ctx *LowSliceArgumentContext) interface{}

	// Visit a parse tree produced by GobraParser#highSliceArgument.
	VisitHighSliceArgument(ctx *HighSliceArgumentContext) interface{}

	// Visit a parse tree produced by GobraParser#capSliceArgument.
	VisitCapSliceArgument(ctx *CapSliceArgumentContext) interface{}

	// Visit a parse tree produced by GobraParser#assign_op.
	VisitAssign_op(ctx *Assign_opContext) interface{}

	// Visit a parse tree produced by GobraParser#rangeClause.
	VisitRangeClause(ctx *RangeClauseContext) interface{}

	// Visit a parse tree produced by GobraParser#packageClause.
	VisitPackageClause(ctx *PackageClauseContext) interface{}

	// Visit a parse tree produced by GobraParser#importPath.
	VisitImportPath(ctx *ImportPathContext) interface{}

	// Visit a parse tree produced by GobraParser#declaration.
	VisitDeclaration(ctx *DeclarationContext) interface{}

	// Visit a parse tree produced by GobraParser#constDecl.
	VisitConstDecl(ctx *ConstDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#constSpec.
	VisitConstSpec(ctx *ConstSpecContext) interface{}

	// Visit a parse tree produced by GobraParser#identifierList.
	VisitIdentifierList(ctx *IdentifierListContext) interface{}

	// Visit a parse tree produced by GobraParser#expressionList.
	VisitExpressionList(ctx *ExpressionListContext) interface{}

	// Visit a parse tree produced by GobraParser#typeDecl.
	VisitTypeDecl(ctx *TypeDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#typeSpec.
	VisitTypeSpec(ctx *TypeSpecContext) interface{}

	// Visit a parse tree produced by GobraParser#varDecl.
	VisitVarDecl(ctx *VarDeclContext) interface{}

	// Visit a parse tree produced by GobraParser#block.
	VisitBlock(ctx *BlockContext) interface{}

	// Visit a parse tree produced by GobraParser#statementList.
	VisitStatementList(ctx *StatementListContext) interface{}

	// Visit a parse tree produced by GobraParser#simpleStmt.
	VisitSimpleStmt(ctx *SimpleStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#expressionStmt.
	VisitExpressionStmt(ctx *ExpressionStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#sendStmt.
	VisitSendStmt(ctx *SendStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#incDecStmt.
	VisitIncDecStmt(ctx *IncDecStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#assignment.
	VisitAssignment(ctx *AssignmentContext) interface{}

	// Visit a parse tree produced by GobraParser#emptyStmt.
	VisitEmptyStmt(ctx *EmptyStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#labeledStmt.
	VisitLabeledStmt(ctx *LabeledStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#returnStmt.
	VisitReturnStmt(ctx *ReturnStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#breakStmt.
	VisitBreakStmt(ctx *BreakStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#continueStmt.
	VisitContinueStmt(ctx *ContinueStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#gotoStmt.
	VisitGotoStmt(ctx *GotoStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#fallthroughStmt.
	VisitFallthroughStmt(ctx *FallthroughStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#ifStmt.
	VisitIfStmt(ctx *IfStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#switchStmt.
	VisitSwitchStmt(ctx *SwitchStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#exprSwitchStmt.
	VisitExprSwitchStmt(ctx *ExprSwitchStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#exprCaseClause.
	VisitExprCaseClause(ctx *ExprCaseClauseContext) interface{}

	// Visit a parse tree produced by GobraParser#exprSwitchCase.
	VisitExprSwitchCase(ctx *ExprSwitchCaseContext) interface{}

	// Visit a parse tree produced by GobraParser#typeSwitchStmt.
	VisitTypeSwitchStmt(ctx *TypeSwitchStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#typeSwitchGuard.
	VisitTypeSwitchGuard(ctx *TypeSwitchGuardContext) interface{}

	// Visit a parse tree produced by GobraParser#typeCaseClause.
	VisitTypeCaseClause(ctx *TypeCaseClauseContext) interface{}

	// Visit a parse tree produced by GobraParser#typeSwitchCase.
	VisitTypeSwitchCase(ctx *TypeSwitchCaseContext) interface{}

	// Visit a parse tree produced by GobraParser#typeList.
	VisitTypeList(ctx *TypeListContext) interface{}

	// Visit a parse tree produced by GobraParser#selectStmt.
	VisitSelectStmt(ctx *SelectStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#commClause.
	VisitCommClause(ctx *CommClauseContext) interface{}

	// Visit a parse tree produced by GobraParser#commCase.
	VisitCommCase(ctx *CommCaseContext) interface{}

	// Visit a parse tree produced by GobraParser#recvStmt.
	VisitRecvStmt(ctx *RecvStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#forStmt.
	VisitForStmt(ctx *ForStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#forClause.
	VisitForClause(ctx *ForClauseContext) interface{}

	// Visit a parse tree produced by GobraParser#goStmt.
	VisitGoStmt(ctx *GoStmtContext) interface{}

	// Visit a parse tree produced by GobraParser#typeName.
	VisitTypeName(ctx *TypeNameContext) interface{}

	// Visit a parse tree produced by GobraParser#arrayType.
	VisitArrayType(ctx *ArrayTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#arrayLength.
	VisitArrayLength(ctx *ArrayLengthContext) interface{}

	// Visit a parse tree produced by GobraParser#elementType.
	VisitElementType(ctx *ElementTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#pointerType.
	VisitPointerType(ctx *PointerTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#sliceType.
	VisitSliceType(ctx *SliceTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#mapType.
	VisitMapType(ctx *MapTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#channelType.
	VisitChannelType(ctx *ChannelTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#functionType.
	VisitFunctionType(ctx *FunctionTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#signature.
	VisitSignature(ctx *SignatureContext) interface{}

	// Visit a parse tree produced by GobraParser#result.
	VisitResult(ctx *ResultContext) interface{}

	// Visit a parse tree produced by GobraParser#parameters.
	VisitParameters(ctx *ParametersContext) interface{}

	// Visit a parse tree produced by GobraParser#conversion.
	VisitConversion(ctx *ConversionContext) interface{}

	// Visit a parse tree produced by GobraParser#nonNamedType.
	VisitNonNamedType(ctx *NonNamedTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#operand.
	VisitOperand(ctx *OperandContext) interface{}

	// Visit a parse tree produced by GobraParser#literal.
	VisitLiteral(ctx *LiteralContext) interface{}

	// Visit a parse tree produced by GobraParser#integer.
	VisitInteger(ctx *IntegerContext) interface{}

	// Visit a parse tree produced by GobraParser#operandName.
	VisitOperandName(ctx *OperandNameContext) interface{}

	// Visit a parse tree produced by GobraParser#qualifiedIdent.
	VisitQualifiedIdent(ctx *QualifiedIdentContext) interface{}

	// Visit a parse tree produced by GobraParser#compositeLit.
	VisitCompositeLit(ctx *CompositeLitContext) interface{}

	// Visit a parse tree produced by GobraParser#literalValue.
	VisitLiteralValue(ctx *LiteralValueContext) interface{}

	// Visit a parse tree produced by GobraParser#elementList.
	VisitElementList(ctx *ElementListContext) interface{}

	// Visit a parse tree produced by GobraParser#keyedElement.
	VisitKeyedElement(ctx *KeyedElementContext) interface{}

	// Visit a parse tree produced by GobraParser#key.
	VisitKey(ctx *KeyContext) interface{}

	// Visit a parse tree produced by GobraParser#element.
	VisitElement(ctx *ElementContext) interface{}

	// Visit a parse tree produced by GobraParser#structType.
	VisitStructType(ctx *StructTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#string_.
	VisitString_(ctx *String_Context) interface{}

	// Visit a parse tree produced by GobraParser#embeddedField.
	VisitEmbeddedField(ctx *EmbeddedFieldContext) interface{}

	// Visit a parse tree produced by GobraParser#index.
	VisitIndex(ctx *IndexContext) interface{}

	// Visit a parse tree produced by GobraParser#typeAssertion.
	VisitTypeAssertion(ctx *TypeAssertionContext) interface{}

	// Visit a parse tree produced by GobraParser#arguments.
	VisitArguments(ctx *ArgumentsContext) interface{}

	// Visit a parse tree produced by GobraParser#methodExpr.
	VisitMethodExpr(ctx *MethodExprContext) interface{}

	// Visit a parse tree produced by GobraParser#receiverType.
	VisitReceiverType(ctx *ReceiverTypeContext) interface{}

	// Visit a parse tree produced by GobraParser#eos.
	VisitEos(ctx *EosContext) interface{}
}
