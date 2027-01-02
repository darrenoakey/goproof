// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/ghost/separation/GoifyingPrinter.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package separation

import (
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/info/implementation/property"
	sb "gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// DeclarationSpec is the whole spec of a function or method which needs goification.
type DeclarationSpec struct {
	GhostParams  ast.SourceParameterVector
	GhostResults ast.SourceParameterVector
	Spec         *ast.PFunctionSpec
}

// GoifyingTypeInfo is the part of TypeInfoImpl that GoifyingPrinter uses. Package frontend/info
// imports this package, so neither its TypeInfoImpl nor its GoTree can be named here;
// *sb.Tree[ast.PNode] is the type GoTree is an alias of.
type GoifyingTypeInfo interface {
	GhostClassifier
	Tree() *sb.Tree[ast.PNode]
}

// GoifyingPrinter mirrors `class GoifyingPrinter(info) extends DefaultPrettyPrinter`.
// `super.showX` is p.DefaultPrettyPrinterBase.ShowX.
type GoifyingPrinter struct {
	*ast.DefaultPrettyPrinterBase
	info       GoifyingTypeInfo
	classifier GhostClassifier
	// isInGoifiedScope determines if the current node is already in Goified scope.
	isInGoifiedScope *sb.CachedAttribute[ast.PNode, bool]
	// Non-nil only during the synchronous dormant scoped renderer.
	scopedWithinGoifiedScope func(ast.PNode) bool
}

func NewGoifyingPrinter(info GoifyingTypeInfo) *GoifyingPrinter {
	p := &GoifyingPrinter{info: info, classifier: info}
	p.DefaultPrettyPrinterBase = newGhostPrinterBase(p)
	p.isInGoifiedScope = sb.DownDefault[ast.PNode, bool](sb.NewDecorators[ast.PNode](info.Tree()),
		func() bool { return false },
		func(n ast.PNode) (isGoified, defined bool) {
			switch m := n.(type) {
			case *ast.PFPredicateDecl, *ast.PMPredicateDecl, *ast.PClosureSpecDecl, *ast.PFunctionSpec,
				ast.PGhostStatement, *ast.PUnfolding, *ast.PAsserting:
				return true, true
			case ast.PMember:
				return p.classifier.IsMemberGhost(m), true
			case ast.PStatement:
				return p.classifier.IsStmtGhost(m), true
			}
			return false, false
		})
	return p
}

// IsWithinGoifiedScope panics for nodes that are not in the tree, as Kiama's tree.parent does.
func (p *GoifyingPrinter) IsWithinGoifiedScope(n ast.PNode) bool {
	if p.scopedWithinGoifiedScope != nil {
		return p.scopedWithinGoifiedScope(n)
	}
	tree := p.info.Tree()
	return tree.WhenContains(n, func() any {
		parents := tree.Parent().Apply(n)
		return len(parents) == 1 && p.isInGoifiedScope.Apply(parents[0])
	}).(bool)
}

// Keywords used in Goified files.
const (
	goifiedGhostParameters      = "ghost-parameters:"
	goifiedGhostResults         = "ghost-results:"
	goifiedAddressableVariables = "addressable:"
	goifiedWithKeyword          = "with:"
	goifiedUnfoldingKeyword     = "unfolding:"
	goifiedAssertingKeyword     = "asserting:"
)

func specComment() sb.Doc { return sb.Text("//@") }

func blockSpecComment(doc sb.Doc) sb.Doc {
	return sb.Text("/*@").Concat(sb.Line()).Concat(doc).Concat(sb.Line()).Concat(sb.Text("@*/"))
}

func inlinedSpecComment(doc sb.Doc) sb.Doc {
	return sb.Text("/*@").Append(doc).Append(sb.Text("@*/"))
}

func withPrefix[T any](vec []T) sb.Doc {
	if len(vec) == 0 {
		return sb.EmptyDoc()
	}
	return sb.Space().Concat(sb.Text(goifiedWithKeyword))
}

// docIf mirrors `if (cond) show else emptyDoc`.
func docIf(cond bool, show func() sb.Doc) sb.Doc {
	if cond {
		return show()
	}
	return sb.EmptyDoc()
}

// Helper methods to get the parameters and results filtered (without ghost) and also only ghost.

func (p *GoifyingPrinter) getActualParams(paras ast.SourceParameterVector) ast.SourceParameterVector {
	return paras.Filter(func(para ast.PParameter) bool { return !p.classifier.IsParamGhost(para) })
}

func (p *GoifyingPrinter) getGhostParams(paras ast.SourceParameterVector) ast.SourceParameterVector {
	// Scala's asInstanceOf[Vector[PExplicitGhostParameter]] is erased here.
	// The filtered cell is retained; element casts happen at map(_.actual).
	return paras.Filter(p.classifier.IsParamGhost)
}

func (p *GoifyingPrinter) getActualResult(res *ast.PResult) *ast.PResult {
	return &ast.PResult{Outs: res.Outs.Filter(func(para ast.PParameter) bool { return !p.classifier.IsParamGhost(para) })}
}

// ShowSpec shows the Goified version of the function / method specification.
func (p *GoifyingPrinter) ShowSpec(spec ast.PSpecification) sb.Doc {
	commented := func(doc sb.Doc) sb.Doc { return specComment().Append(doc) }
	commentedIf := func(cond bool, show func() sb.Doc) sb.Doc {
		return docIf(cond, func() sb.Doc { return commented(show()) })
	}
	showMeasure := func(m ast.PTerminationMeasure) sb.Doc {
		return commented(p.ShowTerminationMeasure(m)).Concat(sb.Line())
	}

	switch n := spec.(type) {
	case *ast.PFunctionSpec:
		return commentedIf(n.IsAtomic, p.ShowAtomic).
			Concat(commentedIf(n.IsPure, p.ShowPure)).
			Concat(commentedIf(n.IsOpaque, p.ShowOpaque)).
			Concat(commentedIf(n.OpensInvs, p.ShowOpensInvs)).
			Concat(commentedIf(n.IsTrusted, p.ShowTrusted)).
			Concat(commentedIf(n.MayBeUsedInInit, p.ShowMayInit)).
			Concat(sb.Hcat(mapToDocs(n.Clauses.Values(), func(c ast.PFunctionSpecClause) sb.Doc {
				return commented(p.ShowSpecClause(c)).Concat(sb.Line())
			}))).
			Concat(sb.Hcat(mapToDocs(n.TerminationMeasures.Values(), showMeasure))).
			Concat(specComment()).Append(p.ShowBackendAnnotations(n.BackendAnnotations.Values())).Concat(sb.Line())

	case *ast.PLoopSpec:
		return sb.Hcat(mapToDocs(n.Invariants.Values(), func(inv ast.PExpression) sb.Doc {
			return commented(p.ShowInv(inv)).Concat(sb.Line())
		})).Concat(docIf(n.TerminationMeasure.IsDefined(), func() sb.Doc { return showMeasure(n.TerminationMeasure.Get()) }))
	}
	util.Violation("expected a function or loop specification")
	panic("unreachable")
}

// ShowDeclarationSpec shows the ghost parameters, the ghost results and the Goified version
// of the function / method specification.
func (p *GoifyingPrinter) ShowDeclarationSpec(spec DeclarationSpec) sb.Doc {
	showGhostParams := func(keyword string, params ast.SourceParameterVector) sb.Doc {
		return docIf(params.Len() != 0, func() sb.Doc {
			// Scala evaluates the whole map(_.actual) before showing the list.
			actual := make([]ast.PParameter, 0, params.Len())
			for _, para := range params.Values() {
				actual = append(actual, para.(*ast.PExplicitGhostParameter).Actual)
			}
			mapped := ast.NewSourceResultOutsVectorFromMapped(actual)
			return specComment().Append(sb.Text(keyword)).
				Append(ast.ShowParameterList(p.DefaultPrettyPrinterBase, mapped.Values())).
				Concat(sb.Line())
		})
	}
	return showGhostParams(goifiedGhostParameters, spec.GhostParams).
		Concat(showGhostParams(goifiedGhostResults, spec.GhostResults)).
		Concat(p.ShowSpec(spec.Spec))
}

// ShowAddressableVars shows a list of addressable variables.
func (p *GoifyingPrinter) ShowAddressableVars(vars []ast.PIdnNode, prefix sb.Doc) sb.Doc {
	return docIf(len(vars) != 0, func() sb.Doc {
		return prefix.Append(sb.Text(goifiedAddressableVariables)).Append(ast.ShowList(vars, p.ShowId))
	})
}

// ShowMember shows the Goified version of a program member.
func (p *GoifyingPrinter) ShowMember(mem ast.PMember) sb.Doc {
	if p.IsWithinGoifiedScope(mem) {
		return p.DefaultPrettyPrinterBase.ShowMember(mem)
	}
	if p.classifier.IsMemberGhost(mem) {
		return blockSpecComment(p.DefaultPrettyPrinterBase.ShowMember(mem))
	}

	switch m := mem.(type) {
	case *ast.PMethodDecl:
		return p.ShowDeclarationSpec(DeclarationSpec{p.getGhostParams(m.Args), p.getGhostParams(m.Result.Outs), m.Spec}).
			Concat(p.DefaultPrettyPrinterBase.ShowMember(&ast.PMethodDecl{
				Id:       m.Id,
				Receiver: m.Receiver,
				Args:     p.getActualParams(m.Args),
				Result:   p.getActualResult(m.Result),
				Spec:     ast.NewEmptyPFunctionSpec(),
				Body:     m.Body,
			}))
	case *ast.PFunctionDecl:
		return p.ShowDeclarationSpec(DeclarationSpec{p.getGhostParams(m.Args), p.getGhostParams(m.Result.Outs), m.Spec}).
			Concat(p.DefaultPrettyPrinterBase.ShowMember(&ast.PFunctionDecl{
				Id:     m.Id,
				Args:   p.getActualParams(m.Args),
				Result: p.getActualResult(m.Result),
				Spec:   ast.NewEmptyPFunctionSpec(),
				Body:   m.Body,
			}))
	case *ast.PFPredicateDecl, *ast.PMPredicateDecl, *ast.PClosureSpecDecl:
		return blockSpecComment(p.DefaultPrettyPrinterBase.ShowMember(mem))
	}
	return p.DefaultPrettyPrinterBase.ShowMember(mem)
}

func (p *GoifyingPrinter) ShowBodyParameterInfo(info *ast.PBodyParameterInfo) sb.Doc {
	return docIf(info.ShareableParameters.Len() != 0, func() sb.Doc {
		return specComment().Append(sb.Text(util.ShareParameterKeyword)).
			Append(ast.ShowIdList(p.DefaultPrettyPrinterBase, info.ShareableParameters.Values())).Concat(sb.Line())
	})
}

// ShowGhostStmt shows a ghost statement in the goified version with a given prefix.
func (p *GoifyingPrinter) ShowGhostStmt(stmt ast.PStatement, prefix sb.Doc) sb.Doc {
	switch stmt.(type) {
	case *ast.PClosureImplProof, *ast.PExplicitGhostStatement:
		return blockSpecComment(prefix.Append(p.DefaultPrettyPrinterBase.ShowStmt(stmt)))
	}
	return specComment().Concat(prefix).Append(p.DefaultPrettyPrinterBase.ShowStmt(stmt))
}

func (p *GoifyingPrinter) ShowGhostExprList(exprs []ast.PExpression, prefix sb.Doc) sb.Doc {
	return specComment().Concat(prefix).Append(ast.ShowList(exprs, p.ShowExpr))
}

func (p *GoifyingPrinter) ShowStmt(stmt ast.PStatement) sb.Doc {
	if p.IsWithinGoifiedScope(stmt) {
		return p.DefaultPrettyPrinterBase.ShowStmt(stmt)
	}
	if p.classifier.IsStmtGhost(stmt) {
		return p.ShowGhostStmt(stmt, sb.EmptyDoc())
	}

	switch n := stmt.(type) {
	case *ast.PAssignment:
		return p.showAssignment(n)
	case *ast.PShortVarDecl:
		return p.showShortVarDecl(n)
	case *ast.PReturn:
		gt := p.classifier.ExpectedReturnGhostTyping(n)
        if p.scopedWithinGoifiedScope!=nil {
            // Original two independent zip/filter/map expressions.
            aRight:=sourceGhostPrinterSelect(n.Exps,gt,false)
            ghostRight:=sourceGhostPrinterSelect(n.Exps,gt,true)
            return docIf(aRight.Len()!=0,func()sb.Doc{
                return p.DefaultPrettyPrinterBase.ShowStmt(ast.Init(&ast.PReturn{Exps:aRight}))
            }).Concat(docIf(ghostRight.Len()!=0,func()sb.Doc{
                return p.ShowGhostExprList(ghostRight.Values(),withPrefix(ghostRight.Values()))
            }))
        }
		aRight, ghostRight := splitByGhostTyping(n.Exps.Values(), gt)
		actual := ast.NewSourceMeasureTupleVectorFromMapped(aRight)
		return docIf(actual.Len() != 0, func() sb.Doc {
			return p.DefaultPrettyPrinterBase.ShowStmt(&ast.PReturn{Exps: actual})
		}).Concat(docIf(len(ghostRight) != 0, func() sb.Doc {
			return p.ShowGhostExprList(ghostRight, withPrefix(ghostRight))
		}))
	// The two statements that are a PProofAnnotation.
	case *ast.POutline:
		return p.ShowSpec(n.Spec).Concat(specComment()).Concat(sb.Text("outline (")).Concat(sb.Line()).
			Concat(p.ShowStmt(n.Body)).Concat(sb.Line()).Concat(specComment()).Concat(sb.Text(")")).Concat(sb.Line())
	case *ast.PClosureImplProof:
		return blockSpecComment(sb.Text("proof").Append(p.ShowExpr(n.Impl)).
			Concat(p.Block(sb.Ssep(mapToDocs(n.Block.Stmts.Values(), p.ShowStmt), sb.Line()))))
	}
	return p.DefaultPrettyPrinterBase.ShowStmt(stmt)
}

// showAssignment mirrors the PAssignment case of showStmt.
func (p *GoifyingPrinter) showAssignment(n *ast.PAssignment) sb.Doc {
	var aRight, ghostRight []ast.PExpression
	var aRightVector, ghostRightVector ast.SourceAssignmentRightVector
	var aLeft, ghostLeft []ast.PAssignee
	var aLeftVector, ghostLeftVector ast.SourceAssigneeVector

	switch property.StrictAssignMode(n.Left.Len(), n.Right.Len()) {
	case property.Single:
		// Two independent zip/filter/unzip passes in Scala source order.
		for i := range min(n.Left.Len(), n.Right.Len()) {
			l := n.Left.At(i)
			if !p.classifier.IsExprGhost(l) {
				aRight, aLeft = append(aRight, n.Right.At(i)), append(aLeft, l)
			}
		}
		aRightVector = ast.NewSourceAssignmentRightVectorFromBuilderResult(aRight)
		aLeftVector = ast.NewSourceAssigneeVectorFromBuilderResult(aLeft)
		for i := range min(n.Left.Len(), n.Right.Len()) {
			l := n.Left.At(i)
			if p.classifier.IsExprGhost(l) {
				ghostRight, ghostLeft = append(ghostRight, n.Right.At(i)), append(ghostLeft, l)
			}
		}
		ghostRightVector = ast.NewSourceAssignmentRightVectorFromBuilderResult(ghostRight)
		ghostLeftVector = ast.NewSourceAssigneeVectorFromBuilderResult(ghostLeft)
	case property.Multi:
		aLeft, ghostLeft = partitionNodes(n.Left.Values(), func(l ast.PAssignee) bool { return !p.classifier.IsExprGhost(l) })
		aLeftVector = ast.NewSourceAssigneeVectorFromBuilderResult(aLeft)
		ghostLeftVector = ast.NewSourceAssigneeVectorFromBuilderResult(ghostLeft)
		aRight, ghostRight = partitionNodes(n.Right.Values(), func(r ast.PExpression) bool { return !p.classifier.IsExprGhost(r) })
		aRightVector = ast.NewSourceAssignmentRightVectorFromBuilderResult(aRight)
		ghostRightVector = ast.NewSourceAssignmentRightVectorFromBuilderResult(ghostRight)
	default:
		return p.errorMsg()
	}

	return docIf(len(aLeft) != 0, func() sb.Doc {
		return p.DefaultPrettyPrinterBase.ShowStmt(&ast.PAssignment{Right: aRightVector, Left: aLeftVector})
	}).Concat(docIf(len(ghostLeft) != 0, func() sb.Doc {
		return p.ShowGhostStmt(&ast.PAssignment{Right: ghostRightVector, Left: ghostLeftVector}, withPrefix(aLeft))
	}))
}

// showShortVarDecl mirrors the PShortVarDecl case of showStmt.
func (p *GoifyingPrinter) showShortVarDecl(n *ast.PShortVarDecl) sb.Doc {
	var aRight, ghostRight []ast.PExpression
	var actual, ghosts ast.SourceMeasureTupleVector
	var aLeft, ghostLeft []ast.PUnkLikeId
	var aLeftVector, ghostLeftVector ast.SourceUnkLikeIdVector
	var ghostAddressableVector ast.SourceAddressabilityVector

	var aAddressableVars []ast.PIdnNode
	var ghostAddressable []bool
	collectActualAddressable := func(requireAddressable bool) {
		for i := range min(n.Left.Len(), n.Addressable.Len()) {
			if !p.classifier.IsIdGhost(n.Left.At(i)) && (!requireAddressable || n.Addressable.At(i)) {
				aAddressableVars = append(aAddressableVars, n.Left.At(i))
			}
		}
	}
	collectGhostAddressable := func() {
		for i := range min(n.Left.Len(), n.Addressable.Len()) {
			if p.classifier.IsIdGhost(n.Left.At(i)) {
				ghostAddressable = append(ghostAddressable, n.Addressable.At(i))
			}
		}
	}

	switch property.StrictAssignMode(n.Left.Len(), n.Right.Len()) {
	case property.Single:
		// Four independent strict filters: actual pairs, actual addressables,
		// ghost pairs, then ghost addressability flags.
		for i := range min(n.Left.Len(), n.Right.Len()) {
			l := n.Left.At(i)
			if !p.classifier.IsIdGhost(l) {
				aRight, aLeft = append(aRight, n.Right.At(i)), append(aLeft, l)
			}
		}
		actual = ast.NewSourceMeasureTupleVectorFromBuilderResult(aRight)
		aLeftVector = ast.NewSourceUnkLikeIdVectorFromBuilderResult(aLeft)
		collectActualAddressable(true)
		for i := range min(n.Left.Len(), n.Right.Len()) {
			l := n.Left.At(i)
			if p.classifier.IsIdGhost(l) {
				ghostRight, ghostLeft = append(ghostRight, n.Right.At(i)), append(ghostLeft, l)
			}
		}
		ghosts = ast.NewSourceMeasureTupleVectorFromBuilderResult(ghostRight)
		ghostLeftVector = ast.NewSourceUnkLikeIdVectorFromBuilderResult(ghostLeft)
		collectGhostAddressable()
		ghostAddressableVector=ast.NewSourceAddressabilityVectorFromMapped(ghostAddressable)
	case property.Multi:
		aLeft, ghostLeft = partitionNodes(n.Left.Values(), func(l ast.PUnkLikeId) bool { return !p.classifier.IsIdGhost(l) })
		aLeftVector = ast.NewSourceUnkLikeIdVectorFromBuilderResult(aLeft)
		ghostLeftVector = ast.NewSourceUnkLikeIdVectorFromBuilderResult(ghostLeft)
		aRight, ghostRight = partitionNodes(n.Right.Values(), func(r ast.PExpression) bool { return !p.classifier.IsExprGhost(r) })
		actual = ast.NewSourceMeasureTupleVectorFromBuilderResult(aRight)
		ghosts = ast.NewSourceMeasureTupleVectorFromBuilderResult(ghostRight)
		// Multi mode intentionally does not test the addressable flag.
		collectActualAddressable(false)
		collectGhostAddressable()
		ghostAddressableVector=ast.NewSourceAddressabilityVectorFromMapped(ghostAddressable)
	default:
		return p.errorMsg()
	}

	prefix := sb.Text(";")
	if len(ghostLeft) == 0 {
		prefix = specComment()
	}

	return docIf(len(aLeft) != 0, func() sb.Doc {
		return p.DefaultPrettyPrinterBase.ShowStmt(&ast.PShortVarDecl{Right: actual, Left: aLeftVector, Addressable: ast.NewSourceAddressabilityVectorFromMapped(make([]bool, len(aLeft)))})
	}).Concat(docIf(len(ghostLeft) != 0, func() sb.Doc {
		return p.ShowGhostStmt(&ast.PShortVarDecl{Right: ghosts, Left: ghostLeftVector, Addressable: ghostAddressableVector}, withPrefix(aLeft))
	})).Append(p.ShowAddressableVars(aAddressableVars, prefix))
}

func (p *GoifyingPrinter) ShowExpr(expr ast.PExpression) sb.Doc {
	if p.IsWithinGoifiedScope(expr) {
		return p.DefaultPrettyPrinterBase.ShowExpr(expr)
	}

	switch n := expr.(type) {
	case *ast.PInvoke:
		gt := p.classifier.ExpectedArgGhostTyping(n)
        if p.scopedWithinGoifiedScope!=nil {
            aArgs:=sourceGhostPrinterSelect(n.Args,gt,false)
            ghostArgs:=sourceGhostPrinterSelect(n.Args,gt,true)
            return p.DefaultPrettyPrinterBase.ShowExpr(ast.NewPInvoke(n.Base,aArgs,n.Spec,n.Reveal)).
                Concat(docIf(n.Spec.IsDefined(),func()sb.Doc{
                    return sb.EmptyDoc().Append(inlinedSpecComment(sb.Text("as").Append(p.ShowMisc(n.Spec.Get()))))
                })).
                Concat(docIf(ghostArgs.Len()!=0,func()sb.Doc{
                    return sb.Space().Concat(inlinedSpecComment(sb.Text(goifiedWithKeyword).Append(ast.ShowList(ghostArgs.Values(),p.ShowExpr))))
                }))
        }
		aArgs, ghostArgs := splitByGhostTyping(n.Args.Values(), gt)
		// As upstream, the copy keeps the closure spec, which super.showExpr prints as well.
		return p.DefaultPrettyPrinterBase.ShowExpr(ast.NewPInvoke(n.Base, ast.NewSourceInvokeArgsVectorFromMapped(aArgs), n.Spec, n.Reveal)).
			Concat(docIf(n.Spec.IsDefined(), func() sb.Doc {
				return sb.EmptyDoc().Append(inlinedSpecComment(sb.Text("as").Append(p.ShowMisc(n.Spec.Get()))))
			})).
			Concat(docIf(len(ghostArgs) != 0, func() sb.Doc {
				return sb.Space().Concat(inlinedSpecComment(sb.Text(goifiedWithKeyword).Append(ast.ShowList(ghostArgs, p.ShowExpr))))
			}))
	case *ast.PUnfolding:
		return sb.Parens(inlinedSpecComment(sb.Text(goifiedUnfoldingKeyword).Append(p.DefaultPrettyPrinterBase.ShowExpr(n.Pred))).
			Append(p.ShowExpr(n.Op)))
	case *ast.PAsserting:
		return sb.Parens(inlinedSpecComment(sb.Text(goifiedAssertingKeyword).Append(p.DefaultPrettyPrinterBase.ShowExpr(n.Ass))).
			Append(p.ShowExpr(n.Op)))
	}
	return p.DefaultPrettyPrinterBase.ShowExpr(expr)
}

// ShowGoifiedGhostType shows ghost types in the goified version. It is the overload
// `showGhostType(typ: PType)`; the inherited ShowGhostType is `showGhostType(typ: PGhostType)`.
func (p *GoifyingPrinter) ShowGoifiedGhostType(typ ast.PType) sb.Doc {
	return specComment().Append(p.DefaultPrettyPrinterBase.ShowType(typ))
}

func (p *GoifyingPrinter) ShowType(typ ast.PType) sb.Doc {
	switch t := typ.(type) {
	case *ast.PStructType:
		actualClauses, ghostClauses := partitionStructClauses(p.classifier, t.Clauses)
		return p.DefaultPrettyPrinterBase.ShowType(ast.Init(&ast.PStructType{Clauses: actualClauses})).
			Append(docIf(ghostClauses.Len() != 0, func() sb.Doc {
				return p.ShowGoifiedGhostType(ast.Init(&ast.PStructType{Clauses: ghostClauses}))
			}))

	case *ast.PInterfaceType:
		actualEmbedded, ghostEmbedded := t.Embedded.Partition(func(c *ast.PInterfaceName) bool { return !p.classifier.IsInterfaceClauseGhost(c) })
		actualMspecs, ghostMspecs := t.MethSpecs.Partition(func(c *ast.PMethodSig) bool { return !p.classifier.IsInterfaceClauseGhost(c) })
		actualPspecs, ghostPspecs := t.PredSpecs.Partition(func(c *ast.PMPredicateSig) bool { return !p.classifier.IsInterfaceClauseGhost(c) })

		lineComment := func(doc sb.Doc) sb.Doc { return specComment().Append(doc) }
		return sb.Text("interface").Append(p.Block(
			showActualInterfaceClauses(p, actualEmbedded.Values()).Concat(sb.Line()).
				Concat(showGhostInterfaceClauses(p, ghostEmbedded.Values(), lineComment)).
				Concat(showActualInterfaceClauses(p, actualMspecs.Values())).Concat(sb.Line()).
				Concat(showGhostInterfaceClauses(p, ghostMspecs.Values(), inlinedSpecComment)).
				Concat(showActualInterfaceClauses(p, actualPspecs.Values())).
				Concat(showGhostInterfaceClauses(p, ghostPspecs.Values(), lineComment))))
	}
	return p.DefaultPrettyPrinterBase.ShowType(typ)
}

func showActualInterfaceClauses[T ast.PInterfaceClause](p *GoifyingPrinter, clauses []T) sb.Doc {
	return sb.Ssep(mapToDocs(clauses, func(c T) sb.Doc { return p.ShowInterfaceClause(c) }), sb.Line())
}

func showGhostInterfaceClauses[T ast.PInterfaceClause](p *GoifyingPrinter, clauses []T, comment func(sb.Doc) sb.Doc) sb.Doc {
	return docIf(len(clauses) != 0, func() sb.Doc {
		return sb.Ssep(mapToDocs(clauses, func(c T) sb.Doc { return comment(p.ShowInterfaceClause(c)) }), sb.Line()).Concat(sb.Line())
	})
}

func (p *GoifyingPrinter) errorMsg() sb.Doc {
	util.Violation("GoifyingPrinter has to be run after the type check")
	panic("unreachable")
}
