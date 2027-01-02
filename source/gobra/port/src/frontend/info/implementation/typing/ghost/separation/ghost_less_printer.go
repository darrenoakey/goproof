// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/ghost/separation/GhostLessPrinter.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package separation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/info/implementation/property"
	sb "gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// ghostPrinterOverrides lists the DefaultPrettyPrinter methods for which GhostLessPrinter and
// GoifyingPrinter need virtual dispatch: whenever an inherited method calls one of these, the
// call has to reach the subclass, as it does in Scala.
type ghostPrinterOverrides interface {
	ShowId(ast.PIdnNode) sb.Doc
	ShowMember(ast.PMember) sb.Doc
	ShowFunctionLit(*ast.PFunctionLit) sb.Doc
	ShowStmt(ast.PStatement) sb.Doc
	ShowExpr(ast.PExpression) sb.Doc
	ShowType(ast.PType) sb.Doc
	ShowSpec(ast.PSpecification) sb.Doc
	ShowBodyParameterInfo(*ast.PBodyParameterInfo) sb.Doc
}

var (
	_ ghostPrinterOverrides = (*GhostLessPrinter)(nil)
	_ ghostPrinterOverrides = (*GoifyingPrinter)(nil)
)

// newGhostPrinterBase binds the two printers to the superclass with recursive dispatch.
func newGhostPrinterBase(self ghostPrinterOverrides) *ast.DefaultPrettyPrinterBase {
	return ast.NewOverridingPrettyPrinterBase(self)
}

// GhostLessPrinter mirrors `class GhostLessPrinter(classifier) extends DefaultPrettyPrinter`.
// `super.showX` is p.DefaultPrettyPrinterBase.ShowX.
type GhostLessPrinter struct {
	*ast.DefaultPrettyPrinterBase
	classifier GhostClassifier
    scopedSourceTyping bool
}

func NewGhostLessPrinter(classifier GhostClassifier) *GhostLessPrinter {
	p := &GhostLessPrinter{classifier: classifier}
	p.DefaultPrettyPrinterBase = newGhostPrinterBase(p)
	return p
}

func (p *GhostLessPrinter) ShowMember(mem ast.PMember) sb.Doc {
	switch m := mem.(type) {
	case *ast.PMethodDecl:
		return p.DefaultPrettyPrinterBase.ShowMember(&ast.PMethodDecl{
			Id:       m.Id,
			Receiver: m.Receiver,
			Args:     m.Args.Filter(func(para ast.PParameter) bool { return !p.classifier.IsParamGhost(para) }),
			Result:   p.filterResult(m.Result),
			Spec:     ast.NewEmptyPFunctionSpec(),
			Body:     eraseBodyParameterInfo(m.Body),
		})
	case *ast.PFunctionDecl:
		return p.DefaultPrettyPrinterBase.ShowMember(&ast.PFunctionDecl{
			Id:     m.Id,
			Args:   m.Args.Filter(func(para ast.PParameter) bool { return !p.classifier.IsParamGhost(para) }),
			Result: p.filterResult(m.Result),
			Spec:   ast.NewEmptyPFunctionSpec(),
			Body:   eraseBodyParameterInfo(m.Body),
		})
	}
	if p.classifier.IsMemberGhost(mem) {
		return sb.EmptyDoc()
	}
	return p.DefaultPrettyPrinterBase.ShowMember(mem)
}

// eraseBodyParameterInfo mirrors `body.map(b => (PBodyParameterInfo(Vector.empty), b._2))`.
func eraseBodyParameterInfo(body ast.SourceAstOption[*ast.SourceBodyPair]) ast.SourceAstOption[*ast.SourceBodyPair] {
	if body.IsDefined() {
		return ast.NewSourceAstSome(ast.NewSourceBodyPair(ast.Init(&ast.PBodyParameterInfo{ShareableParameters: ast.EmptySourceShareableParametersVector()}),body.Get().Second()))
	}
	return body
}

func (p *GhostLessPrinter) filterParamList(paras []ast.PParameter) []ast.PParameter {
	actual, _ := partitionNodes(paras, func(para ast.PParameter) bool { return !p.classifier.IsParamGhost(para) })
	return actual
}

func (p *GhostLessPrinter) filterResult(res *ast.PResult) *ast.PResult {
	return &ast.PResult{Outs: res.Outs.Filter(func(para ast.PParameter) bool { return !p.classifier.IsParamGhost(para) })}
}

func (p *GhostLessPrinter) ShowStmt(stmt ast.PStatement) sb.Doc {
	switch n := stmt.(type) {
	case *ast.PForStmt:
		return p.DefaultPrettyPrinterBase.ShowStmt(&ast.PForStmt{
			Pre:  n.Pre,
			Cond: n.Cond,
			Post: n.Post,
			Spec: ast.Init(&ast.PLoopSpec{Invariants: ast.NewSourceLoopInvariantsVectorFromMapped(nil), TerminationMeasure: ast.NewSourceAstNone[ast.PTerminationMeasure]()}),
			Body: n.Body,
		})
	case *ast.PAssignment:
		single := property.StrictAssignMode(n.Left.Len(), n.Right.Len()) == property.Single
		return showGhostLessAssign(p, n.Right.Values(), n.Left.Values(), func(r []ast.PExpression, l []ast.PAssignee, _ []bool) ast.PStatement {
			right := n.Right // Multi/empty copies retain the original source Vector.
			var left ast.SourceAssigneeVector
			if single {
				right = ast.NewSourceAssignmentRightVectorFromBuilderResult(r)
				left = ast.NewSourceAssigneeVectorFromBuilderResult(l)
			} else {
				left = n.Left.FilterResult(l)
			}
			return ast.Init(&ast.PAssignment{Right: right, Left: left})
		})
	case *ast.PVarDecl:
		return showGhostLessAssign(p, n.Right.Values(), n.Left.Values(), func(r []ast.PExpression, l []ast.PDefLikeId, a []bool) ast.PStatement {
			// Multi/empty RHS is the source copy(right, ...), not a fresh Vector.
			// Single assignment subsequences instead flatMap their Right operands.
			right := n.Right
			if property.StrictAssignMode(n.Left.Len(), n.Right.Len()) == property.Single {
				right = ast.NewSourceVarDeclRightVectorFromFlatMapped(r)
			}
			var left ast.SourceDefLikeIDsVector
			if property.StrictAssignMode(n.Left.Len(), n.Right.Len()) == property.Single { left = ast.NewSourceDefLikeIDsVectorFromBuilderResult(l) } else { left = n.Left.FilterResult(l) }
			return ast.Init(&ast.PVarDecl{Typ: n.Typ, Right: right, Left: left, Addressable: ast.NewSourceAddressabilityVectorFromMapped(a)})
		})
	case *ast.PShortVarDecl:
		single := property.StrictAssignMode(n.Left.Len(), n.Right.Len()) == property.Single
		return showGhostLessAssign(p, n.Right.Values(), n.Left.Values(), func(r []ast.PExpression, l []ast.PUnkLikeId, a []bool) ast.PStatement {
			// Multi or empty-rhs copy keeps the original source Vector.
			right := n.Right
			var left ast.SourceUnkLikeIdVector
			if single {
				right = ast.NewSourceMeasureTupleVectorFromBuilderResult(r)
				left=ast.NewSourceUnkLikeIdVectorFromBuilderResult(l)
			} else { left=n.Left.FilterResult(l) }
			return ast.Init(&ast.PShortVarDecl{Right: right, Left: left, Addressable: ast.NewSourceAddressabilityVectorFromMapped(a)})
		})
	case *ast.PReturn:
		gt := p.classifier.ExpectedReturnGhostTyping(n)
        if p.scopedSourceTyping {
            aRight:=sourceGhostPrinterSelect(n.Exps,gt,false)
            return p.DefaultPrettyPrinterBase.ShowStmt(ast.Init(&ast.PReturn{Exps:aRight}))
        }
		aRight, _ := splitByGhostTyping(n.Exps.Values(), gt)
		return p.DefaultPrettyPrinterBase.ShowStmt(&ast.PReturn{Exps: ast.NewSourceMeasureTupleVectorFromMapped(aRight)})
	// The two statements that are a PProofAnnotation.
	case *ast.POutline:
		return p.ShowStmt(n.Body)
	case *ast.PClosureImplProof:
		return p.GhostToken()
	}
	if p.classifier.IsStmtGhost(stmt) {
		return p.GhostToken()
	}
	return p.DefaultPrettyPrinterBase.ShowStmt(stmt)
}

// ghostLessAssignPart is one `(Option[PExpression], Option[N])` of showAssign. Parts that keep
// neither side are never built, so right is always present.
type ghostLessAssignPart[N ast.PNode] struct {
	right    ast.PExpression
	left     N
	keepLeft bool
}

// showGhostLessAssign mirrors showAssign: it filters and shows assignment, variable declaration,
// and short variable declaration statements by filtering their lhs and rhs. It is a function
// because it is generic in N.
func showGhostLessAssign[N ast.PNode](p *GhostLessPrinter, right []ast.PExpression, left []N, copyStmt func([]ast.PExpression, []N, []bool) ast.PStatement) sb.Doc {
	isGhost := func(l N) bool {
		switch n := any(l).(type) {
		case ast.PIdnNode:
			return p.classifier.IsIdGhost(n)
		case ast.PExpression:
			return p.classifier.IsExprGhost(n)
		}
		// N is instantiated with PAssignee, PDefLikeId and PUnkLikeId, whose instances are all
		// identifiers or expressions.
		util.Violation(fmt.Sprintf("expected an identifier or an expression, but got %v", l))
		panic("unreachable")
	}

	handleMultiOrEmptyRhs := func() sb.Doc {
		aLeft, _ := partitionNodes(left, func(l N) bool { return !isGhost(l) })
		if len(aLeft) != 0 {
			return p.DefaultPrettyPrinterBase.ShowStmt(copyStmt(right, aLeft, make([]bool, len(aLeft))))
		}
		// no variables are left on the left-hand side. However, non-ghost non-pure right-hand
		// side expressions should be kept:
		nonGhostRhs, _ := partitionNodes(right, func(r ast.PExpression) bool {
			return !p.classifier.IsExprGhost(r) && !p.classifier.IsExprPure(r)
		})
		if len(nonGhostRhs) == 0 {
			return p.GhostToken()
		}
		// directly call ShowExpr instead of wrapping it in a PExpressionStmt or PSeq to avoid
		// kiama's node-not-in-tree errors:
		return sb.Ssep(mapToDocs(nonGhostRhs, p.ShowExpr), sb.Line())
	}

	switch mode := property.StrictAssignMode(len(left), len(right)); {
	case mode == property.Single:
		// we have to distinguish for each pair of elements from left and right whether they remain
		// the original operation (i.e. by calling copyStmt) or whether the left-hand side is
		// dropped. In the latter case, the right-hand side has to remain if it's not pure.
		var parts []ghostLessAssignPart[N]
		for i, r := range right {
			switch l := left[i]; {
			case !isGhost(l):
				// lhs is not ghost -> keep them as is
				parts = append(parts, ghostLessAssignPart[N]{right: r, left: l, keepLeft: true})
			case !p.classifier.IsExprGhost(r) && !p.classifier.IsExprPure(r):
				// lhs is ghost, rhs is not ghost and not pure -> keep only rhs
				parts = append(parts, ghostLessAssignPart[N]{right: r})
			}
			// otherwise, lhs is ghost and rhs is ghost or pure -> lhs and rhs can be erased
		}

		// group parts by their structure to combine as many parts as possible into a single
		// statement. This is multispan: maximal runs of parts with equal keepLeft.
		var docs []sb.Doc
		for start := 0; start < len(parts); {
			end := start
			var aRight []ast.PExpression
			var aLeft []N
			for ; end < len(parts) && parts[end].keepLeft == parts[start].keepLeft; end++ {
				aRight = append(aRight, parts[end].right)
				if parts[end].keepLeft {
					aLeft = append(aLeft, parts[end].left)
				}
			}
			if parts[start].keepLeft {
				docs = append(docs, p.DefaultPrettyPrinterBase.ShowStmt(copyStmt(aRight, aLeft, make([]bool, len(aLeft)))))
			} else {
				// directly call ShowExpr instead of wrapping it in a PExpressionStmt or PSeq to
				// avoid kiama's node-not-in-tree errors:
				docs = append(docs, mapToDocs(aRight, p.ShowExpr)...)
			}
			start = end
		}
		// line-separate the created docs:
		return sb.Ssep(docs, sb.Line())

	case mode == property.Multi, len(right) == 0:
		// Multi, or Variadic and Error with an empty right-hand side
		return handleMultiOrEmptyRhs()
	}
	return p.errorMsg()
}

func (p *GhostLessPrinter) ShowExpr(expr ast.PExpression) sb.Doc {
	switch n := expr.(type) {
	// invokes of ghost functions and methods should not be printed
	case *ast.PInvoke:
		if e, ok := n.Base.(ast.PExpression); ok && p.classifier.IsExprGhost(e) {
			return p.GhostToken()
		}
		if t, ok := n.Base.(ast.PType); ok && p.classifier.IsTypeGhost(t) {
			return p.GhostToken()
		}
		gt := p.classifier.ExpectedArgGhostTyping(n)
        if p.scopedSourceTyping {
            aArgs:=sourceGhostPrinterSelect(n.Args,gt,false)
            return p.DefaultPrettyPrinterBase.ShowExpr(ast.NewPInvoke(n.Base,aArgs,ast.NewSourceAstNone[*ast.PClosureSpecInstance](),n.Reveal))
        }
		aArgs, _ := splitByGhostTyping(n.Args.Values(), gt)
		return p.DefaultPrettyPrinterBase.ShowExpr(ast.NewPInvoke(n.Base, ast.NewSourceInvokeArgsVectorFromMapped(aArgs), ast.NewSourceAstNone[*ast.PClosureSpecInstance](), n.Reveal))

	case *ast.PFunctionLit:
		return p.DefaultPrettyPrinterBase.ShowMisc(&ast.PClosureDecl{
			Args:   n.Decl.Args.Filter(func(para ast.PParameter) bool { return !p.classifier.IsParamGhost(para) }),
			Result: p.filterResult(n.Decl.Result),
			Spec:   ast.NewEmptyPFunctionSpec(),
			Body:   eraseBodyParameterInfo(n.Decl.Body),
		})

	// note that PLet, the remaining expression that is a PProofAnnotation, is a ghost expression
	// and is thus erased by the case below
	case *ast.PUnfolding:
		return p.ShowExpr(n.Op)
	case *ast.PAsserting:
		return p.ShowExpr(n.Op)
	}
	if p.classifier.IsExprGhost(expr) {
		return p.GhostToken()
	}
	return p.DefaultPrettyPrinterBase.ShowExpr(expr)
}

func (p *GhostLessPrinter) ShowType(typ ast.PType) sb.Doc {
	switch t := typ.(type) {
	case *ast.PStructType:
		clauses := t.Clauses.Filter(func(c ast.PStructClause) bool { return !p.classifier.IsStructClauseGhost(c) })
		return p.DefaultPrettyPrinterBase.ShowType(ast.Init(&ast.PStructType{Clauses: clauses}))
	case *ast.PInterfaceType:
		embedded := t.Embedded.Filter(func(c *ast.PInterfaceName) bool { return !p.classifier.IsInterfaceClauseGhost(c) })
		methSpecs := t.MethSpecs.Filter(func(c *ast.PMethodSig) bool { return !p.classifier.IsInterfaceClauseGhost(c) })
		predSpecs := t.PredSpecs.Filter(func(c *ast.PMPredicateSig) bool { return !p.classifier.IsInterfaceClauseGhost(c) })
		return p.DefaultPrettyPrinterBase.ShowType(&ast.PInterfaceType{
			Embedded:  embedded,
			MethSpecs: methSpecs,
			PredSpecs: predSpecs,
		})
	}
	return p.DefaultPrettyPrinterBase.ShowType(typ)
}

func (p *GhostLessPrinter) GhostToken() sb.Doc { return sb.EmptyDoc() }

func (p *GhostLessPrinter) errorMsg() sb.Doc {
	util.Violation("GhostLessPrinter has to be run after the type check")
	panic("unreachable")
}

// Helpers shared by GhostLessPrinter and GoifyingPrinter.

// partitionNodes mirrors Vector.partition.
func partitionNodes[T any](nodes []T, pred func(T) bool) (yes, no []T) {
	for _, n := range nodes {
		if pred(n) {
			yes = append(yes, n)
		} else {
			no = append(no, n)
		}
	}
	return yes, no
}

// splitByGhostTyping splits `exprs.zip(gt.toTuple)` into the actual and the ghost expressions.
// Like zip, it drops the expressions beyond the shorter of the two.
func splitByGhostTyping(exprs []ast.PExpression, gt GhostType) (actual, ghost []ast.PExpression) {
	tuple := gt.ToTuple()
	for i := range min(len(exprs), len(tuple)) {
		if tuple[i] {
			ghost = append(ghost, exprs[i])
		} else {
			actual = append(actual, exprs[i])
		}
	}
	return actual, ghost
}

// partitionStructClauses returns the actual and the ghost clauses.
func partitionStructClauses(classifier GhostClassifier, cl ast.SourceStructClausesVector) (actual, ghost ast.SourceStructClausesVector) {
	return cl.Partition(func(c ast.PStructClause) bool { return !classifier.IsStructClauseGhost(c) })
}

// partitionInterfaceClauses returns the actual and the ghost clauses.
func partitionInterfaceClauses[T ast.PInterfaceClause](classifier GhostClassifier, cl []T) (actual, ghost []T) {
	return partitionNodes(cl, func(c T) bool { return !classifier.IsInterfaceClauseGhost(c) })
}

func mapToDocs[T any](nodes []T, show func(T) sb.Doc) []sb.Doc {
	docs := make([]sb.Doc, len(nodes))
	for i, n := range nodes {
		docs[i] = show(n)
	}
	return docs
}
