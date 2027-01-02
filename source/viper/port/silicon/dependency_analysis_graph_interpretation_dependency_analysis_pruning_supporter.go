// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/graphInterpretation/DependencyAnalysisPruningSupporter.scala

package silicon

import (
	"fmt"
	"math"
	"os"
	"strconv"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DependencyAnalysisPruningSupporter is the class `DependencyAnalysisPruningSupporter(queries: FinalGraphInterpreter)`.
type DependencyAnalysisPruningSupporter struct {
	queries *FinalGraphInterpreter
}

// NewDependencyAnalysisPruningSupporter is the constructor of DependencyAnalysisPruningSupporter.
func NewDependencyAnalysisPruningSupporter(queries *FinalGraphInterpreter) *DependencyAnalysisPruningSupporter {
	return &DependencyAnalysisPruningSupporter{queries: queries}
}

// GetPrunedProgram prunes the program. That is, all statements and expressions that are not a crucial node are removed from the program.
// Nodes are matched by file name and line only: statements on the same line, and lines of equally named files in
// different folders, cannot be told apart.
func (s *DependencyAnalysisPruningSupporter) GetPrunedProgram(crucialNodes rt.Set[DependencyAnalysisNode], program *silver.Program) (*silver.Program, float64) {

	isCrucialExp := func(exp silver.Exp, crucialNodePositionStrings rt.Set[string]) bool {
		// TODO ake: currently we compare only lines not columns!
		return crucialNodePositionStrings.Contains(silver.DependencyAnalysisSourceInfoObj.ExtractPositionString(exp.Pos()))
	}

	isCrucialStmt := func(stmt silver.Stmt, crucialNodePositionStrings rt.Set[string]) bool {
		return crucialNodePositionStrings.Contains(silver.DependencyAnalysisSourceInfoObj.ExtractPositionString(stmt.Pos()))
	}

	crucialNodeSourceInfos := rt.SetOf(rt.Map1(crucialNodes.ToSeq(), func(n DependencyAnalysisNode) silver.DependencyAnalysisSourceInfo {
		return n.SourceInfo()
	})...)
	crucialNodePositionStrings := rt.SetOf(rt.Map1(crucialNodeSourceInfos.ToSeq(), func(si silver.DependencyAnalysisSourceInfo) string {
		return si.GetPositionString()
	})...)
	total := 0
	removed := 0
	nonDetermBoolCount := 0

	getNextNonDetermBool := func() string {
		nonDetermBoolCount++
		return fmt.Sprintf("nonDetermBool_%d", nonDetermBoolCount)
	}

	// The Scala partial function `{ case ... }` is written as ordered guarded cases: a guard that fails falls through to the later cases.
	var pf rt.PF[silver.Node, silver.Node] = func(node silver.Node) (silver.Node, bool) {
		// case s@(_: ast.Seqn | _: ast.Goto) => s
		switch node.(type) {
		case *silver.Seqn, *silver.Goto:
			return node, true
		}
		// case domain@ast.Domain(name, functions, axioms, typVars, interpretations) =>
		if domain, ok := node.(*silver.Domain); ok {
			newAxioms := rt.Filter(domain.Axioms(), func(a silver.DomainAxiom) bool {
				return crucialNodePositionStrings.Contains(silver.DependencyAnalysisSourceInfoObj.ExtractPositionString(a.Exp().Pos())) ||
					crucialNodePositionStrings.Contains(silver.DependencyAnalysisSourceInfoObj.ExtractPositionString(a.Pos()))
			})
			return silver.NewDomain(domain.Name(), domain.Functions(), newAxioms, domain.TypVars(), domain.Interpretations(),
				domain.Pos(), domain.Info(), domain.ErrT()), true
		}
		// case function@ast.Function(name, formalArgs, typ, pres, posts, body) =>
		if function, ok := node.(*silver.Function); ok {
			newPres := rt.Filter(function.Pres(), func(e silver.Exp) bool { return isCrucialExp(e, crucialNodePositionStrings) })
			newPosts := rt.Filter(function.Posts(), func(e silver.Exp) bool { return isCrucialExp(e, crucialNodePositionStrings) })
			newBody := function.Body().Filter(func(e silver.Exp) bool { return isCrucialExp(e, crucialNodePositionStrings) })
			return silver.NewFunction(function.Name(), rt.CastSeq[*silver.LocalVarDecl](function.FormalArgs()), function.Typ(), newPres, newPosts, newBody,
				function.Pos(), function.Info(), function.ErrT()), true
		}
		// case meth@ast.Method(name, inVars, outVars, pres, posts, body) =>
		if meth, ok := node.(*silver.Method); ok {
			newPres := rt.Filter(meth.Pres(), func(e silver.Exp) bool { return isCrucialExp(e, crucialNodePositionStrings) })
			newPosts := rt.Filter(meth.Posts(), func(e silver.Exp) bool { return isCrucialExp(e, crucialNodePositionStrings) })
			total += len(meth.Pres()) + len(meth.Posts())
			removed += (len(meth.Pres()) - len(newPres)) + (len(meth.Posts()) - len(newPosts))
			return silver.NewMethod(meth.Name(), rt.CastSeq[*silver.LocalVarDecl](meth.FormalArgs()), meth.FormalReturns(), newPres, newPosts, meth.Body(),
				meth.Pos(), meth.Info(), meth.ErrT()), true
		}
		// case ifStmt@ast.If(cond, thenBody, elseBody) if !isCrucialExp(cond, crucialNodePositionStrings) =>
		if ifStmt, ok := node.(*silver.If); ok && !isCrucialExp(ifStmt.Cond(), crucialNodePositionStrings) {
			cond, thenBody, elseBody := ifStmt.Cond(), ifStmt.Thn(), ifStmt.Els()
			total += 1
			removed += 1
			nonDetermBool := getNextNonDetermBool()
			return silver.NewSeqn([]silver.Stmt{
				silver.NewLocalVarDeclStmt(silver.NewLocalVarDecl(nonDetermBool, silver.Bool, silver.NoPosition, silver.NoInfo, silver.NoTrafos),
					silver.NoPosition, silver.NoInfo, silver.NoTrafos),
				silver.NewIf(silver.NewLocalVar(nonDetermBool, silver.Bool, cond.Pos(), cond.Info(), cond.ErrT()), thenBody, elseBody,
					ifStmt.Pos(), ifStmt.Info(), ifStmt.ErrT()),
			}, []silver.Declaration{}, ifStmt.Pos(), ifStmt.Info(), ifStmt.ErrT()), true
		}
		// case ifStmt: If =>
		if ifStmt, ok := node.(*silver.If); ok {
			total += 1
			return ifStmt, true
		}
		// case whileStmt@ast.While(cond, invs, body) if !isCrucialExp(cond, crucialNodePositionStrings) =>
		if whileStmt, ok := node.(*silver.While); ok && !isCrucialExp(whileStmt.Cond(), crucialNodePositionStrings) {
			cond, invs, body := whileStmt.Cond(), whileStmt.Invs(), whileStmt.Body()
			newInvs := rt.Filter(invs, func(e silver.Exp) bool { return isCrucialExp(e, crucialNodePositionStrings) })
			total += 1 + len(invs)
			removed += 1 + (len(invs) - len(newInvs))
			nonDetermBool := getNextNonDetermBool()
			return silver.NewSeqn([]silver.Stmt{
				silver.NewLocalVarDeclStmt(silver.NewLocalVarDecl(nonDetermBool, silver.Bool, silver.NoPosition, silver.NoInfo, silver.NoTrafos),
					silver.NoPosition, silver.NoInfo, silver.NoTrafos),
				silver.NewWhile(silver.NewLocalVar(nonDetermBool, silver.Bool, cond.Pos(), cond.Info(), cond.ErrT()), newInvs, body,
					whileStmt.Pos(), whileStmt.Info(), whileStmt.ErrT()),
			}, []silver.Declaration{}, whileStmt.Pos(), whileStmt.Info(), whileStmt.ErrT()), true
		}
		// case whileStmt@ast.While(cond, invs, body) =>
		if whileStmt, ok := node.(*silver.While); ok {
			invs := whileStmt.Invs()
			newInvs := rt.Filter(invs, func(e silver.Exp) bool { return isCrucialExp(e, crucialNodePositionStrings) })
			total += 1 + len(invs)
			removed += len(invs) - len(newInvs)
			return silver.NewWhile(whileStmt.Cond(), newInvs, whileStmt.Body(), whileStmt.Pos(), whileStmt.Info(), whileStmt.ErrT()), true
		}
		// case label@ast.Label(name, invs) =>
		if label, ok := node.(*silver.Label); ok {
			invs := label.Invs()
			newInvs := rt.Filter(invs, func(e silver.Exp) bool { return isCrucialExp(e, crucialNodePositionStrings) })
			total += 1 + len(invs)
			removed += len(invs) - len(newInvs)
			return silver.NewLabel(label.Name(), newInvs, label.Pos(), label.Info(), label.ErrT()), true
		}
		// case s: ast.Package if !isCrucialStmt(s, crucialNodePositionStrings) =>
		if s, ok := node.(*silver.Package); ok && !isCrucialStmt(s, crucialNodePositionStrings) {
			total += 1
			removed += 1
			return silver.NewInhale(silver.NewTrueLit(s.Pos(), s.Info(), s.ErrT()), s.Pos(), s.Info(), s.ErrT()), true
		}
		// case s: Stmt if !isCrucialStmt(s, crucialNodePositionStrings) =>
		if s, ok := node.(silver.Stmt); ok && !isCrucialStmt(s, crucialNodePositionStrings) {
			total += 1
			removed += 1
			return silver.NewInhale(silver.NewTrueLit(s.Pos(), s.Info(), s.ErrT()), s.Pos(), s.Info(), s.ErrT()), true
		}
		// case s: Stmt =>
		if s, ok := node.(silver.Stmt); ok {
			total += 1
			return s, true
		}
		return nil, false
	}

	newProgram := rt.As[*silver.Program](silver.ViperStrategyObj.Slim(pf, silver.Traverse.BottomUp()).Execute(program))
	return newProgram, float64(removed) / float64(total)
}

// getCrucialNodes is `private def getCrucialNodes(queriedNodes: Set[DependencyAnalysisNode]): Set[DependencyAnalysisNode]`.
func (s *DependencyAnalysisPruningSupporter) getCrucialNodes(queriedNodes rt.Set[DependencyAnalysisNode]) rt.Set[DependencyAnalysisNode] {
	dependencies := s.queries.ComputeNonInternalDependencies(queriedNodes, true)
	return queriedNodes.Union(dependencies)
}

// PruneProgramAndExport prunes the given program with respect to the queries nodes. That is, all statements and expressions that are neither
// one of the queried nodes nor a dependencies of a queried node are removed from the program. The program is exported
// to the given export file.
//
// report receives progress messages.
func (s *DependencyAnalysisPruningSupporter) PruneProgramAndExport(queriedNodes rt.Set[DependencyAnalysisNode], program *silver.Program, exportFileName string,
	report func(string)) {
	writer, err := os.Create(exportFileName)
	if err != nil {
		panic(rt.NewFileNotFoundException(exportFileName, err))
	}

	crucialNodes := s.getCrucialNodes(queriedNodes)
	report(fmt.Sprintf("Found %d crucial nodes. Pruning...", crucialNodes.Len()))

	newProgram, pruningFactor := s.GetPrunedProgram(crucialNodes, program)
	writeLine(writer, "// pruning factor: "+pruningSupporterDoubleString(pruningFactor))
	writeLine(writer, newProgram.String())
	_ = writer.Close()
}

// writeLine writes s followed by a newline, as PrintWriter.println does (which swallows write errors).
func writeLine(w *os.File, s string) {
	_, _ = w.WriteString(s + "\n")
}

// pruningSupporterDoubleString is Double.toString: the shortest decimal form, always with a fractional part, and in
// computerized scientific notation below 10^-3 and from 10^7 on.
func pruningSupporterDoubleString(f float64) string {
	abs := math.Abs(f)
	switch {
	case math.IsNaN(f):
		return "NaN"
	case math.IsInf(f, 1):
		return "Infinity"
	case math.IsInf(f, -1):
		return "-Infinity"
	case abs == 0 || (abs >= 1e-3 && abs < 1e7):
		s := strconv.FormatFloat(f, 'f', -1, 64)
		if !strings.Contains(s, ".") {
			s += ".0"
		}
		return s
	}
	mantissa, exponent, _ := strings.Cut(strconv.FormatFloat(f, 'E', -1, 64), "E")
	if !strings.Contains(mantissa, ".") {
		mantissa += ".0"
	}
	e, _ := strconv.Atoi(exponent)
	return mantissa + "E" + strconv.Itoa(e)
}
