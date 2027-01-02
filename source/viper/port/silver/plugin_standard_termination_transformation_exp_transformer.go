// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/termination/transformation/ExpTransformer.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// ExpTransformer is a basic interface which helps to rewrite an expression (e.g. a function body) into a stmt (e.g. for a method body).
// Some default transformations are already implemented.
type ExpTransformer interface {
	ProgramManager
	ErrorReporter

	// TransformExp transforms an expression into a statement that checks the termination conditions for that expression.
	// If inhaleExp is true, the expression is inhaled during the check.
	//
	// @return a statement representing the expression.
	TransformExp(e Exp, c ExpressionContext, inhaleExp bool) Stmt

	IsEmptyStatement(stmt Stmt) bool

	// ReportUnsupportedExp issues a consistency error for unsupported expressions.
	//
	// @param unsupportedExp to be reported.
	ReportUnsupportedExp(unsupportedExp Exp) Stmt

	// ToPureBooleanExp transforms boolean expressions to pure boolean expression,
	// such that they can be used as conditions in if clauses.
	//
	// AccessPredicate and MagicWands expressions are removed by replacing them with TrueLit.
	// InhaleExhaleExp is conditionally divided if a conditionInEx is given (in the context),
	// otherwise they are combined with an Or.
	ToPureBooleanExp(c ExpressionContext) Strategy[Node, *ContextCustom[Node, ExpressionContext]]
}

// ExpTransformerBase holds the state and the concrete members of the ExpTransformer trait.
// It is mixed in next to ProgramManagerBase, which owns the chain to rt.SelfHolder, and
// therefore keeps its own reference to the complete object.
type ExpTransformerBase struct {
 sourceExpTransformer *sourceExpTransformerOwner
	expTransformerSelf         ExpTransformer
	toPureBooleanExpRewriting_ rt.PF[rt.Tuple2[Node, ExpressionContext], rt.Tuple2[Node, ExpressionContext]]
	toPureBooleanExpRecursion_ rt.PF[Node, []any]
}

// InitExpTransformer runs the body of the trait: it computes the private vals in source order.
func (b *ExpTransformerBase) InitExpTransformer(self ExpTransformer) {
 if self!=nil&&ScopedSourceProgramMarked(self.Program()){panic(SourceAnnotationInfoUnavailable{Stage:"source ExpTransformer native constructor held"})}
	b.expTransformerSelf = self

	b.toPureBooleanExpRewriting_ = func(nc rt.Tuple2[Node, ExpressionContext]) (rt.Tuple2[Node, ExpressionContext], bool) {
		c := nc.F2
		switch n := nc.F1.(type) {
		case *InhaleExhaleExp:
			inexExp := n
			var newInexExp Exp
			if conditionInEx, ok := c.ConditionInEx().Unpack(); ok {
				newInexExp = NewCondExp(conditionInEx.LocalVar(), inexExp.In(), inexExp.Ex(), inexExp.Pos(), NoInfo, NoTrafos)
			} else {
				newInexExp = NewOr(inexExp.In(), inexExp.Ex(), inexExp.Pos(), NoInfo, NoTrafos)
			}
			return rt.T2[Node, ExpressionContext](newInexExp, c), true
		case AccessPredicate, *MagicWand:
			return rt.T2[Node, ExpressionContext](NewTrueLit(NoPosition, NoInfo, NoTrafos), c), true
		}
		return nc, false
	}

	b.toPureBooleanExpRecursion_ = func(node Node) ([]any, bool) {
		switch n := node.(type) {
		case *Unfolding:
			return []any{n.Body()}, true
		case AccessPredicate, *MagicWand:
			return nil, true
		case *Applying:
			return []any{n.Body()}, true
		case *Forall:
			return []any{n.Exp()}, true
		}
		return nil, false
	}
}

// TransformExp transforms an expression into a statement that checks the termination conditions for that expression.
// If inhaleExp is true, the expression is inhaled during the check.
//
// @return a statement representing the expression.
func (b *ExpTransformerBase) TransformExp(e Exp, c ExpressionContext, inhaleExp bool) Stmt {
 if b.sourceExpTransformer!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source ExpTransformer actual transformExp held"})}
	return ExpTransformer_TransformExp(b.expTransformerSelf, e, c, inhaleExp)
}

// ExpTransformer_TransformExp is the implementation of transformExp in the ExpTransformer trait. Overriding
// traits call it for super.transformExp(e, c, inhaleExp); all recursive calls are dispatched through self.
func ExpTransformer_TransformExp(self ExpTransformer, e Exp, c ExpressionContext, inhaleExp bool) Stmt {
	if and, ok := e.(*And); ok && inhaleExp {
		fst, snd := and.Left(), and.Right()
		// Special case conjunctions s.t. we properly inhale the first expression before checking the second.
		// This is necessary if fst contains e.g. a quantified permission, and snd is well-defined only if that quantified
		// permission is available.
		fstStmt := self.TransformExp(fst, c, inhaleExp)
		nonDetVarDecl := NewLocalVarDecl(self.UniqueName("b"), Bool, e.Pos(), e.Info(), e.ErrT())
		assumeFalse := NewInhale(NewFalseLit(NoPosition, NoInfo, NoTrafos), NoPosition, NoInfo, NoTrafos)
		inhaleFst := NewInhale(fst, NoPosition, NoInfo, NoTrafos)
		var inhaleFstStmt Stmt
		if Node_Contains2[*InhaleExhaleExp](fst) {
			if conditionVar, ok := c.ConditionInEx().Unpack(); ok {
				inhaleFstStmt = NewIf(conditionVar.LocalVar(),
					NewSeqn([]Stmt{inhaleFst}, []Declaration{}, NoPosition, NoInfo, NoTrafos),
					NewSeqn([]Stmt{NewInhale(fst.WhenExhaling(), NoPosition, NoInfo, NoTrafos)}, []Declaration{}, NoPosition, NoInfo, NoTrafos),
					NoPosition, NoInfo, NoTrafos)
			} else {
				inhaleFstStmt = inhaleFst
			}
		} else {
			inhaleFstStmt = inhaleFst
		}
		fstIf := NewIf(nonDetVarDecl.LocalVar(),
			NewSeqn([]Stmt{fstStmt, assumeFalse}, []Declaration{}, NoPosition, NoInfo, NoTrafos),
			NewSeqn([]Stmt{inhaleFstStmt}, []Declaration{}, NoPosition, NoInfo, NoTrafos),
			e.Pos(), e.Info(), e.ErrT())
		fstBlock := NewSeqn([]Stmt{fstIf}, []Declaration{nonDetVarDecl}, NoPosition, NoInfo, NoTrafos)
		sndStmt := self.TransformExp(snd, c, inhaleExp)
		return NewSeqn([]Stmt{fstBlock, sndStmt}, []Declaration{}, NoPosition, NoInfo, NoTrafos)
	}

	switch x := e.(type) {
	case *CondExp:
		cond, thn, els := x.Cond(), x.Thn(), x.Els()
		condStmt := self.TransformExp(cond, c, false)
		thnStmt := self.TransformExp(thn, c, inhaleExp)
		elsStmt := self.TransformExp(els, c, inhaleExp)
		var ifStmt Stmt
		if self.IsEmptyStatement(thnStmt) && self.IsEmptyStatement(elsStmt) {
			ifStmt = Statements.EmptyStmt()
		} else {
			ifStmt = NewIf(cond,
				NewSeqn([]Stmt{thnStmt}, []Declaration{}, NoPosition, NoInfo, NoTrafos),
				NewSeqn([]Stmt{elsStmt}, []Declaration{}, NoPosition, NoInfo, NoTrafos),
				NoPosition, NoInfo, NoTrafos)
		}
		stmts := []Stmt{condStmt, ifStmt}
		return NewSeqn(stmts, []Declaration{}, NoPosition, NoInfo, NoTrafos)

	case *Unfolding:
		acc, unfBody := x.Acc(), x.Body()
		permCheck := self.TransformExp(acc.Perm(), c, false)
		unfoldBody := self.TransformExp(unfBody, c, inhaleExp)
		unfold := NewUnfold(acc, NoPosition, NoInfo, NoTrafos)
		nonDetVarDecl := NewLocalVarDecl(self.UniqueName("b"), Bool, e.Pos(), e.Info(), e.ErrT())
		assumeFalse := NewInhale(NewFalseLit(NoPosition, NoInfo, NoTrafos), NoPosition, NoInfo, NoTrafos)
		var unfoldPart *Seqn
		if !self.IsEmptyStatement(unfoldBody) {
			unfoldPart = NewSeqn([]Stmt{unfold, unfoldBody}, []Declaration{}, NoPosition, NoInfo, NoTrafos)
		} else {
			unfoldPart = Statements.EmptyStmt()
		}
		thenBranch := NewSeqn([]Stmt{permCheck, unfoldPart, assumeFalse}, []Declaration{}, NoPosition, NoInfo, NoTrafos)
		var elseBranch *Seqn
		if inhaleExp {
			elseBranch = NewSeqn([]Stmt{NewInhale(e, e.Pos(), e.Info(), NoTrafos)}, []Declaration{}, NoPosition, NoInfo, NoTrafos)
		} else {
			elseBranch = Statements.EmptyStmt()
		}
		if self.IsEmptyStatement(permCheck) && self.IsEmptyStatement(unfoldPart) {
			return elseBranch
		}
		return NewSeqn([]Stmt{NewIf(nonDetVarDecl.LocalVar(), thenBranch, elseBranch, NoPosition, NoInfo, NoTrafos)},
			[]Declaration{nonDetVarDecl}, NoPosition, NoInfo, NoTrafos)

	case *Applying:
		wand, body := x.Wand(), x.Body()
		// note that this case is untested -- it's not possible to write a function with an `applying` expression
		nonDetVarDecl := NewLocalVarDecl(self.UniqueName("b"), Bool, e.Pos(), e.Info(), e.ErrT())
		bodyStmt := self.TransformExp(body, c, inhaleExp)
		killBranchStmt := NewInhale(NewFalseLit(e.Pos(), e.Info(), e.ErrT()), e.Pos(), e.Info(), e.ErrT())
		thnStmt := NewSeqn([]Stmt{NewApply(wand, e.Pos(), e.Info(), e.ErrT()), bodyStmt, killBranchStmt}, []Declaration{}, NoPosition, NoInfo, NoTrafos)
		ifStmt := NewIf(nonDetVarDecl.LocalVar(), thnStmt, Statements.EmptyStmt(), e.Pos(), e.Info(), e.ErrT())
		return NewSeqn([]Stmt{ifStmt}, []Declaration{nonDetVarDecl}, e.Pos(), e.Info(), e.ErrT())

	case *InhaleExhaleExp:
		inhaleStmt := self.TransformExp(x.In(), c, inhaleExp)
		exhaleStmt := self.TransformExp(x.Ex(), c, inhaleExp)

		if conditionVar, ok := c.ConditionInEx().Unpack(); ok {
			return NewIf(conditionVar.LocalVar(),
				NewSeqn([]Stmt{inhaleStmt}, []Declaration{}, NoPosition, NoInfo, NoTrafos),
				NewSeqn([]Stmt{exhaleStmt}, []Declaration{}, NoPosition, NoInfo, NoTrafos),
				NoPosition, NoInfo, NoTrafos)
		}
		return NewSeqn([]Stmt{inhaleStmt, exhaleStmt}, []Declaration{}, NoPosition, NoInfo, NoTrafos)

	case *Let:
		expressionStmt := self.TransformExp(x.Exp(), c, false)
		localVarDecl := x.Variable()

		inhaleEq := NewInhale(NewEqCmp(localVarDecl.LocalVar(), x.Exp(), NoPosition, NoInfo, NoTrafos), NoPosition, NoInfo, NoTrafos)

		bodyStmt := self.TransformExp(x.Body(), c, inhaleExp)

		var bodyCheck *Seqn
		if self.IsEmptyStatement(bodyStmt) {
			bodyCheck = Statements.EmptyStmt()
		} else {
			bodyCheck = NewSeqn([]Stmt{inhaleEq, bodyStmt}, []Declaration{localVarDecl}, NoPosition, NoInfo, NoTrafos)
		}

		return NewSeqn([]Stmt{expressionStmt, bodyCheck}, []Declaration{}, NoPosition, NoInfo, NoTrafos)

	case BinExp:
		left := self.TransformExp(x.Left(), c, inhaleExp)
		right := self.TransformExp(x.Right(), c, inhaleExp)

		// Short circuit evaluation
		pureLeft := rt.As[Exp](self.ToPureBooleanExp(c).Execute(x.Left()))
		var rightSCE Stmt
		if self.IsEmptyStatement(right) {
			rightSCE = Statements.EmptyStmt()
		} else {
			switch x.(type) {
			case *Or:
				rightSCE = NewIf(NewNot(pureLeft, NoPosition, NoInfo, NoTrafos),
					NewSeqn([]Stmt{right}, []Declaration{}, NoPosition, NoInfo, NoTrafos), Statements.EmptyStmt(), NoPosition, NoInfo, NoTrafos)
			case *And:
				rightSCE = NewIf(pureLeft,
					NewSeqn([]Stmt{right}, []Declaration{}, NoPosition, NoInfo, NoTrafos), Statements.EmptyStmt(), NoPosition, NoInfo, NoTrafos)
			case *Implies:
				rightSCE = NewIf(pureLeft,
					NewSeqn([]Stmt{right}, []Declaration{}, NoPosition, NoInfo, NoTrafos), Statements.EmptyStmt(), NoPosition, NoInfo, NoTrafos)
			default:
				rightSCE = NewSeqn([]Stmt{right}, []Declaration{}, NoPosition, NoInfo, NoTrafos)
			}
		}
		return NewSeqn([]Stmt{left, rightSCE}, []Declaration{}, NoPosition, NoInfo, NoTrafos)

	case Literal:
		return Statements.EmptyStmt()
	case AbstractLocalVar:
		return Statements.EmptyStmt()
	case AbstractConcretePerm:
		return Statements.EmptyStmt()
	case *WildcardPerm:
		return Statements.EmptyStmt()
	case *EpsilonPerm:
		return Statements.EmptyStmt()
	case *CurrentPerm:
		return Statements.EmptyStmt()
	case LocationAccess:
		return Statements.EmptyStmt()

	case AccessPredicate:
		check := self.TransformExp(x.Perm(), c, false)
		inhale := NewInhale(x, x.Pos(), NoInfo, NoTrafos)
		return NewSeqn([]Stmt{check, inhale}, []Declaration{}, NoPosition, NoInfo, NoTrafos)

	case *Forall:
		// we turn the quantified variables into local variables with arbitrary value and show that the expression holds
		// for arbitrary values, which is similar to a forall introduction
		substituted := ExpTransformer_SubstituteWithFreshVars(self, x.Variables(), x.Exp())
		localDeclMapping, transformedExp := substituted.F1, substituted.F2
		expressionStmt := self.TransformExp(transformedExp, c, inhaleExp)
		return NewSeqn([]Stmt{expressionStmt}, expTransformer_newDecls(localDeclMapping), x.Pos(), x.Info(), x.ErrT())

	case *ForPerm:
		// let's pick arbitrary values for the quantified variables and check the body given that the current heap has
		// sufficient permissions
		substituted := ExpTransformer_SubstituteWithFreshVars(self, x.Variables(), x.Exp())
		localDeclMapping, transformedExp := substituted.F1, substituted.F2
		transformedRes := ExpTransformer_ApplySubstitution(self, localDeclMapping, x.Resource())
		expressionStmt := self.TransformExp(transformedExp, c, inhaleExp)
		killBranchStmt := NewInhale(NewFalseLit(e.Pos(), e.Info(), e.ErrT()), e.Pos(), e.Info(), e.ErrT())
		thnStmt := NewSeqn([]Stmt{expressionStmt, killBranchStmt}, []Declaration{}, e.Pos(), e.Info(), e.ErrT())
		ifCond := NewGtCmp(NewCurrentPerm(transformedRes, e.Pos(), e.Info(), e.ErrT()), NewNoPerm(e.Pos(), e.Info(), e.ErrT()), e.Pos(), e.Info(), e.ErrT())
		ifStmt := NewIf(ifCond, thnStmt, Statements.EmptyStmt(), e.Pos(), e.Info(), e.ErrT())
		return NewSeqn([]Stmt{ifStmt}, expTransformer_newDecls(localDeclMapping), e.Pos(), e.Info(), e.ErrT())

	case *Exists:
		// we perform existential elimination by retrieving witnesses for the quantified variables
		substituted := ExpTransformer_SubstituteWithFreshVars(self, x.Variables(), x.Exp())
		localDeclMapping, transformedExp := substituted.F1, substituted.F2
		// we can't use an assume statement at this point because the `assume`s have already been rewritten
		// furthermore, Viper only allows pure existentially quantified expressions
		inhaleWitnesses := NewInhale(transformedExp, x.Pos(), x.Info(), x.ErrT())
		expressionStmt := self.TransformExp(transformedExp, c, inhaleExp)
		return NewSeqn([]Stmt{inhaleWitnesses, expressionStmt}, expTransformer_newDecls(localDeclMapping), x.Pos(), x.Info(), x.ErrT())

	case FuncLikeApp:
		argStmts := rt.Map1(x.Args(), func(arg Exp) Stmt { return self.TransformExp(arg, c, false) })
		return NewSeqn(argStmts, []Declaration{}, NoPosition, NoInfo, NoTrafos)

	case ExtensionExp:
		return self.ReportUnsupportedExp(x)

	default:
		sub := rt.Map1(e.SubExps(), func(s Exp) Stmt { return self.TransformExp(s, c, false) })
		return NewSeqn(sub, []Declaration{}, NoPosition, NoInfo, NoTrafos)
	}
}

// expTransformer_newDecls is localDeclMapping.map(_._2), as a Seq[Declaration].
func expTransformer_newDecls(mapping []rt.Tuple2[*LocalVarDecl, *LocalVarDecl]) []Declaration {
	return rt.Map1(mapping, func(m rt.Tuple2[*LocalVarDecl, *LocalVarDecl]) Declaration { return m.F2 })
}

func (b *ExpTransformerBase) IsEmptyStatement(stmt Stmt) bool {
	if seqn, ok := stmt.(*Seqn); ok {
		return rt.Forall(seqn.Ss(), b.expTransformerSelf.IsEmptyStatement)
	}
	return false
}

// ReportUnsupportedExp issues a consistency error for unsupported expressions.
//
// @param unsupportedExp to be reported.
func (b *ExpTransformerBase) ReportUnsupportedExp(unsupportedExp Exp) Stmt {
	b.expTransformerSelf.ReportError()(NewConsistencyError(
		"Unsupported expression detected: "+rt.Str(unsupportedExp)+", class "+rt.JavaClassName(expTransformer_scalaPackage(unsupportedExp), unsupportedExp),
		unsupportedExp.Pos()))
	return Statements.EmptyStmt()
}

// expTransformer_scalaPackage is the Scala package declaring the class of e, which getClass prints. The Go
// port flattens all Silver packages into one, so that the plugin packages have to be spelled out here.
func expTransformer_scalaPackage(e Exp) string {
	switch e.(type) {
	case *SIFLowExp, *SIFLowEventExp, *SIFRelExp, *SIFLowExitExp, *SIFTerminatesExp:
		return "viper.silver.plugin.sif"
	case *AdtConstructorApp, *AdtDestructorApp, *AdtDiscriminatorApp:
		return "viper.silver.plugin.standard.adt"
	case *RdPerm:
		return "viper.silver.plugin.standard.arp"
	case *PredicateInstance:
		return "viper.silver.plugin.standard.predicateinstance"
	case *DecreasesTuple, *DecreasesWildcard, *DecreasesStar:
		return "viper.silver.plugin.standard.termination"
	default:
		return "viper.silver.ast"
	}
}

// ToPureBooleanExp transforms boolean expressions to pure boolean expression,
// such that they can be used as conditions in if clauses.
//
// AccessPredicate and MagicWands expressions are removed by replacing them with TrueLit.
// InhaleExhaleExp is conditionally divided if a conditionInEx is given (in the context),
// otherwise they are combined with an Or.
func (b *ExpTransformerBase) ToPureBooleanExp(c ExpressionContext) Strategy[Node, *ContextCustom[Node, ExpressionContext]] {
 if b.sourceExpTransformer!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source ExpTransformer source Strategy held"})}
	return ViperStrategyObj.CustomContext(b.toPureBooleanExpRewriting(), c, Traverse.TopDown()).
		RecurseFunc(b.toPureBooleanExpRecursion())
}

func (b *ExpTransformerBase) toPureBooleanExpRewriting() rt.PF[rt.Tuple2[Node, ExpressionContext], rt.Tuple2[Node, ExpressionContext]] {
	return b.toPureBooleanExpRewriting_
}

func (b *ExpTransformerBase) toPureBooleanExpRecursion() rt.PF[Node, []any] {
	return b.toPureBooleanExpRecursion_
}

// ExpTransformer_SubstituteWithFreshVars turns `vars` into new local variable declarations with a unique name and replaces the corresponding local variable uses in `exp`.
// Returns a mapping of old variable declarations to new ones and the transformed expression
func ExpTransformer_SubstituteWithFreshVars[E Exp](self ExpTransformer, vars []*LocalVarDecl, exp E) rt.Tuple2[[]rt.Tuple2[*LocalVarDecl, *LocalVarDecl], E] {
	declMapping := rt.Map1(vars, func(oldDecl *LocalVarDecl) rt.Tuple2[*LocalVarDecl, *LocalVarDecl] {
		return rt.T2(oldDecl, NewLocalVarDecl(self.UniqueName(oldDecl.Name()), oldDecl.Typ(), oldDecl.Pos(), oldDecl.Info(), oldDecl.ErrT()))
	})
	transformedExp := ExpTransformer_ApplySubstitution(self, declMapping, exp)
	return rt.T2(declMapping, transformedExp)
}

// ExpTransformer_ApplySubstitution replaces uses of local variables in `exp` based on `mapping`.
// `mapping` maps local variable declarations to new declarations and this transformation replaces the corresponding
// local variable uses.
func ExpTransformer_ApplySubstitution[E Exp](self ExpTransformer, mapping []rt.Tuple2[*LocalVarDecl, *LocalVarDecl], exp E) E {
	return Expressions.InstantiateVariables(exp,
		rt.Map1(mapping, func(m rt.Tuple2[*LocalVarDecl, *LocalVarDecl]) AbstractLocalVar { return m.F1.LocalVar() }),
		rt.Map1(mapping, func(m rt.Tuple2[*LocalVarDecl, *LocalVarDecl]) Exp { return m.F2.LocalVar() }))
}

type ExpressionContext interface {
	ConditionInEx() rt.Option[*LocalVarDecl]
}
