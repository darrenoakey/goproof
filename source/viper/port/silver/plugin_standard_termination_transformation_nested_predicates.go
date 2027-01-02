// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/termination/transformation/NestedPredicates.scala
// Pin: 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74

package silver

import (
	"strconv"
	"strings"

	"gobra-direct/viper/rt"
)

// NestedPredicates is the trait NestedPredicates extends ProgramManager with ErrorReporter.
//
// Utility functions to add nested predicates information.
//
// The following features have to be defined in the program (program field of ProgramManager)
// otherwise a consistency error is issued.
// "nestedPredicates" domain function
type NestedPredicates interface {
	ProgramManager
	ErrorReporter
	Is_NestedPredicates()
	NestedFunc() rt.Option[*DomainFunc]
	ContainsPredicateInstances(dc *DecreasesSpecification) bool
	AddNestedPredicateInformation() Strategy[Node, SimpleContext[Node]]
}

// NestedPredicatesBase holds the state and concrete members of the trait NestedPredicates.
// It is a mixin: the ProgramManager and ErrorReporter members are reached through nestedPredicatesSelf,
// so that only ProgramManagerBase carries the rt.SelfHolder of the composed object.
type NestedPredicatesBase struct {
 sourceNested *sourceNestedPredicatesOwner
	nestedPredicatesSelf           NestedPredicates
	nestedFunc                     rt.Lazy[rt.Option[*DomainFunc]]
	addNestedPredicateInformation  rt.Lazy[Strategy[Node, SimpleContext[Node]]]
	usedPredicateInstanceVariables *rt.MutSet[string]
}

// InitNestedPredicates runs the trait body for the composed object self.
func (b *NestedPredicatesBase) InitNestedPredicates(self NestedPredicates) {
 if self!=nil&&ScopedSourceProgramMarked(self.Program()){panic(SourceAnnotationInfoUnavailable{Stage:"source NestedPredicates native constructor held"})}
	b.nestedPredicatesSelf = self
	b.usedPredicateInstanceVariables = rt.NewMutSet[string]()
}

func (*NestedPredicatesBase) Is_NestedPredicates() {}

// NestedFunc is lazy val nestedFunc: Option[DomainFunc].
func (b *NestedPredicatesBase) NestedFunc() rt.Option[*DomainFunc] {
 if b.sourceNested!=nil{result,k:=sourceNestedPredicateFunction(b);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source NestedPredicates nestedFunc"})};return sourceFrontendNativeOption(result)}
	return b.nestedFunc.Get(func() rt.Option[*DomainFunc] {
		return b.nestedPredicatesSelf.Program().FindDomainFunctionOptionally("nestedPredicates")
	})
}

// ContainsPredicateInstances is protected def containsPredicateInstances(dc: DecreasesSpecification): Boolean.
func (b *NestedPredicatesBase) ContainsPredicateInstances(dc *DecreasesSpecification) bool {
 if b.sourceNested!=nil{result,k:=sourceNestedContainsPredicateInstances(dc);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source NestedPredicates containsPredicateInstances"})};return result}
	return dc.Tuple().Exists(func(t *DecreasesTuple) bool {
		return rt.Exists(t.TupleExpressions(), func(e Exp) bool {
			return e.IsSubtype(PredicateInstanceObj.GetType())
		})
	})
}

// AddNestedPredicateInformation is lazy val addNestedPredicateInformation: Strategy[Node, SimpleContext[Node]].
func (b *NestedPredicatesBase) AddNestedPredicateInformation() Strategy[Node, SimpleContext[Node]] {
 if b.sourceNested!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source NestedPredicates actual BottomUp Strategy held"})}
	return b.addNestedPredicateInformation.Get(func() Strategy[Node, SimpleContext[Node]] {
		return ViperStrategyObj.Slim(func(n Node) (Node, bool) {
			switch unfold := n.(type) {
			case *Unfold:
				return b.generateUnfoldNested(unfold.Acc()), true
			}
			return nil, false
		}, Traverse.BottomUp())
	})
}

// Generates an Unfold with the given predicate access predicate.
// Additionally adds the predicate instances and the nested relations.
//
// @param pap the predicate access predicate
// @return Seqn(PredicateInstance p1, Unfold(pap), [PredicateInstance p2, Inhale(Nested(p2, p1))])
func (b *NestedPredicatesBase) generateUnfoldNested(pap *PredicateAccessPredicate) Stmt {
	self := b.nestedPredicatesSelf

	if self.NestedFunc().IsDefined() {
		loc := rt.As[*PredicateAccess](pap.Loc())

		// assign variable to "predicate" before unfold
		varP := b.uniquePredicateInstanceVar(loc)
		assignP := b.generatePredicateAssign(varP.LocalVar(), loc)

		unfold := NewUnfold(pap, NoPosition, NoInfo, NoTrafos)

		var nested Stmt
		pred := self.Program().FindPredicate(loc.PredicateName())
		if body, ok := pred.Body().Unpack(); ok {
			formalArgs := rt.MapOf(rt.Zip(
				rt.Map1(rt.CastSeq[*LocalVarDecl](pred.FormalArgs()), func(d *LocalVarDecl) *LocalVar { return d.LocalVar() }),
				rt.Up[Node](loc.Args()))...)
			// Generate nested-assumption
			nested = b.transformPredicateBody(rt.As[Exp](Node_Replace2[*LocalVar](body, formalArgs)), varP, pap.Perm())
		} else {
			nested = Statements.EmptyStmt() // Predicate has no body
		}
		return NewSeqn([]Stmt{assignP, unfold, nested}, []Declaration{varP}, NoPosition, NoInfo, NoTrafos)

	} else {
		b.reportNestedNotDefined(pap.Pos())
		return Statements.EmptyStmt()
	}
}

// Traverses a predicate body (once) and adds corresponding inhales of the 'nested'-Relation
// iff a predicate is inside of this body.
// nestedPredication function must be defined!
//
// @param body            the part of the predicate-body which should be transform
// @param unfoldedPredVar the body of the original predicate which should be analyzed
// @return statements with the generated inhales: (Inhale(nested(pred1, pred2)))
func (b *NestedPredicatesBase) transformPredicateBody(body Exp, unfoldedPredVar *LocalVarDecl, unfoldPermission Exp) Stmt {
	self := b.nestedPredicatesSelf

	switch e := body.(type) {
	case AccessPredicate:
		switch ap := e.(type) {
		case *FieldAccessPredicate:
			return Statements.EmptyStmt()
		case *PredicateAccessPredicate:
			calledPred := ap
			calledLoc := rt.As[*PredicateAccess](calledPred.Loc())
			rt.Assert(self.NestedFunc().IsDefined(), nil)

			// local variables
			varOfCallerPred := unfoldedPredVar
			varOfCalleePred := b.uniquePredicateInstanceVar(calledLoc)

			// assignment
			assign := b.generatePredicateAssign(varOfCalleePred.LocalVar(), calledLoc)

			// inhale nested-relation
			params := self.Program().FindDomain(self.NestedFunc().Get().DomainName()).TypVars()
			types := rt.Map1(self.NestedFunc().Get().FormalArgs(), func(a AnyLocalVarDecl) Type { return a.Typ() })

			mapNested := rt.MapOf(rt.Zip(params, types)...)
			inhale := NewInhale(DomainFuncAppObj.Apply(self.NestedFunc().Get(),
				[]Exp{varOfCalleePred.LocalVar(), varOfCallerPred.LocalVar()},
				mapNested, calledPred.Pos(), NoInfo, NoTrafos), calledPred.Pos(), NoInfo, NoTrafos)
			return NewSeqn([]Stmt{assign, inhale}, []Declaration{varOfCalleePred}, calledPred.Pos(), NoInfo, NoTrafos)
		case *MagicWand:
			panic(rt.NewRuntimeException("Unexpectedly found resource access node " + rt.Str(ap)))
		default:
			panic(rt.NewMatchError(ap))
		}
	case *CondExp:
		thn := b.transformPredicateBody(e.Thn(), unfoldedPredVar, unfoldPermission)
		els := b.transformPredicateBody(e.Els(), unfoldedPredVar, unfoldPermission)
		return NewIf(e.Cond(),
			NewSeqn([]Stmt{thn}, []Declaration{}, e.Pos(), NoInfo, NoTrafos),
			NewSeqn([]Stmt{els}, []Declaration{}, e.Pos(), NoInfo, NoTrafos),
			e.Pos(), NoInfo, NoTrafos)
	case *Implies:
		thn := b.transformPredicateBody(e.Right(), unfoldedPredVar, unfoldPermission)
		return NewIf(e.Left(),
			NewSeqn([]Stmt{thn}, []Declaration{}, e.Pos(), NoInfo, NoTrafos),
			Statements.EmptyStmt(),
			e.Pos(), NoInfo, NoTrafos)
	case BinExp:
		left := b.transformPredicateBody(e.Left(), unfoldedPredVar, unfoldPermission)
		right := b.transformPredicateBody(e.Right(), unfoldedPredVar, unfoldPermission)
		return NewSeqn([]Stmt{left, right}, []Declaration{}, e.Pos(), NoInfo, NoTrafos)
	case UnExp:
		return b.transformPredicateBody(e.Exp(), unfoldedPredVar, unfoldPermission)
	default:
		return Statements.EmptyStmt()
	}
}

// Generates for a predicate and a variable the corresponding assignment
// it generates the viper-representation of a predicate (via loc-domain and the proper domain-function)
// and assign it to the given value
//
// @param pred        the predicate which defines the predicate-Domain and predicate-domainFunc
// @param assLocation the variable, which should be assigned
// @return an assignment of the given variable to the representation of a predicate with the corresponding arguments
func (b *NestedPredicatesBase) generatePredicateAssign(assLocation *LocalVar, pred *PredicateAccess) *LocalVarAssign {
	pi := NewPredicateInstance(pred.PredicateName(), pred.Args(), pred.Pos(), pred.Info(), pred.ErrT())
	return NewLocalVarAssign(assLocation, pi, pred.Pos(), NoInfo, NoTrafos)
}

// Generator of the predicate-variables, which represents the type 'predicate'.
// locationDomain must be defined!
//
// @param p predicate which defines the type of the variable
// @return a local variable with the correct type
func (b *NestedPredicatesBase) uniquePredicateInstanceVar(p *PredicateAccess) *LocalVarDecl {
	predName := p.PredicateName() + "_" + strings.ReplaceAll(strconv.FormatInt(int64(rt.Hash(p.Args())), 10), "-", "_")
	predVarName := b.uniqueLocalVar(predName)
	info := NewSimpleInfo([]string{p.PredicateName() + "_" + rt.MkString(p.Args(), "", ",", "")})
	newLocalVar := NewLocalVarDecl(predVarName, PredicateInstanceObj.GetType(), NoPosition, info, NoTrafos)
	return newLocalVar
}

// TODO: assumed that pred variable names are alone in the proof method.
func (b *NestedPredicatesBase) uniqueLocalVar(name string) string {
 if b.sourceNested!=nil{result,k:=sourceNestedUniqueLocalVar(b,name);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source NestedPredicates uniqueLocalVar"})};return result}
	i := 0
	newName := name
	for b.usedPredicateInstanceVariables.Contains(newName) {
		newName = name + strconv.Itoa(i)
		i += 1
	}
	b.usedPredicateInstanceVariables.Add(newName)
	return newName
}

func (b *NestedPredicatesBase) reportNestedNotDefined(pos Position) {
	b.nestedPredicatesSelf.ReportError()(NewConsistencyError("nestedPredicates function is needed but not declared.", pos))
}
