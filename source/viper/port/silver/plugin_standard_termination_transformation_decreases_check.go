// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/termination/transformation/DecreasesCheck.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// DecreasesCheck is a basic interface to help create termination checks.
//
// The following features have to be defined in the program (program field of ProgramManager)
// otherwise a consistency error is issued.
// "decreasing" domain function
// "bounded" domain function
type DecreasesCheck interface {
	ProgramManager
	ErrorReporter
	Is_DecreasesCheck()
	// DecreasingFunc: protected val decreasingFunc, see DecreasesCheck_InitialDecreasingFunc.
	DecreasingFunc() rt.Option[*DomainFunc]
	// BoundedFunc: protected val boundedFunc, see DecreasesCheck_InitialBoundedFunc.
	BoundedFunc() rt.Option[*DomainFunc]
	CreateConditionCheck(requiredCondition rt.Option[Exp], givenCondition rt.Option[Exp], errTrafo *ErrTrafo, reTrafo *ReTrafo) Stmt
	CreateTupleCheck(tupleCondition rt.Option[Exp], biggerTuple []Exp, smallerTuple []Exp, errTrafo *ErrTrafo, reasonTrafoFactory *ReasonTrafoFactory) Stmt
	ReportDecreasingNotDefined(pos Position)
	ReportBoundedNotDefined(pos Position)
}

// DecreasesCheck_InitialDecreasingFunc computes the eager val decreasingFunc. The class mixing in
// DecreasesCheck evaluates it once in its constructor and returns the stored value from DecreasingFunc.
func DecreasesCheck_InitialDecreasingFunc(self ProgramManager) rt.Option[*DomainFunc] {
	return self.Program().FindDomainFunctionOptionally("decreasing")
}

// DecreasesCheck_InitialBoundedFunc computes the eager val boundedFunc. The class mixing in
// DecreasesCheck evaluates it once in its constructor and returns the stored value from BoundedFunc.
func DecreasesCheck_InitialBoundedFunc(self ProgramManager) rt.Option[*DomainFunc] {
	return self.Program().FindDomainFunctionOptionally("bounded")
}

// DecreasesCheck_CreateConditionCheck creates a check to determine if requiredCondition implies givenCondition.
//
// @param errTrafo to be used for the Assertion (default: true)
// @param reTrafo  to be used in the Assertion (default: true)
// @return a Stmt containing the check
func DecreasesCheck_CreateConditionCheck(self DecreasesCheck, requiredCondition rt.Option[Exp], givenCondition rt.Option[Exp], errTrafo *ErrTrafo, reTrafo *ReTrafo) Stmt {
	// When Implies is used, error reason would point to right side of implication (i.e. givenCondition),
	// for which no reason transformation can be defined. (this happens in carbon)
	// To avoid this and equivalent expression using Or is used.

	rCondition := requiredCondition.GetOrElse(func() Exp { return NewTrueLit(NoPosition, NoInfo, reTrafo) })
	gCondition := givenCondition.GetOrElse(func() Exp { return NewTrueLit(NoPosition, NoInfo, reTrafo) })

	// Generates the statement "assert !rCondition || gCondition". If either rCondition or gCondition are the
	// true literal, their respective disjuncts are simplified or even removed. This ensures that trivial assertions
	// like "assert true" and "assert !true || true" are kept to a minimum.
	if _, ok := gCondition.(*TrueLit); ok {
		return Statements.EmptyStmt()
	}
	if _, ok := rCondition.(*TrueLit); ok {
		// gCondition must use reTrafo to produce precise error messages
		meta := gCondition.Meta()
		pos, info := meta.F1, meta.F2
		return NewAssert(rt.As[Exp](gCondition.WithMeta(rt.T3[Position, Info, ErrorTrafo](pos, info, reTrafo))), NoPosition, NoInfo, errTrafo)
	}
	return NewAssert(NewOr(NewNot(rCondition, NoPosition, NoInfo, reTrafo), gCondition, NoPosition, NoInfo, reTrafo), NoPosition, NoInfo, errTrafo)
}

// DecreasesCheck_CreateTupleCheck creates checks to determine if the tuple decreases,
// under the tuple condition of the bigger tuple.
// If decreasing and bounded functions are not defined a consistency error is reported.
//
// @param tupleCondition     for which tuple decreasing should be checked (default: true)
// @param errTrafo           for termination related assertions
// @param reasonTrafoFactory for termination related assertion reasons
// @return termination check as a Assert Stmt (if decreasing and bounded are defined, otherwise EmptyStmt)
func DecreasesCheck_CreateTupleCheck(self DecreasesCheck, tupleCondition rt.Option[Exp], biggerTuple []Exp, smallerTuple []Exp, errTrafo *ErrTrafo, reasonTrafoFactory *ReasonTrafoFactory) Stmt {
	if self.DecreasingFunc().IsEmpty() || self.BoundedFunc().IsEmpty() {
		if self.DecreasingFunc().IsEmpty() {
			self.ReportDecreasingNotDefined(reasonTrafoFactory.OffendingNode().Pos())
		}
		if self.BoundedFunc().IsEmpty() {
			self.ReportBoundedNotDefined(reasonTrafoFactory.OffendingNode().Pos())
		}
		return Statements.EmptyStmt()
	}

	//val dtSmall = smallerTuple.tupleExpressions.map(_.replace(argMap))

	lexCheck := decreasesCheck_createLexDecreaseCheck(self, biggerTuple, smallerTuple, reasonTrafoFactory)

	decreasesSimpleReasonTrafo := reasonTrafoFactory.GenerateTupleSimpleFalseDefault()

	var tupleImplies Exp
	if c, ok := tupleCondition.Unpack(); ok {
		tupleImplies = NewImplies(c, lexCheck, lexCheck.Pos(), lexCheck.Info(), decreasesSimpleReasonTrafo)
	} else {
		tupleImplies = lexCheck
	}

	tupleAssert := NewAssert(tupleImplies, lexCheck.Pos(), lexCheck.Info(), errTrafo)

	return tupleAssert
}

// decreasesCheck_createLexDecreaseCheck creates Expression checking decreasing and boundedness of the two tuples
// in lexicographical order.
// (decreasing(s[0],b[0]) && bounded(b[0])) || (s[0]==b[0] && ( createLexDecreaseCheck(s{1..], b[1..]))
// Further, both tuples are considered to be extended with a TOP object,
// which is considered bigger than any other object.
// If the smallerTuple is empty, false is returned.
// decreasingFunc and boundedFunc must be defined.
//
// @param biggerTuple  tuple do be considered bigger
// @param smallerTuple tuple do be considered smaller
// @return expression or false if smaller expression is empty
func decreasesCheck_createLexDecreaseCheck(self DecreasesCheck, biggerTuple []Exp, smallerTuple []Exp, reasonTrafoFactory *ReasonTrafoFactory) Exp {
	rt.Assert(self.DecreasingFunc().IsDefined(), nil)
	rt.Assert(self.BoundedFunc().IsDefined(), nil)

	simpleReTrafo := reasonTrafoFactory.GenerateTupleSimpleFalseDefault()
	decreasesReTrafo := reasonTrafoFactory.GenerateTupleDecreasesFalseDefault()
	boundReTrafo := reasonTrafoFactory.GenerateTupleBoundedFalseDefault()

	paramTypesDecr := rt.Map1(self.DecreasingFunc().Get().FormalArgs(), func(a AnyLocalVarDecl) Type { return a.Typ() })
	argTypeVarsDecr := rt.FlatMap(paramTypesDecr, func(p Type) []*TypeVar { return p.TypeVariables().ToSeq() })
	paramTypesBound := rt.Map1(self.BoundedFunc().Get().FormalArgs(), func(a AnyLocalVarDecl) Type { return a.Typ() })
	argTypeVarsBound := rt.FlatMap(paramTypesBound, func(p Type) []*TypeVar { return p.TypeVariables().ToSeq() })

	// Recursive function to create the check expression
	var createExp func(bTuple []Exp, sTuple []Exp) Exp
	createExp = func(bTuple []Exp, sTuple []Exp) Exp {
		if len(sTuple) == 0 {
			// smaller tuple would now be appended with TOP
			// TOP cannot be smaller than any expression in the bigger tuple
			return NewFalseLit(NoPosition, NoInfo, decreasesReTrafo)
		} else if len(bTuple) == 0 {
			// smaller tuple still has an element
			// bigger tuple would now be appended with TOP
			// any element (besides TOP) is smaller than TOP
			return NewTrueLit(NoPosition, NoInfo, simpleReTrafo)
		} else {
			// both tuples still have at least one element
			bigger := rt.Head(bTuple)
			smaller := rt.Head(sTuple)

			if !(bigger.IsSubtype2(smaller) || smaller.IsSubtype2(bigger)) {
				// not same types
				return NewFalseLit(NoPosition, NoInfo, decreasesReTrafo)
			} else {
				// same type

				dec := DomainFuncAppObj.Apply(self.DecreasingFunc().Get(),
					[]Exp{smaller, bigger},
					rt.MapOf(rt.T2[*TypeVar, Type](rt.Head(argTypeVarsDecr), smaller.Typ()),
						rt.T2[*TypeVar, Type](rt.Last(argTypeVarsDecr), bigger.Typ())), NoPosition, NoInfo, decreasesReTrafo)

				bound := DomainFuncAppObj.Apply(self.BoundedFunc().Get(),
					[]Exp{bigger},
					rt.MapOf(rt.T2[*TypeVar, Type](rt.Head(argTypeVarsBound), bigger.Typ()),
						rt.T2[*TypeVar, Type](rt.Last(argTypeVarsDecr), bigger.Typ()),
					), NoPosition, NoInfo, boundReTrafo)

				andPart := NewAnd(dec, bound, smaller.Pos(), smaller.Info(), simpleReTrafo)

				eq := NewEqCmp(smaller, bigger, smaller.Pos(), smaller.Info(), decreasesReTrafo)

				next := createExp(rt.Tail(bTuple), rt.Tail(sTuple))
				nextPart := NewAnd(eq, next, eq.Pos(), eq.Info(), simpleReTrafo)
				return NewOr(andPart, nextPart, smaller.Pos(), smaller.Info(), simpleReTrafo)
			}
		}
	}

	return createExp(biggerTuple, smallerTuple)
}

// DecreasesCheck_ReportDecreasingNotDefined reports that the domain function "decreasing" is missing.
func DecreasesCheck_ReportDecreasingNotDefined(self DecreasesCheck, pos Position) {
	self.ReportError()(NewConsistencyError("function \"decreasing\" is required but not declared.", pos))
}

// DecreasesCheck_ReportBoundedNotDefined reports that the domain function "bounded" is missing.
func DecreasesCheck_ReportBoundedNotDefined(self DecreasesCheck, pos Position) {
	self.ReportError()(NewConsistencyError("function \"bounded\" is required but not defined.", pos))
}

// DecreasesCheckBase holds the eager vals and the concrete members of the trait DecreasesCheck.
// It is a mixin that reaches the other traits through decreasesCheckSelf, so that only
// ProgramManagerBase carries the rt.SelfHolder of the composed object.
type DecreasesCheckBase struct {
 sourceDecreasesCheck *sourceDecreasesCheckOwner
	decreasesCheckSelf DecreasesCheck
	decreasingFunc     rt.Option[*DomainFunc]
	boundedFunc        rt.Option[*DomainFunc]
}

// InitDecreasesCheck runs the trait body for the composed object self.
func (b *DecreasesCheckBase) InitDecreasesCheck(self DecreasesCheck) {
 if self!=nil&&ScopedSourceProgramMarked(self.Program()){panic(SourceAnnotationInfoUnavailable{Stage:"source DecreasesCheck native constructor held"})}
	b.decreasesCheckSelf = self
	b.decreasingFunc = DecreasesCheck_InitialDecreasingFunc(self)
	b.boundedFunc = DecreasesCheck_InitialBoundedFunc(self)
}

func (*DecreasesCheckBase) Is_DecreasesCheck()                         {}
func (b *DecreasesCheckBase) DecreasingFunc() rt.Option[*DomainFunc] { if b.sourceDecreasesCheck!=nil{o,k:=sourceDecreasesCheckFields(b);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source DecreasesCheck DecreasingFunc"})};return sourceFrontendNativeOption(o.decreasingFunc)};return b.decreasingFunc }
func (b *DecreasesCheckBase) BoundedFunc() rt.Option[*DomainFunc] { if b.sourceDecreasesCheck!=nil{o,k:=sourceDecreasesCheckFields(b);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source DecreasesCheck BoundedFunc"})};return sourceFrontendNativeOption(o.boundedFunc)};return b.boundedFunc }

func (b *DecreasesCheckBase) CreateConditionCheck(requiredCondition rt.Option[Exp], givenCondition rt.Option[Exp], errTrafo *ErrTrafo, reTrafo *ReTrafo) Stmt {
 if b.sourceDecreasesCheck!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source DecreasesCheck consumer held"})}
	return DecreasesCheck_CreateConditionCheck(b.decreasesCheckSelf, requiredCondition, givenCondition, errTrafo, reTrafo)
}

func (b *DecreasesCheckBase) CreateTupleCheck(tupleCondition rt.Option[Exp], biggerTuple []Exp, smallerTuple []Exp, errTrafo *ErrTrafo, reasonTrafoFactory *ReasonTrafoFactory) Stmt {
 if b.sourceDecreasesCheck!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source DecreasesCheck consumer held"})}
	return DecreasesCheck_CreateTupleCheck(b.decreasesCheckSelf, tupleCondition, biggerTuple, smallerTuple, errTrafo, reasonTrafoFactory)
}

func (b *DecreasesCheckBase) ReportDecreasingNotDefined(pos Position) {
 if b.sourceDecreasesCheck!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source DecreasesCheck consumer held"})}
	DecreasesCheck_ReportDecreasingNotDefined(b.decreasesCheckSelf, pos)
}

func (b *DecreasesCheckBase) ReportBoundedNotDefined(pos Position) {
 if b.sourceDecreasesCheck!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source DecreasesCheck consumer held"})}
	DecreasesCheck_ReportBoundedNotDefined(b.decreasesCheckSelf, pos)
}
