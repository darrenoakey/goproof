// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/termination/transformation/FunctionCheck.scala
// Pin: 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74

package silver

import (
	"gobra-direct/viper/deps/jgrapht"
	"gobra-direct/viper/rt"
)

// FunctionCheck is the trait FunctionCheck extends ProgramManager with DecreasesCheck with ExpTransformer
// with NestedPredicates with ErrorReporter.
//
// The generic member removeConcretePermissionAmounts is FunctionCheck_RemoveConcretePermissionAmounts.
type FunctionCheck interface {
	ProgramManager
	DecreasesCheck
	ExpTransformer
	NestedPredicates
	ErrorReporter
	Is_FunctionCheck()
	// GenerateProofMethods is protected in Scala.
	GenerateProofMethods(f *Function, respectFuncPermAmounts bool) []*Method
}

// FunctionCheckBase holds the state and concrete members of the trait FunctionCheck.
// It is a mixin: members of the other traits are reached through functionCheckSelf, so that only
// ProgramManagerBase carries the rt.SelfHolder of the composed object.
type FunctionCheckBase struct {
 sourceFunctionCheck *sourceFunctionCheckOwner
	functionCheckSelf FunctionCheck

	// Variable name for the result variable used in post condition termination checks
	resultVariableName_ rt.Lazy[string]

	// Variable (name) used to distinguish between inhale and exhale branches (required for InhaleExhale Expression)
	condInExVariableName_ rt.Lazy[string]

	mutuallyRecursiveFunctions_ rt.Lazy[any]
	functionCallGraph_          rt.Lazy[any]
}

// InitFunctionCheck runs the trait body for the composed object self. All vals of the trait are lazy.
func (b *FunctionCheckBase) InitFunctionCheck(self FunctionCheck) {
 if self!=nil&&ScopedSourceProgramMarked(self.Program()){panic(SourceAnnotationInfoUnavailable{Stage:"source FunctionCheck native constructor held"})}
	b.functionCheckSelf = self
}

func (*FunctionCheckBase) Is_FunctionCheck() {}

// Variable name for the result variable used in post condition termination checks
func (b *FunctionCheckBase) resultVariableName() string {
 if b.sourceFunctionCheck!=nil{v,k:=sourceFunctionCheckVariableName(b,false);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source FunctionCheck result variable"})};return v}
	return b.resultVariableName_.Get(func() string { return b.functionCheckSelf.UniqueName("$result") })
}

// Variable (name) used to distinguish between inhale and exhale branches (required for InhaleExhale Expression)
func (b *FunctionCheckBase) condInExVariableName() string {
 if b.sourceFunctionCheck!=nil{v,k:=sourceFunctionCheckVariableName(b,true);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source FunctionCheck condition variable"})};return v}
	return b.condInExVariableName_.Get(func() string { return b.functionCheckSelf.UniqueName("$condInEx") })
}

func (b *FunctionCheckBase) getFunctionDecreasesSpecification(functionName string) *DecreasesSpecification {
 if b.sourceFunctionCheck!=nil{v,k:=sourceFunctionSpecByName(b,functionName);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source FunctionCheck specification"})};return v}
	if f, ok := b.functionCheckSelf.Program().FindFunctionOptionally(functionName).Unpack(); ok {
		return DecreasesSpecificationObj.FromNode(f)
	}
	return DecreasesSpecificationObj.Apply()
}

// GenerateProofMethods generates a termination proof methods for a given function and adds it to the program
//
// @param f function
func (b *FunctionCheckBase) GenerateProofMethods(f *Function, respectFuncPermAmounts bool) []*Method {
 if b.sourceFunctionCheck!=nil{v,k:=sourceFunctionProofMethods(b,f,respectFuncPermAmounts);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source FunctionCheck proof transformation held"})};return v.Values()}
	self := b.functionCheckSelf

	if b.getFunctionDecreasesSpecification(f.Name()).Tuple().IsEmpty() {
		// no decreases tuple was defined, hence no proof methods required
		return nil
	}
	// decreases tuple is defined, hence proof methods are required

	requireNestedInfo := self.ContainsPredicateInstances(DecreasesSpecificationObj.FromNode(f))
	_ = DecreasesSpecificationObj.FromNode(f).ProductElements() // upstream discards this productIterator as well

	var proofMethods []*Method

	if body, ok := f.Body().Unpack(); ok {
		// method proving termination of the functions body.
		proofMethodName := self.UniqueName(f.Name() + "_termination_proof")

		context := NewFContext(b, f)

		var proofMethodBody Stmt
		{
			stmt := Simplifier.Simplify[Stmt](self.TransformExp(body, context, false), false)
			if requireNestedInfo {
				proofMethodBody = rt.As[Stmt](self.AddNestedPredicateInformation().Execute(stmt))
			} else {
				proofMethodBody = stmt
			}
		}

		if !rt.Equal(proofMethodBody, Statements.EmptyStmt()) {
			proofMethod := NewMethod(proofMethodName, f.formalArgs, nil, f.Pres(), nil,
				rt.Some(NewSeqn([]Stmt{proofMethodBody}, nil, NoPosition, NoInfo, NoTrafos)),
				NoPosition, f.Info(), NoTrafos)

			proofMethods = append(proofMethods, proofMethod)
		}
	}

	if len(f.Posts()) != 0 {
		// method proving termination of postconditions.
		proofMethodName := self.UniqueName(f.Name() + "_posts_termination_proof")
		context := NewFContext(b, f)

		resultVariable := NewLocalVarDecl(b.resultVariableName(), f.Typ(), f.Result().Pos(), f.Result().Info(), NewNodeTrafo(f.Result()))

		// replace all Result nodes with the result variable.
		// and concatenate all posts
		posts := rt.ReduceLeft(
			rt.Map1(f.Posts(), func(p Exp) Exp {
				return rt.As[Exp](ViperStrategyObj.Slim(func(n Node) (Node, bool) {
					if _, ok := n.(*Result); ok {
						return resultVariable.LocalVar(), true
					}
					return nil, false
				}, Traverse.BottomUp()).Execute(p))
			}),
			func(e Exp, p Exp) Exp { return NewAnd(e, p, e.Pos(), NoInfo, NoTrafos) })

		var proofMethodBody Stmt
		{
			stmt := Simplifier.Simplify[Stmt](self.TransformExp(posts, context, false), false)
			if requireNestedInfo {
				proofMethodBody = rt.As[Stmt](self.AddNestedPredicateInformation().Execute(stmt))
			} else {
				proofMethodBody = stmt
			}
		}

		if !rt.Equal(proofMethodBody, Statements.EmptyStmt()) {
			proofMethod := NewMethod(proofMethodName, f.formalArgs, nil, f.Pres(), nil,
				rt.Some(NewSeqn([]Stmt{proofMethodBody}, []Declaration{resultVariable, context.ConditionInEx().Get()}, NoPosition, NoInfo, NoTrafos)),
				NoPosition, f.Info(), NoTrafos)

			proofMethods = append(proofMethods, proofMethod)
		}
	}

	if len(f.Pres()) != 0 {
		proofMethodName := self.UniqueName(f.Name() + "_pres_termination_proof")
		context := NewFContext(b, f)

		// concatenate all pres
		pres := rt.ReduceLeft(f.Pres(), func(e Exp, p Exp) Exp { return NewAnd(e, p, e.Pos(), NoInfo, NoTrafos) })

		proofMethodBody := Simplifier.Simplify[Stmt](self.TransformExp(pres, context, true), false)

		if !rt.Equal(proofMethodBody, Statements.EmptyStmt()) {
			proofMethod := NewMethod(proofMethodName, f.formalArgs, nil, nil, nil,
				rt.Some(NewSeqn([]Stmt{proofMethodBody}, []Declaration{context.ConditionInEx().Get()}, NoPosition, NoInfo, NoTrafos)),
				NoPosition, f.Info(), NoTrafos)

			proofMethods = append(proofMethods, proofMethod)
		}
	}

	if respectFuncPermAmounts {
		return proofMethods
	}
	return rt.Map1(proofMethods, func(m *Method) *Method {
		return FunctionCheck_RemoveConcretePermissionAmounts(self, m)
	})
}

// FunctionCheck_RemoveConcretePermissionAmounts: Given a method, removes all concrete permission amounts and
// replaces them with wildcard if they are positive, otherwise with none.
// The transformation is only defined for language constructs that are expected to occur in methods generated
// to check function termination, i.e., it assumes there are no fold statements, no method calls, no permission
// introspection etc. It would be unsound in the presence of permission introspection, and possibly incomplete
// in the presence of method calls etc.
func FunctionCheck_RemoveConcretePermissionAmounts[N Node](self FunctionCheck, n N) N {
	isWildcard := func(e Exp) bool { _, ok := e.(*WildcardPerm); return ok }
	// p.transform{case WildcardPerm() => FullPerm()()}
	wildcardToFull := func(p Exp) Exp {
		return rt.As[Exp](p.Transform(func(n Node) (Node, bool) {
			if _, ok := n.(*WildcardPerm); ok {
				return NewFullPerm(NoPosition, NoInfo, NoTrafos), true
			}
			return nil, false
		}, Traverse.Innermost()))
	}
	someWildcard := func() rt.Option[Exp] {
		return rt.Some[Exp](NewWildcardPerm(NoPosition, NoInfo, NoTrafos))
	}

	return rt.As[N](n.Transform(func(n Node) (Node, bool) {
		switch x := n.(type) {
		case *Unfold:
			// Assume the permission amount is strictly positive; if not, there will be a verification error anyway.
			pap := x.Acc()
			return NewUnfold(NewPredicateAccessPredicate(pap.loc, someWildcard(), pap.Pos(), pap.Info(), pap.ErrT()), x.Pos(), x.Info(), x.ErrT()), true

		case *Unfolding:
			pap := x.Acc()
			return NewUnfolding(NewPredicateAccessPredicate(pap.loc, someWildcard(), pap.Pos(), pap.Info(), pap.ErrT()), x.Body(), x.Pos(), x.Info(), x.ErrT()), true

		case *PredicateAccessPredicate:
			if x.PermExp().Exists(isWildcard) {
				return nil, false
			}
			papWc := NewPredicateAccessPredicate(x.loc, someWildcard(), x.Pos(), x.Info(), x.ErrT())
			p, ok := x.PermExp().Unpack()
			if !ok {
				return papWc, true
			}
			// Condition under which the amount is strictly positive; transform wildcard to write because wildcard
			// must not be used outside acc(...) and since arithmetic involving wildcards is forbidden, any positive amount
			// should behave exactly like wildcard.
			condition := Simplifier.Simplify[Exp](NewPermLtCmp(NewNoPerm(NoPosition, NoInfo, NoTrafos), wildcardToFull(p), NoPosition, NoInfo, NoTrafos), false)
			switch condition.(type) {
			case *TrueLit:
				return papWc, true
			case *FalseLit:
				return NewTrueLit(NoPosition, NoInfo, NoTrafos), true
			default:
				return NewImplies(condition, papWc, x.Pos(), x.Info(), x.ErrT()), true
			}

		case *FieldAccessPredicate:
			if x.PermExp().Exists(isWildcard) {
				return nil, false
			}
			fapWc := NewFieldAccessPredicate(x.loc, someWildcard(), x.Pos(), x.Info(), x.ErrT())
			p, ok := x.PermExp().Unpack()
			if !ok {
				return fapWc, true
			}
			condition := Simplifier.Simplify[Exp](NewPermLtCmp(NewNoPerm(NoPosition, NoInfo, NoTrafos), wildcardToFull(p), NoPosition, NoInfo, NoTrafos), false)
			switch condition.(type) {
			case *TrueLit:
				return fapWc, true
			case *FalseLit:
				return NewTrueLit(NoPosition, NoInfo, NoTrafos), true
			default:
				return NewImplies(condition, fapWc, x.Pos(), x.Info(), x.ErrT()), true
			}

		case *Forall:
			matched, ok := SourceQuantifiedPermissionAssertion.Unapply(x).Unpack()
			if !ok {
				return nil, false
			}
			// Handle this case explicitly to preserve QP format expected in the AST.
			// If we do not do this, we could get QP assertions like
			// forall vars :: lhs ==> (none < p == acc(loc, p))
			// which the backends cannot handle. So we merge the implications into
			// forall vars :: lhs && none < p ==> acc(loc, p)
			lhs, rhs := matched.F2.Left(), matched.F2.Right()
			rhsTransformed := FunctionCheck_RemoveConcretePermissionAmounts[Exp](self, rhs)
			var completeImplies *Implies
			if i, ok := rhsTransformed.(*Implies); ok {
				newLhs, newRhs := i.Left(), i.Right()
				completeLhs := NewAnd(lhs, newLhs, lhs.Pos(), lhs.Info(), lhs.ErrT())
				completeImplies = NewImplies(completeLhs, newRhs, i.Pos(), i.Info(), i.ErrT())
			} else {
				r := rhsTransformed
				completeImplies = NewImplies(lhs, rhsTransformed, r.Pos(), r.Info(), r.ErrT())
			}
			return NewForall(x.Variables(), x.Triggers(), completeImplies, x.Pos(), x.Info(), x.ErrT()), true
		}
		return nil, false
	}, Traverse.TopDown()))
}

// TransformExp adds case FuncApp
// Checks if the termination measure decreases in every function call (to a possibly
// recursive call)
//
// @return a statement representing the expression
func (b *FunctionCheckBase) TransformExp(e Exp, c ExpressionContext, inhaleExp bool) Stmt {
 if b.sourceFunctionCheck!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source FunctionCheck transformExp held"})}
	self := b.functionCheckSelf

	functionCall, isFuncApp := e.(*FuncApp)
	context, isFunctionContext := c.(FunctionContext)
	if !isFuncApp || !isFunctionContext {
		// super.transformExp: ExpTransformer precedes FunctionCheck in the linearization
		return ExpTransformer_TransformExp(self, e, c, inhaleExp)
	}

	var stmts []Stmt

	// check the arguments
	termChecksOfArgs := rt.Map1(functionCall.GetArgs(), func(a Exp) Stmt { return self.TransformExp(a, context, false) })
	stmts = append(stmts, termChecksOfArgs...)

	if callerTuple, ok := b.getFunctionDecreasesSpecification(context.FunctionName()).Tuple().Unpack(); ok {
		callee := self.Program().FindFunction(functionCall.Funcname())
		calleeArgs := functionCall.GetArgs()

		// map of parameters in the called function to parameters in the current functions (for substitution)
		mapFormalArgsToCalledArgs := rt.MapOf(rt.Zip(
			rt.Map1(callee.formalArgs, func(d *LocalVarDecl) *LocalVar { return d.LocalVar() }),
			rt.Up[Node](calleeArgs))...)
		replaceFormalArgs := func(x Exp) Exp { return rt.As[Exp](Node_Replace2[*LocalVar](x, mapFormalArgsToCalledArgs)) }
		old := func(x Exp) Exp { return NewOld(x, NoPosition, NoInfo, NoTrafos) }
		calleeDec := b.getFunctionDecreasesSpecification(callee.Name())

		if context.MutuallyRecursiveFuncs().Contains(callee) {
			// potentially recursive call

			// error transformer
			errTrafo := NewErrTrafo(func(d AbstractVerificationError) (AbstractVerificationError, bool) {
				if failed, ok := d.(*AssertFailed); ok {
					return NewFunctionTerminationError(functionCall, failed.Reason(), failed.Cached()), true
				}
				return d, true
			})

			reasonTrafoFactory := NewReasonTrafoFactory(callerTuple)

			// old expressions are needed to access predicates which were unfolded but now have to be accessed
			// e.g. in the tuple or the condition
			oldTupleCondition := callerTuple.Condition().Map(old)

			oldTupleExpressions := rt.Map1(callerTuple.TupleExpressions(), old)

			var checks []Stmt
			if calleeTuple, ok := calleeDec.Tuple().Unpack(); ok {
				// reason would be the callee's defined tuple
				reTrafo := reasonTrafoFactory.GenerateTupleConditionFalse(calleeTuple)

				conditionAssertion := self.CreateConditionCheck(oldTupleCondition,
					calleeTuple.Condition().Map(replaceFormalArgs), errTrafo, reTrafo)

				tupleAssertion := self.CreateTupleCheck(oldTupleCondition, oldTupleExpressions,
					rt.Map1(calleeTuple.TupleExpressions(), replaceFormalArgs),
					errTrafo, reasonTrafoFactory)

				checks = []Stmt{conditionAssertion, tupleAssertion}
			} else {
				// reason would be the callee's definition
				reTrafo := reasonTrafoFactory.GenerateTupleConditionFalse(callee)
				checks = []Stmt{self.CreateConditionCheck(oldTupleCondition, rt.Some[Exp](NewFalseLit(NoPosition, NoInfo, NoTrafos)), errTrafo, reTrafo)}
			}

			stmts = append(stmts, checks...)

		} else {
			// call is not recursive

			errTrafo := NewErrTrafo(func(d AbstractVerificationError) (AbstractVerificationError, bool) {
				if failed, ok := d.(*AssertFailed); ok {
					return NewFunctionTerminationError(functionCall, failed.Reason(), failed.Cached()), true
				}
				return d, true
			})

			reasonTrafoFactory := NewReasonTrafoFactory(callerTuple)

			// reason would be the callee's definition
			reTrafo := reasonTrafoFactory.GenerateTerminationConditionFalse(callee)

			oldTupleCondition := callerTuple.Condition().Map(old)
			assertion := self.CreateConditionCheck(oldTupleCondition,
				rt.Some(replaceFormalArgs(calleeDec.GetTerminationCondition())),
				errTrafo, reTrafo)

			stmts = append(stmts, assertion)
		}
	} else {
		// no tuple is defined, hence, nothing must be checked
		// should not happen
	}
	return NewSeqn(stmts, nil, NoPosition, NoInfo, NoTrafos)
}

// FContext is the context creator: private case class FContext(override val function: Function) extends FunctionContext.
type FContext struct {
 sourceFunctionContext *sourceFunctionContextOwner
	function               *Function
	conditionInEx          rt.Option[*LocalVarDecl]
	functionName           string
	mutuallyRecursiveFuncs rt.Set[*Function]
}

// NewFContext takes the enclosing FunctionCheck instance of the inner case class as its first argument.
func NewFContext(outer *FunctionCheckBase, function *Function) *FContext {
 if outer.sourceFunctionCheck!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source FContext SCC projection held"})}
	x := &FContext{function: function}
	x.conditionInEx = rt.Some(NewLocalVarDecl(outer.condInExVariableName(), Bool, NoPosition, NoInfo, NoTrafos))
	x.functionName = function.Name()
	x.mutuallyRecursiveFuncs = rt.Find(outer.mutuallyRecursiveFunctions(), func(s rt.Set[*Function]) bool { return s.Contains(function) }).Get()
	return x
}

func (*FContext) Is_ExpressionContext()                         {}
func (*FContext) Is_FunctionContext()                           {}
func (x *FContext) Function() *Function                         { return x.function }
func (x *FContext) ConditionInEx() rt.Option[*LocalVarDecl]     { return x.conditionInEx }
func (x *FContext) FunctionName() string                        { return x.functionName }
func (x *FContext) MutuallyRecursiveFuncs() rt.Set[*Function]{if x.sourceFunctionContext!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source FContext recursive Set native projection held"})};return x.mutuallyRecursiveFuncs}
func (*FContext) ProductPrefix() string                         { return "FContext" }
func (x *FContext) ProductElements() []any                      { return []any{x.function} }

// FunctionContext is the context used to create proof method
type FunctionContext interface {
	ExpressionContext
	Is_FunctionContext()
	Function() *Function
	FunctionName() string

	MutuallyRecursiveFuncs() rt.Set[*Function]
}

func (b *FunctionCheckBase) mutuallyRecursiveFunctions() []rt.Set[*Function] {
	if b.sourceFunctionCheck!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source FunctionCheck SCC native projection held"})}
 return b.mutuallyRecursiveFunctions_.Get(func() any {
		return CallGraph.MutuallyRecursiveVertices(b.functionCallGraph())
	}).([]rt.Set[*Function])
}

func (b *FunctionCheckBase) functionCallGraph() *jgrapht.DefaultDirectedGraph[*Function] {
	if b.sourceFunctionCheck!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source FunctionCheck graph native projection held"})}
 return b.functionCallGraph_.Get(func() any {
		program := b.functionCheckSelf.Program()
		graph := jgrapht.NewDefaultDirectedGraph[*Function]()

		for _, f := range program.Functions() {
			graph.AddVertex(f)
		}

		process := func(f *Function, n Node) {
			Node_Visit(n, func(m Node) (bool, bool) {
				if app, ok := m.(*FuncApp); ok {
					return graph.AddEdge(f, rt.As[*Function](app.Func()(program))), true
				}
				return false, false
			})
		}

		for _, f := range program.Functions() {
			for _, n := range rt.Concat(f.Pres(), f.Posts(), f.Body().ToSeq()) {
				process(f, n)
			}
		}
		return graph
	}).(*jgrapht.DefaultDirectedGraph[*Function])
}
