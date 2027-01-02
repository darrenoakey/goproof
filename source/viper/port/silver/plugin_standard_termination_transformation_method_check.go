// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/termination/transformation/MethodCheck.scala
// Pin: 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74

package silver

import (
	"strconv"

	"gobra-direct/viper/deps/jgrapht"
	"gobra-direct/viper/rt"
)

// MethodCheck creates termination checks for methods.
// It is the trait MethodCheck extends ProgramManager with DecreasesCheck with NestedPredicates with ErrorReporter.
type MethodCheck interface {
	ProgramManager
	DecreasesCheck
	NestedPredicates
	ErrorReporter
	Is_MethodCheck()
	// TransformMethod is protected in Scala.
	TransformMethod(m *Method) *Method
}

// MethodCheckBase holds the state and concrete members of the trait MethodCheck.
// It is a mixin: members of the other traits are reached through methodCheckSelf, so that only
// ProgramManagerBase carries the rt.SelfHolder of the composed object.
type MethodCheckBase struct {
 sourceMethodCheck *sourceMethodCheckOwner
	methodCheckSelf MethodCheck

	whileCounter int32

	mutuallyRecursiveMethods_ rt.Lazy[any]
	methodCallGraph_          rt.Lazy[any]
}

// InitMethodCheck runs the trait body for the composed object self.
func (b *MethodCheckBase) InitMethodCheck(self MethodCheck) {
 if self!=nil&&ScopedSourceProgramMarked(self.Program()){panic(SourceAnnotationInfoUnavailable{Stage:"source MethodCheck native constructor held"})}
	b.methodCheckSelf = self
	b.whileCounter = 1
}

func (*MethodCheckBase) Is_MethodCheck() {}

func (b *MethodCheckBase) getMethodDecreasesSpecification(method string) *DecreasesSpecification {
 if b.sourceMethodCheck!=nil{v,k:=sourceMethodSpecByName(b,method);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source MethodCheck specification"})};return v}
	if f, ok := b.methodCheckSelf.Program().FindMethodOptionally(method).Unpack(); ok {
		return DecreasesSpecificationObj.FromNode(f)
	}
	return DecreasesSpecificationObj.Apply()
}

func (b *MethodCheckBase) getWhileDecreasesSpecification(w *While) *DecreasesSpecification {
 if b.sourceMethodCheck!=nil{v,k:=sourceDecreasesSpecificationFromNode(w);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source MethodCheck while specification"})};return v}
	return DecreasesSpecificationObj.FromNode(w)
}

func (b *MethodCheckBase) TransformMethod(m *Method) *Method {
 if b.sourceMethodCheck!=nil{v,k:=sourceMethodTransformMethod(b,m);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source MethodCheck body transformation held"})};return v}
	self := b.methodCheckSelf
	if body, ok := m.Body().Unpack(); ok {
		context := NewMContext(b, m)
		context.SetNestedRequired(self.ContainsPredicateInstances(DecreasesSpecificationObj.FromNode(m)))

		var newBody Stmt
		{
			stmt := rt.As[Stmt](b.methodStrategy(context).Execute(body))
			if context.NestedRequired() {
				newBody = rt.As[Stmt](self.AddNestedPredicateInformation().Execute(stmt))
			} else {
				newBody = stmt
			}
		}
		methodBody := NewSeqn([]Stmt{newBody}, nil, NoPosition, NoInfo, NoTrafos)
		method := NewMethod(m.name, m.formalArgs, m.formalReturns, m.pres, m.posts, rt.Some(methodBody), m.Pos(), m.Info(), m.ErrT())
		return method
	}
	return m
}

// methodCheck_StrategyContext is private type StrategyContext = ContextC[Node, MethodContext].
type methodCheck_StrategyContext = *ContextC[Node, MethodContext]

// methodStrategy returns the Strategy to be used to transform a methods body.
func (b *MethodCheckBase) methodStrategy(context MethodContext) Strategy[Node, methodCheck_StrategyContext] {
	return ViperStrategyObj.Context(b.methodTransformer(), context, Traverse.BottomUp()).RecurseFunc(b.avoidExpressions())
}

func (b *MethodCheckBase) avoidExpressions() rt.PF[Node, []any] {
	return func(n Node) ([]any, bool) {
		if _, ok := n.(Exp); ok {
			return nil, true
		}
		return nil, false
	}
}

func (b *MethodCheckBase) methodTransformer() rt.PF[rt.Tuple2[Node, methodCheck_StrategyContext], rt.Tuple2[Node, methodCheck_StrategyContext]] {
	self := b.methodCheckSelf
	old := func(x Exp) Exp { return NewOld(x, NoPosition, NoInfo, NoTrafos) }

	return func(nc rt.Tuple2[Node, methodCheck_StrategyContext]) (rt.Tuple2[Node, methodCheck_StrategyContext], bool) {
		ctxt := nc.F2
		switch x := nc.F1.(type) {
		case *MethodCall:
			mc := x
			if ctxt.C().MutuallyRecursiveMeths().Contains(self.Program().FindMethod(mc.MethodName())) {
				// possibly recursive call
				context := ctxt.C()

				if callerTuple, ok := b.getMethodDecreasesSpecification(context.MethodName()).Tuple().Unpack(); ok { // check that called method decreases tuple under the methods tuple condition
					calledMethod := self.Program().FindMethod(mc.MethodName())
					mapFormalArgsToCalledArgs := rt.MapOf(rt.Zip(
						rt.Map1(calledMethod.formalArgs, func(d *LocalVarDecl) *LocalVar { return d.LocalVar() }),
						rt.Up[Node](mc.Args()))...)
					replaceFormalArgs := func(e Exp) Exp { return rt.As[Exp](Node_Replace2[*LocalVar](e, mapFormalArgsToCalledArgs)) }
					calleeDec := b.getMethodDecreasesSpecification(mc.MethodName())

					errTrafo := NewErrTrafo(func(d AbstractVerificationError) (AbstractVerificationError, bool) {
						if failed, ok := d.(*AssertFailed); ok {
							return NewMethodTerminationError(mc, failed.Reason(), failed.Cached()), true
						}
						return d, true
					})

					reasonTrafoFactory := NewReasonTrafoFactory(callerTuple)

					oldTupleCondition := callerTuple.Condition().Map(old)
					oldTupleExp := rt.Map1(callerTuple.TupleExpressions(), old)

					var checks []Stmt
					if calleeTuple, ok := calleeDec.Tuple().Unpack(); ok {
						// reason would be the callee's defined tuple
						reTrafo := reasonTrafoFactory.GenerateTupleConditionFalse(calleeTuple)

						conditionAssertion := self.CreateConditionCheck(oldTupleCondition,
							calleeTuple.Condition().Map(replaceFormalArgs),
							errTrafo, reTrafo)

						tupleAssertion := self.CreateTupleCheck(oldTupleCondition, oldTupleExp,
							rt.Map1(calleeTuple.TupleExpressions(), replaceFormalArgs),
							errTrafo, reasonTrafoFactory)

						checks = []Stmt{conditionAssertion, tupleAssertion}
					} else {
						// reason would be the callee's definition
						reTrafo := reasonTrafoFactory.GenerateTupleConditionFalse(calledMethod)
						checks = []Stmt{self.CreateConditionCheck(oldTupleCondition, rt.Some[Exp](NewFalseLit(NoPosition, NoInfo, NoTrafos)), errTrafo, reTrafo)}
					}

					return rt.T2[Node, methodCheck_StrategyContext](NewSeqn(rt.Concat(checks, []Stmt{mc}), nil, mc.Pos(), NoInfo, NewNodeTrafo(mc)), ctxt), true
				}
				// no tuple is defined, hence no checks are done.
				return rt.T2[Node, methodCheck_StrategyContext](mc, ctxt), true
			}

			// non-recursive call
			context := ctxt.C()

			if methodTuple, ok := b.getMethodDecreasesSpecification(context.MethodName()).Tuple().Unpack(); ok { // check that called method terminates under the methods tuple condition
				calledMethod := self.Program().FindMethod(mc.MethodName())
				mapFormalArgsToCalledArgs := rt.MapOf(rt.Zip(
					rt.Map1(calledMethod.formalArgs, func(d *LocalVarDecl) *LocalVar { return d.LocalVar() }),
					rt.Up[Node](mc.Args()))...)
				decDest := b.getMethodDecreasesSpecification(mc.MethodName())

				errTrafo := NewErrTrafo(func(d AbstractVerificationError) (AbstractVerificationError, bool) {
					if failed, ok := d.(*AssertFailed); ok {
						return NewMethodTerminationError(mc, failed.Reason(), failed.Cached()), true
					}
					return d, true
				})

				reasonTrafoFactory := NewReasonTrafoFactory(methodTuple)
				// reason would be the callee's definition
				reTrafo := reasonTrafoFactory.GenerateTerminationConditionFalse(calledMethod)

				oldTupleCondition := methodTuple.Condition().Map(old)

				assertion := self.CreateConditionCheck(oldTupleCondition,
					rt.Some(rt.As[Exp](Node_Replace2[*LocalVar](decDest.GetTerminationCondition(), mapFormalArgsToCalledArgs))),
					errTrafo, reTrafo)

				return rt.T2[Node, methodCheck_StrategyContext](NewSeqn([]Stmt{assertion, mc}, nil, mc.Pos(), NoInfo, NewNodeTrafo(mc)), ctxt), true
			}
			// no tuple is defined, hence no checks are done.
			return rt.T2[Node, methodCheck_StrategyContext](mc, ctxt), true

		case *While:
			w := x
			if self.ContainsPredicateInstances(DecreasesSpecificationObj.FromNode(w)) {
				ctxt.C().SetNestedRequired(true)
			}

			if Info_GetUniqueInfo[*Transformed](w.Info()).IsDefined() {
				// already traversed this while loop and already added checks to it
				return rt.T2[Node, methodCheck_StrategyContext](w, ctxt), true
			}
			context := ctxt.C()
			decWhile := b.getWhileDecreasesSpecification(w)

			whileNumber := b.whileCounter
			b.whileCounter = b.whileCounter + 1
			whileName := "old_W" + strconv.FormatInt(int64(whileNumber), 10)

			// check that loop terminates under the methods tuple condition (if the loop is entered)
			var terminationCheck rt.Option[Stmt]
			if methodTuple, ok := b.getMethodDecreasesSpecification(context.MethodName()).Tuple().Unpack(); ok {
				errTrafo := NewErrTrafo(func(d AbstractVerificationError) (AbstractVerificationError, bool) {
					if failed, ok := d.(*AssertFailed); ok {
						return NewMethodTerminationError(w, failed.Reason(), failed.Cached()), true
					}
					return d, true
				})

				reasonTrafoFactory := NewReasonTrafoFactory(methodTuple)
				// reason would be the loop's definition
				reTrafo := reasonTrafoFactory.GenerateTerminationConditionFalse(w)

				oldCondition := NewOld(methodTuple.GetCondition(), NoPosition, NoInfo, NoTrafos)
				requiredTerminationCondition := NewAnd(oldCondition, w.Cond(), NoPosition, NoInfo, NoTrafos)

				assertion := self.CreateConditionCheck(rt.Some[Exp](requiredTerminationCondition),
					rt.Some(decWhile.GetTerminationCondition()),
					errTrafo, reTrafo)

				terminationCheck = rt.Some(assertion)
			} else {
				terminationCheck = rt.None[Stmt]()
			}

			var newBody *Seqn
			if whileTuple, ok := decWhile.Tuple().Unpack(); ok {
				// copy all expression in the decreases tuple to be used later
				// equivalent to labeled old but including variables
				var oldTupleCondition Exp
				conditionAssign := rt.None[*LocalVarAssign]()
				if condition, ok := whileTuple.Condition().Unpack(); ok {
					conditionCopy := NewLocalVar(self.UniqueName(whileName+"_C"), Bool, condition.Pos(), condition.Info(), condition.ErrT())
					assign := NewLocalVarAssign(conditionCopy, condition, condition.Pos(), condition.Info(), condition.ErrT())
					oldTupleCondition, conditionAssign = conditionCopy, rt.Some(assign)
				} else {
					oldTupleCondition = NewTrueLit(NoPosition, NoInfo, NoTrafos)
				}

				var oldTupleExps []Exp
				var tupleAssigns []*LocalVarAssign
				for i, exp := range whileTuple.TupleExpressions() {
					expCopy := NewLocalVar(self.UniqueName(whileName+"_T"+strconv.Itoa(i)), exp.Typ(), exp.Pos(), exp.Info(), exp.ErrT())
					assign := NewLocalVarAssign(expCopy, exp, expCopy.Pos(), expCopy.Info(), expCopy.ErrT())
					oldTupleExps = append(oldTupleExps, expCopy)
					tupleAssigns = append(tupleAssigns, assign)
				}

				assignments := rt.Concat(tupleAssigns, conditionAssign.ToSeq())
				scopedDeclarations := rt.Map1(assignments, func(a *LocalVarAssign) Declaration {
					return NewLocalVarDecl(a.lhs.Name(), a.Rhs().Typ(), NoPosition, NoInfo, NoTrafos)
				})

				errTrafo := NewErrTrafo(func(d AbstractVerificationError) (AbstractVerificationError, bool) {
					if failed, ok := d.(*AssertFailed); ok {
						return NewLoopTerminationError(whileTuple, failed.Reason(), failed.Cached()), true
					}
					return d, true
				})

				reasonTrafoFactory := NewReasonTrafoFactory(whileTuple)

				// reason would be the loops's defined tuple
				reTrafo := reasonTrafoFactory.GenerateTupleConditionFalse(whileTuple)

				// old tuple condition and
				requiredTerminationCondition := NewAnd(oldTupleCondition, w.Cond(), NoPosition, NoInfo, NoTrafos)

				// check that tuple condition still holds for the following iteration
				conditionAssertion := self.CreateConditionCheck(rt.Some[Exp](requiredTerminationCondition),
					whileTuple.Condition(),
					errTrafo, reTrafo)
				// check that the tuple decreased
				tupleCheck := self.CreateTupleCheck(rt.Some[Exp](requiredTerminationCondition), oldTupleExps,
					whileTuple.TupleExpressions(),
					errTrafo, reasonTrafoFactory)

				newBody = NewSeqn(rt.Concat(rt.Up[Stmt](assignments), []Stmt{w.Body(), conditionAssertion, tupleCheck}), scopedDeclarations, NoPosition, NoInfo, NoTrafos)
			} else {
				// no tuple is defined for the while loop, hence, nothing must be checked for the loop
				newBody = w.Body()
			}

			newWhile := NewWhile(w.Cond(), w.Invs(), newBody, w.Pos(), MakeInfoPair.Apply(NewTransformed(), w.Info()), w.ErrT())

			stmts := rt.Concat(terminationCheck.ToSeq(), []Stmt{newWhile})

			return rt.T2[Node, methodCheck_StrategyContext](NewSeqn(stmts, nil, NoPosition, NoInfo, NoTrafos), ctxt), true
		}
		return rt.Tuple2[Node, methodCheck_StrategyContext]{}, false
	}
}

// Transformed marks already traversed and transformed nodes.
// Used for while loops because a while node is potentially traversed twice.
type Transformed struct{ _ byte; sourceTransformed *sourceMethodTransformedInfo }

func NewTransformed() *Transformed { return &Transformed{} }

func (*Transformed) Is_Info()               {}
func (*Transformed) Comment() []string      { return nil }
func (*Transformed) IsCached() bool         { return false }
func (*Transformed) ProductPrefix() string  { return "Transformed" }
func (x *Transformed) ProductElements() []any { if x.sourceTransformed!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source Transformed native product held"})};return nil }

// MContext is private case class MContext(override val method: Method) extends MethodContext.
type MContext struct {
 sourceMethodContext *sourceMethodContextOwner
	MethodContextBase
	method                 *Method
	methodName             string
	mutuallyRecursiveMeths rt.Set[*Method]
}

// NewMContext takes the enclosing MethodCheck instance of the inner case class as its first argument.
func NewMContext(outer *MethodCheckBase, method *Method) *MContext {
 if outer!=nil&&outer.sourceMethodCheck!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source MethodCheck native MContext constructor held"})}
	x := &MContext{method: method}
	x.methodName = method.Name()
	x.mutuallyRecursiveMeths = rt.Find(outer.mutuallyRecursiveMethods(), func(s rt.Set[*Method]) bool { return s.Contains(method) }).Get()
	return x
}

func (x *MContext) Method() *Method                          { return x.method }
func (x *MContext) MethodName() string                       { return x.methodName }
func (x *MContext) MutuallyRecursiveMeths() rt.Set[*Method]  { if x.sourceMethodContext!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source MContext native SCC projection held"})};return x.mutuallyRecursiveMeths }
func (*MContext) ProductPrefix() string                      { return "MContext" }
func (x *MContext) ProductElements() []any                   { return []any{x.method} }

// MethodContext is the context used by the method strategy.
type MethodContext interface {
	Is_MethodContext()
	Method() *Method
	MethodName() string

	MutuallyRecursiveMeths() rt.Set[*Method]

	NestedRequired() bool
	SetNestedRequired(v bool)
}

// MethodContextBase holds var nestedRequired = false.
type MethodContextBase struct{ nestedRequired bool }

func (*MethodContextBase) Is_MethodContext()          {}
func (b *MethodContextBase) NestedRequired() bool     { return b.nestedRequired }
func (b *MethodContextBase) SetNestedRequired(v bool) { b.nestedRequired = v }

func (b *MethodCheckBase) mutuallyRecursiveMethods() []rt.Set[*Method] {
	if b.sourceMethodCheck!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source MethodCheck native SCC projection held"})}
	return b.mutuallyRecursiveMethods_.Get(func() any {
		return CallGraph.MutuallyRecursiveVertices(b.methodCallGraph())
	}).([]rt.Set[*Method])
}

func (b *MethodCheckBase) methodCallGraph() *jgrapht.DefaultDirectedGraph[*Method] {
	if b.sourceMethodCheck!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source MethodCheck native call graph projection held"})}
	return b.methodCallGraph_.Get(func() any {
		program := b.methodCheckSelf.Program()
		graph := jgrapht.NewDefaultDirectedGraph[*Method]()

		for _, m := range program.Methods() {
			graph.AddVertex(m)
		}

		process := func(m *Method, n Node) {
			Node_Visit(n, func(k Node) (bool, bool) {
				if call, ok := k.(*MethodCall); ok {
					return graph.AddEdge(m, program.FindMethod(call.MethodName())), true
				}
				return false, false
			})
		}

		for _, m := range program.Methods() {
			if body, ok := m.Body().Unpack(); ok {
				process(m, body)
			}
		}

		return graph
	}).(*jgrapht.DefaultDirectedGraph[*Method])
}
