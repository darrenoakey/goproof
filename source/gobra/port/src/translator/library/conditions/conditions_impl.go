// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/translator/library/conditions/ConditionsImpl.scala (Gobra commit baa53cceb32035d0edf36bad9f132a92a16d8d06).
// Error transformations use the reporting package’s source metadata extractor.
package conditions

import (
	"gobra-direct/reporting"
	"gobra-direct/translator/names"
	"gobra-direct/viper/rt"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    in "gobra-direct/ast/ast_internal"
	ast "gobra-direct/viper/silver"
)

// One immutable cell of FunctionGeneratorWithoutContext.generatedMember.
type typedAssertFunctionCons struct {
    head *ast.Function
    tail *typedAssertFunctionCons
}

// ConditionsImpl is the Go port of class ConditionsImpl extends Conditions.
type ConditionsImpl struct {
	assertFunction   *ast.Function
	isAssertFuncUsed bool
	typedAssertFuncs typedAssertCache
	generatedTyped   *typedAssertFunctionCons
    sourceMode bool
}

// NewConditionsImpl builds the eager assertion function and the type-indexed generator.
func NewConditionsImpl() *ConditionsImpl { return newConditionsImpl(false) }

// Same actual eager assertion constructor; the source default config can
// select its sole typed function cache at the original component slot.
func NewScopedSourceConditionsImpl() *ConditionsImpl { return newConditionsImpl(true) }

func newConditionsImpl(sourceMode bool) *ConditionsImpl {
	pos, info, errT := ast.NoPosition, ast.NoInfo, ast.NoTrafos
	b := ast.NewLocalVarDecl("b", ast.Bool, pos, info, errT)
	var decreases *ast.DecreasesTuple
    if sourceMode{decreases=ast.NewScopedSourceEmptyDecreasesTuple(pos,info,errT)}else{decreases=ast.NewDecreasesTuple(nil,rt.None[ast.Exp](),pos,info,errT)}
    var assertFunction *ast.Function
    if sourceMode{
        name:=names.AssertFunc
        args:=sourcewriterlist.Literal(b)
        typ:=ast.Bool
        pres:=sourcewriterlist.Literal[ast.Exp](b.LocalVar(),decreases)
        posts:=sourcewriterlist.Nil[ast.Exp]()
        body:=sourceoption.Some[ast.Exp](ast.NewTrueLit(pos,info,errT))
        assertFunction=sourceConditionFunction(name,typ,ast.ScopedSourceLibraryFunctionFields{Args:args,Pres:pres,Posts:posts,Body:body},pos,info,errT)
    }else{
        assertFunction=ast.NewFunction(names.AssertFunc,[]*ast.LocalVarDecl{b},ast.Bool,[]ast.Exp{b.LocalVar(),decreases},nil,rt.Some[ast.Exp](ast.NewTrueLit(pos,info,errT)),pos,info,errT)
    }

	var cache typedAssertCache
    if sourceMode{cache=newSourceTypedAssertCache()}else{cache=&legacyTypedAssertCache{}}
    return &ConditionsImpl{assertFunction:assertFunction,typedAssertFuncs:cache,sourceMode:sourceMode}
}

func (c *ConditionsImpl) typedAssertFunction(t ast.Type) *ast.Function {
	if fn, ok := c.typedAssertFuncs.get(t); ok {
		return fn
	}
	pos, info, errT := ast.NoPosition, ast.NoInfo, ast.NoTrafos
	b := ast.NewLocalVarDecl("b", ast.Bool, pos, info, errT)
	y := ast.NewLocalVarDecl("y", t, pos, info, errT)
	var decreases *ast.DecreasesTuple
    if c.sourceMode{decreases=ast.NewScopedSourceEmptyDecreasesTuple(pos,info,errT)}else{decreases=ast.NewDecreasesTuple(nil,rt.None[ast.Exp](),pos,info,errT)}
    var fn *ast.Function
    if c.sourceMode{
        name:=names.TypedAssertFunc(t)
        args:=sourcewriterlist.Literal(b,y)
        pres:=sourcewriterlist.Literal[ast.Exp](b.LocalVar(),decreases)
        posts:=sourcewriterlist.Nil[ast.Exp]()
        body:=sourceoption.Some[ast.Exp](y.LocalVar())
        fn=sourceConditionFunction(name,t,ast.ScopedSourceLibraryFunctionFields{Args:args,Pres:pres,Posts:posts,Body:body},pos,info,errT)
    }else{
        fn=ast.NewFunction(names.TypedAssertFunc(t),[]*ast.LocalVarDecl{b,y},t,[]ast.Exp{b.LocalVar(),decreases},nil,rt.Some[ast.Exp](y.LocalVar()),pos,info,errT)
    }
	c.typedAssertFuncs.put(t,fn)
	c.generatedTyped = &typedAssertFunctionCons{head:fn,tail:c.generatedTyped}
	return fn
}

// Finalize emits the ordinary assertion helper only when used, then the typed helpers.
func (c *ConditionsImpl) Finalize(addMemberFn func(ast.Member)) {
	if c.isAssertFuncUsed {
		addMemberFn(c.assertFunction)
	}
	for cell:=c.generatedTyped;cell!=nil;cell=cell.tail {
		addMemberFn(cell.head)
	}
}

// Assert returns true, but asserts that the argument holds.
func (c *ConditionsImpl) Assert(x ast.Exp) ast.Exp {
	c.isAssertFuncUsed = true
    if c.sourceMode{
        fn:=c.assertFunction
        args:=sourcewriterlist.Literal[ast.Exp](x)
        result,known:=ast.ScopedSourceFuncAppListApply(fn,args,x.Pos(),x.Info(),x.ErrT())
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source assertion FuncApp"})};return result
    }
	return ast.FuncAppObj.Apply(c.assertFunction, []ast.Exp{x}, x.Pos(), x.Info(), x.ErrT())
}

// AssertWithReason is the Scala overload assert(x, trans).
func (c *ConditionsImpl) AssertWithReason(x ast.Exp, trans func(*reporting.SourceVerifierInfo, ast.ErrorReason) reporting.VerificationError) (ast.Exp, reporting.ErrorTransformer) {
	res := c.Assert(x)
	return res, assertionError(res, trans,c.sourceMode)
}

// AssertCond returns exp, but asserts that cond holds.
func (c *ConditionsImpl) AssertCond(cond, exp ast.Exp, trans func(*reporting.SourceVerifierInfo, ast.ErrorReason) reporting.VerificationError) (ast.Exp, reporting.ErrorTransformer) {
	// The curried source generator's arguments and metadata are evaluated
	// before its apply body consults the type-indexed cache.
    if c.sourceMode{
        args:=in.NewSourceDesugarResultVectorFromMappedResult([]ast.Exp{cond,exp})
        t:=exp.Typ()
        pos,info,errT:=exp.Pos(),exp.Info(),exp.ErrT()
        fn:=c.typedAssertFunction(t)
        actual,known:=ast.ScopedSourceFuncAppFromWriterVector(args.SourceEffects())
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source typed assertion args Vector"})}
        result,known:=ast.ScopedSourceNewFuncAppVector(fn.Name(),actual,pos,info,fn.Typ(),errT)
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source typed assertion FuncApp"})}
        return result,assertionError(result,trans,true)
    }
	args := []ast.Exp{cond, exp}
	t := exp.Typ()
	pos, info, errT := exp.Pos(), exp.Info(), exp.ErrT()
	fn := c.typedAssertFunction(t)
	res := ast.FuncAppObj.Apply(fn, args, pos, info, errT)
	return res, assertionError(res, trans,c.sourceMode)
}

func assertionError(app ast.Exp, trans func(*reporting.SourceVerifierInfo, ast.ErrorReason) reporting.VerificationError,sourceMode bool) reporting.ErrorTransformer {
	return func(err ast.VerificationError) (reporting.VerificationError, bool) {
		failed, ok := err.(*ast.PreconditionInAppFalse)
		if !ok {
			return nil, false
		}
		// Scala evaluates Source(info) as part of the pattern before its
		// causedBy guard.
		info, ok := reporting.Source(failed.OffendingNode())
		if !ok {
			return nil, false
		}
		reason := failed.Reason()
        var caused bool
        if sourceMode{caused=reporting.ScopedSourceCausedBy(failed,app)}else{caused=reporting.CausedBy(failed,app)}
		if !caused {
			return nil, false
		}
		return trans(info, reason), true
	}
}

func sourceConditionFunction(name string,typ ast.Type,f ast.ScopedSourceLibraryFunctionFields,pos ast.Position,info ast.Info,errT ast.ErrorTrafo)*ast.Function{
 result,known:=ast.NewScopedSourceLibraryFunction(name,typ,f,pos,info,errT)
 if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Conditions Function"})};return result
}
