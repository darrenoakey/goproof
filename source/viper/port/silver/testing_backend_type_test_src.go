// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/testing/BackendTypeTest.scala

package silver

import (
	"math/big"

	"gobra-direct/viper/rt"
)

// BackendTypeTest is the trait BackendTypeTest extends AnyFunSuite with Matchers with BeforeAndAfterAllConfigMap.
//
// The scalatest suite is represented by Tests, which lists the registered tests in order, and by
// BeforeAll and AfterAll; a runner calls BeforeAll, every test, then AfterAll. A failed assert panics.
type BackendTypeTest interface {
	Is_BackendTypeTest()
	Verifier() Verifier
	BeforeAll(configMap rt.Map[string, any])
	AfterAll(configMap rt.Map[string, any])
	Tests() []rt.Tuple2[string, func()]
	GenerateTypeCombinationTest(success bool) rt.Tuple2[*Program, *Assert]
	GenerateFieldTypeTest(success bool) rt.Tuple2[*Program, *Assert]
	GenerateFloatQPTest() *Program
	GenerateFloatOpTest(success bool) rt.Tuple2[*Program, *Assert]
	GenerateFloatMinMaxTest(success bool) rt.Tuple2[*Program, *Assert]
	GenerateFloatOpFunctionTest(success bool) rt.Tuple3[*Program, *Function, Exp]
	GeneratePredicateTest() *Program
	GenerateBvOpTest(success bool) rt.Tuple2[*Program, *Assert]
	GenerateBvOpTest2() *Program
	WrapInProgram(domains []*Domain, stmts []Stmt, params []*LocalVarDecl, vars []*LocalVarDecl, fields []*Field) *Program
}

type BackendTypeTestBase struct{ rt.SelfHolder }

func (b *BackendTypeTestBase) this() BackendTypeTest { return b.Self().(BackendTypeTest) }

func (*BackendTypeTestBase) Is_BackendTypeTest() {}

// backendTypeTestApp is BackendFuncApp(f, args)().
func backendTypeTestApp(f *DomainFunc, args ...Exp) Exp {
	return BackendFuncAppObj.Apply(f, args, NoPosition, NoInfo, NoTrafos)
}

// backendTypeTestLit is IntLit(i)().
func backendTypeTestLit(i int64) Exp { return NewIntLit(big.NewInt(i), NoPosition, NoInfo, NoTrafos) }

// backendTypeTestDomain returns the bitvector type and its empty domain, or those of the float type.
func backendTypeTestDomain(bitvector bool) (Type, *Domain) {
	if bitvector {
		return NewBVFactory(23).Typ(), NewBVFactory(23).ConstructDomain(nil)
	}
	return NewFloatFactory(23, 11, RoundingMode.RNE()).Typ(), NewFloatFactory(23, 11, RoundingMode.RNE()).ConstructDomain(nil)
}

func (b *BackendTypeTestBase) GenerateTypeCombinationTest(success bool) rt.Tuple2[*Program, *Assert] {
	t, domain := backendTypeTestDomain(success)
	p1_decl := NewLocalVarDecl("three", t, NoPosition, NoInfo, NoTrafos)
	p1_ref := p1_decl.LocalVar()
	p2_decl := NewLocalVarDecl("lol", NewSetType(t), NoPosition, NoInfo, NoTrafos)
	p2_ref := p2_decl.LocalVar()
	element_in_param := NewAnySetContains(p1_ref, p2_ref, NoPosition, NoInfo, NoTrafos)
	assume := NewInhale(element_in_param, NoPosition, NoInfo, NoTrafos)
	assert := NewAssert(element_in_param, NoPosition, NoInfo, NoTrafos)
	body := []Stmt{assert}
	if success {
		body = []Stmt{assume, assert}
	}
	return rt.T2(b.this().WrapInProgram([]*Domain{domain}, body, []*LocalVarDecl{p1_decl, p2_decl}, nil, nil), assert)
}

func (b *BackendTypeTestBase) GenerateFieldTypeTest(success bool) rt.Tuple2[*Program, *Assert] {
	t, domain := backendTypeTestDomain(!success)
	field := NewField("f", t, NoPosition, NoInfo, NoTrafos)
	p1_decl := NewLocalVarDecl("three", Ref, NoPosition, NoInfo, NoTrafos)
	p1_ref := p1_decl.LocalVar()
	p2_decl := NewLocalVarDecl("lol", NewSetType(t), NoPosition, NoInfo, NoTrafos)
	p2_ref := p2_decl.LocalVar()
	fieldAcc := NewFieldAccess(p1_ref, field, NoPosition, NoInfo, NoTrafos)
	perm := NewFieldAccessPredicate(fieldAcc, rt.Some[Exp](NewFullPerm(NoPosition, NoInfo, NoTrafos)), NoPosition, NoInfo, NoTrafos)
	element_in_param := NewAnySetContains(fieldAcc, p2_ref, NoPosition, NoInfo, NoTrafos)
	getPerm := NewInhale(perm, NoPosition, NoInfo, NoTrafos)
	assume := NewInhale(element_in_param, NoPosition, NoInfo, NoTrafos)
	assert := NewAssert(element_in_param, NoPosition, NoInfo, NoTrafos)
	body := []Stmt{getPerm, assert}
	if success {
		body = []Stmt{getPerm, assume, assert}
	}
	return rt.T2(b.this().WrapInProgram([]*Domain{domain}, body, []*LocalVarDecl{p1_decl, p2_decl}, nil, []*Field{field}), assert)
}

func (b *BackendTypeTestBase) GenerateFloatQPTest() *Program {
	rne := RoundingMode.RNE()
	fp := NewFloatFactory(24, 8, rne)
	fld := NewField("myfield", fp.Typ(), NoPosition, NoInfo, NoTrafos)
	setParam := NewLocalVarDecl("refs", NewSetType(Ref), NoPosition, NoInfo, NoTrafos)
	floatParam := NewLocalVarDecl("val", fp.Typ(), NoPosition, NoInfo, NoTrafos)
	x := NewLocalVarDecl("x", Ref, NoPosition, NoInfo, NoTrafos)
	inSet := func() Exp { return NewAnySetContains(x.LocalVar(), setParam.LocalVar(), NoPosition, NoInfo, NoTrafos) }
	fieldAcc := func() *FieldAccess { return NewFieldAccess(x.LocalVar(), fld, NoPosition, NoInfo, NoTrafos) }
	qpBody := NewImplies(inSet(), NewFieldAccessPredicate(fieldAcc(), rt.None[Exp](), NoPosition, NoInfo, NoTrafos), NoPosition, NoInfo, NoTrafos)
	qp := NewForall([]*LocalVarDecl{x}, nil, qpBody, NoPosition, NoInfo, NoTrafos)
	inhaleQp := NewInhale(qp, NoPosition, NoInfo, NoTrafos)

	fieldInfoBody := NewImplies(inSet(), NewNeCmp(fieldAcc(), floatParam.LocalVar(), NoPosition, NoInfo, NoTrafos), NoPosition, NoInfo, NoTrafos)
	fieldInfoQuant := NewForall([]*LocalVarDecl{x}, nil, fieldInfoBody, NoPosition, NoInfo, NoTrafos)
	inhaleFieldInfo := NewInhale(fieldInfoQuant, NoPosition, NoInfo, NoTrafos)

	return b.this().WrapInProgram([]*Domain{fp.ConstructDomain(nil)}, []Stmt{inhaleQp, inhaleFieldInfo}, []*LocalVarDecl{setParam, floatParam}, nil, []*Field{fld})
}

func (b *BackendTypeTestBase) GenerateFloatOpTest(success bool) rt.Tuple2[*Program, *Assert] {
	rne := RoundingMode.RNE()
	fp := NewFloatFactory(24, 8, rne)
	first := int64(1081081856) // 3.75
	second := int64(1103888384) // 25.5
	result := int64(1105854464) // 29.25
	bv32 := NewBVFactory(32)
	from_int := bv32.From_int("toBV32")
	to_fp := fp.From_bv("tofp")
	fp_eq := fp.Eq("fp_eq")
	fp_add := fp.Add("fp_add")
	first_float := backendTypeTestApp(to_fp, backendTypeTestApp(from_int, backendTypeTestLit(first)))
	second_float := backendTypeTestApp(to_fp, backendTypeTestApp(from_int, backendTypeTestLit(second)))
	result_float := backendTypeTestApp(to_fp, backendTypeTestApp(from_int, backendTypeTestLit(result)))
	zero_float := backendTypeTestApp(to_fp, backendTypeTestApp(from_int, backendTypeTestLit(0)))
	addition := backendTypeTestApp(fp_add, first_float, second_float)
	summand := first_float
	if success {
		summand = zero_float
	}
	result_addition := backendTypeTestApp(fp_add, result_float, summand)
	equality := backendTypeTestApp(fp_eq, addition, result_addition)
	assert := NewAssert(equality, NoPosition, NoInfo, NoTrafos)
	return rt.T2(b.this().WrapInProgram([]*Domain{bv32.ConstructDomain([]*DomainFunc{from_int}), fp.ConstructDomain([]*DomainFunc{to_fp, fp_eq, fp_add})}, []Stmt{assert}, nil, nil, nil), assert)
}

func (b *BackendTypeTestBase) GenerateFloatMinMaxTest(success bool) rt.Tuple2[*Program, *Assert] {
	rne := RoundingMode.RNE()
	fp := NewFloatFactory(24, 8, rne)
	first := int64(1081081856) // 3.75
	second := int64(1103888384) // 25.5
	bv32 := NewBVFactory(32)
	from_int := bv32.From_int("toBV32")
	to_fp := fp.From_bv("tofp")
	fp_eq := fp.Eq("fp_eq")
	fp_min := fp.Min("fp_min")
	fp_max := fp.Max("fp_max")
	first_float := backendTypeTestApp(to_fp, backendTypeTestApp(from_int, backendTypeTestLit(first)))
	second_float := backendTypeTestApp(to_fp, backendTypeTestApp(from_int, backendTypeTestLit(second)))
	min_ := backendTypeTestApp(fp_min, first_float, second_float)
	max_ := backendTypeTestApp(fp_max, first_float, second_float)
	equality_min := backendTypeTestApp(fp_eq, min_, first_float)
	equality_max := backendTypeTestApp(fp_eq, max_, second_float)
	var equality Exp = NewAnd(equality_min, equality_max, NoPosition, NoInfo, NoTrafos)
	if !success {
		equality = NewNot(equality, NoPosition, NoInfo, NoTrafos)
	}
	assert := NewAssert(equality, NoPosition, NoInfo, NoTrafos)
	return rt.T2(b.this().WrapInProgram([]*Domain{bv32.ConstructDomain([]*DomainFunc{from_int}), fp.ConstructDomain([]*DomainFunc{to_fp, fp_eq, fp_min, fp_max})}, []Stmt{assert}, nil, nil, nil), assert)
}

func (*BackendTypeTestBase) GenerateFloatOpFunctionTest(success bool) rt.Tuple3[*Program, *Function, Exp] {
	rne := RoundingMode.RNE()
	fp := NewFloatFactory(24, 8, rne)
	first := int64(1081081856) // 3.75
	second := int64(1103888384) // 25.5
	result := int64(1105854464) // 29.25
	bv32 := NewBVFactory(32)
	from_int := bv32.From_int("toBV32")
	to_fp := fp.From_bv("tofp")
	fp_eq := fp.Eq("fp_eq")
	fp_add := fp.Add("fp_add")
	first_float := backendTypeTestApp(to_fp, backendTypeTestApp(from_int, backendTypeTestLit(first)))
	second_float := backendTypeTestApp(to_fp, backendTypeTestApp(from_int, backendTypeTestLit(second)))
	result_float := backendTypeTestApp(to_fp, backendTypeTestApp(from_int, backendTypeTestLit(result)))
	zero_float := backendTypeTestApp(to_fp, backendTypeTestApp(from_int, backendTypeTestLit(0)))
	addition := backendTypeTestApp(fp_add, first_float, second_float)
	summand := first_float
	if success {
		summand = zero_float
	}
	result_addition := backendTypeTestApp(fp_add, result_float, summand)
	equality := backendTypeTestApp(fp_eq, NewResult(fp.Typ(), NoPosition, NoInfo, NoTrafos), result_addition)
	fun := NewFunction("test", nil, fp.Typ(), nil, []Exp{equality}, rt.Some(addition), NoPosition, NoInfo, NoTrafos)
	program := NewProgram([]*Domain{fp.ConstructDomain([]*DomainFunc{to_fp, fp_eq, fp_add}), bv32.ConstructDomain([]*DomainFunc{from_int})}, nil, []*Function{fun}, nil, nil, nil, NoPosition, NoInfo, NoTrafos)
	return rt.T3(program, fun, equality)
}

func (*BackendTypeTestBase) GeneratePredicateTest() *Program {
	rne := RoundingMode.RNE()
	fp := NewFloatFactory(52, 12, rne)
	value := int64(4591870180066957722)
	bv64 := NewBVFactory(64)
	from_int := bv64.From_int("toBV64")
	to_fp := fp.From_bv("tofp")
	field := NewField("val_float", fp.Typ(), NoPosition, NoInfo, NoTrafos)
	selfVar := NewLocalVarDecl("self", Ref, NoPosition, NoInfo, NoTrafos)
	fieldAcc := NewFieldAccess(selfVar.LocalVar(), field, NoPosition, NoInfo, NoTrafos)
	fieldAccPred := NewFieldAccessPredicate(fieldAcc, rt.Some[Exp](NewFullPerm(NoPosition, NoInfo, NoTrafos)), NoPosition, NoInfo, NoTrafos)
	pred := NewPredicate("f64", []*LocalVarDecl{selfVar}, rt.Some[Exp](fieldAccPred), NoPosition, NoInfo, NoTrafos)

	inhale := NewInhale(fieldAccPred, NoPosition, NoInfo, NoTrafos)
	fpVal := backendTypeTestApp(to_fp, backendTypeTestApp(from_int, backendTypeTestLit(value)))
	assign := NewFieldAssign(fieldAcc, fpVal, NoPosition, NoInfo, NoTrafos)
	predAcc := NewPredicateAccess([]Exp{selfVar.LocalVar()}, pred.Name(), NoPosition, NoInfo, NoTrafos)
	predAccPred := NewPredicateAccessPredicate(predAcc, rt.None[Exp](), NoPosition, NoInfo, NoTrafos)
	fold := NewFold(predAccPred, NoPosition, NoInfo, NoTrafos)
	exhale := NewExhale(predAccPred, NoPosition, NoInfo, NoTrafos)
	body := NewSeqn([]Stmt{inhale, assign, fold, exhale}, nil, NoPosition, NoInfo, NoTrafos)
	method := NewMethod("m_id", nil, []*LocalVarDecl{selfVar}, nil, nil, rt.Some(body), NoPosition, NoInfo, NoTrafos)
	domains := []*Domain{fp.ConstructDomain([]*DomainFunc{to_fp}), bv64.ConstructDomain([]*DomainFunc{from_int})}
	return NewProgram(domains, []*Field{field}, nil, []*Predicate{pred}, []*Method{method}, nil, NoPosition, NoInfo, NoTrafos)
}

func (b *BackendTypeTestBase) GenerateBvOpTest(success bool) rt.Tuple2[*Program, *Assert] {
	bv23 := NewBVFactory(23)
	from_int := bv23.From_int("toBV23")
	two_lit := backendTypeTestLit(2)
	three_lit := backendTypeTestLit(3)
	one_lit := backendTypeTestLit(1)
	two := backendTypeTestApp(from_int, two_lit)
	three := backendTypeTestApp(from_int, three_lit)
	one := backendTypeTestApp(from_int, one_lit)
	result_decl := NewLocalVarDecl("three", bv23.Typ(), NoPosition, NoInfo, NoTrafos)
	result_ref := result_decl.LocalVar()
	assigned := one
	if success {
		assigned = three
	}
	assign := NewLocalVarAssign(result_ref, assigned, NoPosition, NoInfo, NoTrafos)
	xor := bv23.Xor("xorBV23")
	xor_app := backendTypeTestApp(xor, one, two)
	equality1 := NewEqCmp(result_ref, xor_app, NoPosition, NoInfo, NoTrafos)
	assertion1 := NewAssert(equality1, NoPosition, NoInfo, NoTrafos)
	domain := bv23.ConstructDomain([]*DomainFunc{from_int, xor})
	return rt.T2(b.this().WrapInProgram([]*Domain{domain}, []Stmt{assign, assertion1}, nil, []*LocalVarDecl{result_decl}, nil), assertion1)
}

func (b *BackendTypeTestBase) GenerateBvOpTest2() *Program {
	bv23 := NewBVFactory(23)
	from_int := bv23.From_int("toBV23")
	two_lit := backendTypeTestLit(2)
	one_lit := backendTypeTestLit(1)
	two := backendTypeTestApp(from_int, two_lit)
	one := backendTypeTestApp(from_int, one_lit)
	res_decl := NewLocalVarDecl("res", bv23.Typ(), NoPosition, NoInfo, NoTrafos)
	res := res_decl.LocalVar()
	ops := []*DomainFunc{
		bv23.Xor("xorBV23"),
		bv23.Xnor("xnorBV23"),
		bv23.And("andBV23"),
		bv23.Nand("nandBV23"),
		bv23.Or("orBV23"),
		bv23.Nor("norBV23"),
		bv23.Add("addBV23"),
		bv23.Sub("subBV23"),
		bv23.Mul("mulBV23"),
		bv23.Smod("smodBV23"),
		bv23.Srem("sremBV23"),
		bv23.Udiv("udivBV23"),
		bv23.Urem("uremBV23"),
		bv23.Shl("shlBV23"),
		bv23.Lshr("lshrBV23"),
		bv23.Ashr("ashrBV23"),
	}
	domain := bv23.ConstructDomain(rt.Prepend(from_int, ops))
	return b.this().WrapInProgram(
		[]*Domain{domain},
		rt.Map1(ops, func(op *DomainFunc) Stmt {
			return NewLocalVarAssign(res, backendTypeTestApp(op, one, two), NoPosition, NoInfo, NoTrafos)
		}), nil, []*LocalVarDecl{res_decl}, nil)
}

func (*BackendTypeTestBase) WrapInProgram(domains []*Domain, stmts []Stmt, params []*LocalVarDecl, vars []*LocalVarDecl, fields []*Field) *Program {
	block := NewSeqn(stmts, rt.Up[Declaration](vars), NoPosition, NoInfo, NoTrafos)
	method := NewMethod("test", params, nil, nil, nil, rt.Some(block), NoPosition, NoInfo, NoTrafos)
	return NewProgram(domains, fields, nil, nil, []*Method{method}, nil, NoPosition, NoInfo, NoTrafos)
}

func (b *BackendTypeTestBase) BeforeAll(configMap rt.Map[string, any]) {
	b.this().Verifier().ParseCommandLine([]string{"dummy.vpr"})
	b.this().Verifier().Start()
}

func (b *BackendTypeTestBase) AfterAll(configMap rt.Map[string, any]) {
	b.this().Verifier().Stop()
}

// Tests lists the test(...) registrations of the trait body.
func (b *BackendTypeTestBase) Tests() []rt.Tuple2[string, func()] {
	self := b.this()
	verify := func(prog *Program) VerificationResult { return self.Verifier().Verify(prog) }

	// succeeds is `assert(res == Success)`
	succeeds := func(prog *Program) {
		res := verify(prog)
		rt.Assert(rt.Equal(res, Success), nil)
	}
	// singleError matches Failure(Seq(e))
	singleError := func(res VerificationResult) AbstractError {
		if f, ok := res.(*Failure); ok && len(f.Errors()) == 1 {
			return f.Errors()[0]
		}
		return nil
	}
	// failsAt is the match on Failure(Seq(AssertFailed(a, _, _))) if a == assertNode
	failsAt := func(t rt.Tuple2[*Program, *Assert]) {
		prog, assertNode := t.F1, t.F2
		a, ok := singleError(verify(prog)).(*AssertFailed)
		rt.Assert(ok && rt.Equal(a.OffendingNode(), assertNode), nil)
	}

	return []rt.Tuple2[string, func()]{
		rt.T2("typeCombinationSuccess", func() { succeeds(self.GenerateTypeCombinationTest(true).F1) }),
		rt.T2("typeCombinationFail", func() { failsAt(self.GenerateTypeCombinationTest(false)) }),
		rt.T2("fieldTypeSuccess", func() { succeeds(self.GenerateFieldTypeTest(true).F1) }),
		rt.T2("fieldQpTest", func() { succeeds(self.GenerateFloatQPTest()) }),
		rt.T2("fieldTypeFail", func() { failsAt(self.GenerateFieldTypeTest(false)) }),
		rt.T2("bvOpSuccess", func() { succeeds(self.GenerateBvOpTest(true).F1) }),
		rt.T2("bvOpFail", func() { failsAt(self.GenerateBvOpTest(false)) }),
		rt.T2("bvOp2Success", func() { succeeds(self.GenerateBvOpTest2()) }),
		rt.T2("floatOpSuccess", func() { succeeds(self.GenerateFloatOpTest(true).F1) }),
		rt.T2("floatOpFail", func() { failsAt(self.GenerateFloatOpTest(false)) }),
		rt.T2("floatMinMaxSuccess", func() { succeeds(self.GenerateFloatMinMaxTest(true).F1) }),
		rt.T2("floatMinMaxFail", func() { failsAt(self.GenerateFloatMinMaxTest(false)) }),
		rt.T2("floatOpFunctionSuccess", func() { succeeds(self.GenerateFloatOpFunctionTest(true).F1) }),
		rt.T2("floatOpFunctionFail", func() {
			t := self.GenerateFloatOpFunctionTest(false)
			prog, fun, exp := t.F1, t.F2, t.F3
			p, ok := singleError(verify(prog)).(*PostconditionViolated)
			rt.Assert(ok && rt.Equal(p.OffendingNode(), exp) && rt.Equal(fun, p.Member()), nil)
		}),
		rt.T2("predicateSuccess", func() { succeeds(self.GeneratePredicateTest()) }),
	}
}
