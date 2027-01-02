// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Silicon src/main/scala/decider/Z3ProverAPI.scala

package silicon

import (
	"math/rand"
	"strconv"
	"strings"
	"time"

	"gobra-direct/viper/deps/fastparse"
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/deps/z3"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// Z3ProverAPIObjT is the companion object viper.silicon.decider.Z3ProverAPI.
type Z3ProverAPIObjT struct{ _ byte }

var Z3ProverAPIObj = &Z3ProverAPIObjT{}

func (*Z3ProverAPIObjT) Name() string { return "Z3-API" }

func (*Z3ProverAPIObjT) MinVersion() *Version { return NewVersion("4.16.0.0") }

func (*Z3ProverAPIObjT) MaxVersion() rt.Option[*Version] {
	return rt.Some(NewVersion("4.16.0.0")) /* X.Y.Z if that is the *last supported* version */
}

// these are not actually used, but since there is a lot of code that expects command line parameters and a
// config file, we just supply this information here (whose contents will then be ignored)
func (*Z3ProverAPIObjT) ExeEnvironmentalVariable() string { return "Z3_EXE" }

func (*Z3ProverAPIObjT) Dependencies() []*silver.DefaultDependency {
	return []*silver.DefaultDependency{
		silver.NewDefaultDependency("Z3", Z3ProverAPIObj.MinVersion().Version(), "https://github.com/Z3Prover/z3"),
	}
}

func (*Z3ProverAPIObjT) StaticPreamble() string { return "/z3config.smt2" }

func (*Z3ProverAPIObjT) StartUpArgs() []string { return []string{"-smt2", "-in"} }

func (*Z3ProverAPIObjT) RandomizeSeedsSetting() string { return "RANDOMIZE_SEEDS" }

// All options taken from z3config.smt2 and split up according to argument type and time when it has to be set.
// I removed all options that (no longer?) exist, since those result in errors from Z3.
func (*Z3ProverAPIObjT) RandomizeSeedsOptions() []string { return []string{"random_seed"} }

func (*Z3ProverAPIObjT) InitialOptions() rt.Map[string, string] {
	return rt.MapOf(rt.T2("auto_config", "false"), rt.T2("type_check", "true"))
}

func (*Z3ProverAPIObjT) BoolParams() rt.Map[string, bool] {
	return rt.MapOf(
		rt.T2("smt.delay_units", true),
		rt.T2("smt.mbqi", false),
		//"pp.bv_literals" -> false,  // This is part of z3config.smt2 but Z3 won't accept it via API.
		rt.T2("model.v2", true),
	)
}

func (*Z3ProverAPIObjT) IntParams() rt.Map[string, int] {
	return rt.MapOf(
		rt.T2("smt.case_split", 3),
		rt.T2("smt.qi.max_multi_patterns", 1000),
		rt.T2("smt.arith.solver", 2),
	)
}

func (*Z3ProverAPIObjT) StringParams() rt.Map[string, string] {
	// currently none
	return rt.EmptyMap[string, string]()
}

func (*Z3ProverAPIObjT) DoubleParams() rt.Map[string, float64] {
	return rt.MapOf(
		rt.T2("smt.qi.eager_threshold", 100.0),
	)
}

// AllParams is boolParams ++ intParams ++ stringParams ++ doubleParams, as a map of strings.
func (*Z3ProverAPIObjT) AllParams() rt.Map[string, string] {
	out := rt.EmptyMap[string, string]()
	for _, e := range Z3ProverAPIObj.BoolParams().Entries() {
		out = out.Updated(e.F1, rt.Str(e.F2))
	}
	for _, e := range Z3ProverAPIObj.IntParams().Entries() {
		out = out.Updated(e.F1, rt.Str(e.F2))
	}
	for _, e := range Z3ProverAPIObj.StringParams().Entries() {
		out = out.Updated(e.F1, e.F2)
	}
	for _, e := range Z3ProverAPIObj.DoubleParams().Entries() {
		out = out.Updated(e.F1, rt.Str(e.F2))
	}
	return out
}

// Z3ProverAPI is the class viper.silicon.decider.Z3ProverAPI.
type Z3ProverAPI struct {
	ProverLikeBase
	logger *logging.Logger

	uniqueId          string
	termConverter     *TermToZ3APIConverter
	identifierFactory IdentifierFactory
	reporter          silver.Reporter
	triggerGenerator  *TriggerGenerator

	pushPopScopeDepth int
	lastTimeout       int
	prover            *z3.Solver
	ctx               *z3.Context

	proverPath        *rt.Path
	lastReasonUnknown *string
	lastModel         *z3.Model

	emittedPreambleString *rt.Buffer[string]
	preamblePhaseOver     bool
	preambleAssumes       *rt.MutSet[z3.BoolExpr]
	emittedSorts          *rt.MutSet[z3.Sort]
	emittedSortSymbols    *rt.MutSet[z3.Symbol]
	emittedFuncs          *rt.MutSet[*z3.FuncDecl]
	emittedFuncSymbols    *rt.Buffer[z3.Symbol]
	allDecls              []Decl

	// If true, we do not define macros on the Z3 level, but perform macro expansion ourselves on Silicon Terms.
	// Otherwise, we define a function on the Z3 level and axiomatize it according to the macro definition.
	// In terms of performance, I could not measure any substantial difference.
	expandMacros bool
}

func (*Z3ProverAPI) Is_Prover() {}

func NewZ3ProverAPI(uniqueId string, termConverter *TermToZ3APIConverter, identifierFactory IdentifierFactory, reporter silver.Reporter, triggerGenerator *TriggerGenerator) *Z3ProverAPI {
	x := &Z3ProverAPI{}
	x.InitSelf(x)
	x.ProverLikeInit()
	x.uniqueId = uniqueId
	x.termConverter = termConverter
	x.identifierFactory = identifierFactory
	x.reporter = reporter
	x.triggerGenerator = triggerGenerator
	x.logger = logging.GetLogger("viper.silicon.decider.Z3ProverAPI")
	x.pushPopScopeDepth = 0
	x.lastTimeout = -1
	x.emittedPreambleString = rt.NewBuffer[string]()
	x.preambleAssumes = rt.NewMutSet[z3.BoolExpr]()
	x.emittedSorts = rt.NewMutSet[z3.Sort]()
	x.emittedSortSymbols = rt.NewMutSet[z3.Symbol]()
	x.emittedFuncs = rt.NewMutSet[*z3.FuncDecl]()
	x.emittedFuncSymbols = rt.NewBuffer[z3.Symbol]()
	x.allDecls = []Decl{}
	x.expandMacros = true
	return x
}

func (x *Z3ProverAPI) UniqueId() string                     { return x.uniqueId }
func (x *Z3ProverAPI) TermConverter() *TermToZ3APIConverter { return x.termConverter }
func (x *Z3ProverAPI) IdentifierFactory() IdentifierFactory { return x.identifierFactory }
func (x *Z3ProverAPI) Reporter() silver.Reporter            { return x.reporter }
func (x *Z3ProverAPI) TriggerGenerator() *TriggerGenerator  { return x.triggerGenerator }
func (x *Z3ProverAPI) PushPopScopeDepth() int               { return x.pushPopScopeDepth }
func (x *Z3ProverAPI) SetPushPopScopeDepth(v int)           { x.pushPopScopeDepth = v }
func (x *Z3ProverAPI) LastTimeout() int                     { return x.lastTimeout }
func (x *Z3ProverAPI) SetLastTimeout(v int)                 { x.lastTimeout = v }
func (x *Z3ProverAPI) Prover() *z3.Solver                   { return x.prover }
func (x *Z3ProverAPI) SetProver(v *z3.Solver)               { x.prover = v }
func (x *Z3ProverAPI) Ctx() *z3.Context                     { return x.ctx }
func (x *Z3ProverAPI) SetCtx(v *z3.Context)                 { x.ctx = v }
func (x *Z3ProverAPI) ProverPath() *rt.Path                 { return x.proverPath }
func (x *Z3ProverAPI) SetProverPath(p *rt.Path)             { x.proverPath = p }
func (x *Z3ProverAPI) LastReasonUnknown() *string           { return x.lastReasonUnknown }
func (x *Z3ProverAPI) SetLastReasonUnknown(v *string)       { x.lastReasonUnknown = v }
func (x *Z3ProverAPI) LastModel() *z3.Model                 { return x.lastModel }
func (x *Z3ProverAPI) SetLastModel(v *z3.Model)             { x.lastModel = v }
func (x *Z3ProverAPI) PreamblePhaseOver() bool              { return x.preamblePhaseOver }
func (x *Z3ProverAPI) SetPreamblePhaseOver(v bool)          { x.preamblePhaseOver = v }

// EmittedPreambleString is the var emittedPreambleString: mutable.Queue[String].
func (x *Z3ProverAPI) EmittedPreambleString() *rt.Buffer[string]     { return x.emittedPreambleString }
func (x *Z3ProverAPI) SetEmittedPreambleString(v *rt.Buffer[string]) { x.emittedPreambleString = v }

// PreambleAssumes is the var preambleAssumes: mutable.LinkedHashSet[BoolExpr].
func (x *Z3ProverAPI) PreambleAssumes() *rt.MutSet[z3.BoolExpr]     { return x.preambleAssumes }
func (x *Z3ProverAPI) SetPreambleAssumes(v *rt.MutSet[z3.BoolExpr]) { x.preambleAssumes = v }

// EmittedSorts is the val emittedSorts.
func (x *Z3ProverAPI) EmittedSorts() *rt.MutSet[z3.Sort] { return x.emittedSorts }

// EmittedSortSymbols is the val emittedSortSymbols.
func (x *Z3ProverAPI) EmittedSortSymbols() *rt.MutSet[z3.Symbol] { return x.emittedSortSymbols }

// EmittedFuncs is the val emittedFuncs.
func (x *Z3ProverAPI) EmittedFuncs() *rt.MutSet[*z3.FuncDecl] { return x.emittedFuncs }

// EmittedFuncSymbols is the val emittedFuncSymbols.
func (x *Z3ProverAPI) EmittedFuncSymbols() *rt.Buffer[z3.Symbol] { return x.emittedFuncSymbols }
func (x *Z3ProverAPI) AllDecls() []Decl                { return x.allDecls }
func (x *Z3ProverAPI) SetAllDecls(v []Decl)            { x.allDecls = v }
func (x *Z3ProverAPI) ExpandMacros() bool              { return x.expandMacros }

func (x *Z3ProverAPI) Version() *Version {
	versString := z3.GetFullVersion()
	if strings.HasPrefix(versString, "Z3 ") {
		versString = versString[3:]
	}
	return NewVersion(versString)
}

func (x *Z3ProverAPI) Start() {
	x.Start2(VerifierObj.Config().ProverArgs())
}

func (x *Z3ProverAPI) Start2(userArgsString rt.Option[string]) {
	x.pushPopScopeDepth = 0
	x.lastTimeout = -1

	userArgsMap := rt.EmptyMap[string, string]()
	if args, ok := userArgsString.Unpack(); ok {
		pairs := []rt.Tuple2[string, string]{}
		for _, parts := range rt.Map1(rt.JavaSplit(rt.JavaTrim(args), " "), func(kv string) []string { return rt.JavaSplit(kv, "=") }) {
			if len(parts) != 2 {
				panic(rt.NewMatchError(parts))
			}
			pairs = append(pairs, rt.T2(parts[0], parts[1]))
		}
		userArgsMap = rt.MapOf(pairs...)
	}

	allArgs := Z3ProverAPIObj.InitialOptions().PlusPlus(userArgsMap)
	x.ctx = z3.NewContext(allArgs)
	params := x.ctx.MkParams()

	// When setting parameters via API, we have to remove the smt. prefix
	removeSmtPrefix := func(s string) string {
		if strings.HasPrefix(s, "smt.") {
			return s[4:]
		}
		return s
	}

	for _, e := range Z3ProverAPIObj.BoolParams().Entries() {
		params.AddBool(removeSmtPrefix(e.F1), e.F2)
	}
	for _, e := range Z3ProverAPIObj.IntParams().Entries() {
		params.AddInt(removeSmtPrefix(e.F1), e.F2)
	}
	for _, e := range Z3ProverAPIObj.DoubleParams().Entries() {
		params.AddDouble(removeSmtPrefix(e.F1), e.F2)
	}
	for _, e := range Z3ProverAPIObj.StringParams().Entries() {
		params.AddString(removeSmtPrefix(e.F1), e.F2)
	}
	if VerifierObj.Config().DisableNL().GetOrElse(func() bool { return false }) {
		params.AddBool("arith.nl", false)
	}
	userProvidedArgs := VerifierObj.Config().ProverConfigArgs().Apply()
	x.prover = x.ctx.MkSolver()
	descrs := x.prover.GetParameterDescriptions()
	for _, e := range userProvidedArgs.Entries() {
		origKey := e.F1
		vl := e.F2
		key := origKey
		if strings.HasPrefix(origKey, "smt.") {
			key = origKey[4:]
		}
		keySymbol := x.ctx.MkSymbol(key)
		paramKind := descrs.GetKind(keySymbol)
		switch paramKind {
		case z3.ParamKindBool:
			params.AddBool(key, parseBoolZ3(vl))
		case z3.ParamKindUint:
			params.AddInt(key, configToInt(vl))
		case z3.ParamKindDouble:
			params.AddDouble(key, parseFloatZ3(vl))
		case z3.ParamKindString:
			params.AddString(key, vl)
		default:
			x.reporter.Report(silver.NewInternalWarningMessage("Z3 error: unknown parameter" + key))
		}
	}
	x.prover.SetParameters(params)
	x.termConverter.Start()
	x.termConverter.SetCtx(x.ctx)
	x.emittedPreambleString.Clear()
	x.preamblePhaseOver = false
	x.emittedFuncs.Clear()
	x.emittedSorts.Clear()
	x.emittedFuncSymbols.Clear()
	x.emittedSortSymbols.Clear()
	x.allDecls = []Decl{}
}

func (x *Z3ProverAPI) Reset() {
	x.termConverter.Reset()
	x.Stop()
	x.Start()
}

func (x *Z3ProverAPI) Stop() {
	x.emittedPreambleString.Clear()
	x.allDecls = []Decl{}
	x.SetPreambleAssumptions([]*DebugAxiom{})
	x.preamblePhaseOver = false
	x.emittedFuncs.Clear()
	x.emittedSorts.Clear()
	x.emittedFuncSymbols.Clear()
	x.emittedSortSymbols.Clear()
	x.prover = nil
	x.lastModel = nil
	if x.ctx != nil {
		x.ctx.Close()
		x.ctx = nil
	}
}

func (x *Z3ProverAPI) Push(n int, timeout rt.Option[int]) {
	x.EndPreamblePhase()
	x.SetTimeout(timeout)
	x.pushPopScopeDepth += n
	if n == 1 {
		// the normal case; we handle this without invoking a bunch of higher order functions
		x.prover.Push()
	} else {
		// this might never actually happen
		for i := 0; i < n; i++ {
			x.prover.Push()
		}
	}
}

func (x *Z3ProverAPI) Pop(n int) {
	x.EndPreamblePhase()
	x.prover.Pop(n)
	x.pushPopScopeDepth -= n
}

func (x *Z3ProverAPI) Emit(content string) {
	if x.preamblePhaseOver {
		panic(rt.NewRuntimeException("emitting phase over"))
	}
	x.emittedPreambleString.Append(content)
}

func (x *Z3ProverAPI) Emit2(contents []string) {
	if x.preamblePhaseOver {
		panic(rt.NewRuntimeException("emitting phase over"))
	}
	x.emittedPreambleString.Append(contents...)
}

func (x *Z3ProverAPI) GetAllEmits() []string { return x.emittedPreambleString.ToSeq() }

func (x *Z3ProverAPI) EmitSettings(contents []string) {
	// we ignore this, don't know any better solution atm.
	// our settings are defined in this class (see above).
	// except we check if someone gives us our custom randomization string, in which
	// case we'll directly set the options to randomize.
	optionSetString := "(set-option :" + Z3ProverAPIObj.RandomizeSeedsSetting()
	found := false
	for _, s := range contents {
		if strings.HasPrefix(s, optionSetString) {
			found = true
			break
		}
	}
	if found {
		params := x.ctx.MkParams()
		for _, o := range Z3ProverAPIObj.RandomizeSeedsOptions() {
			params.AddInt(o, z3RandNext(10000))
		}
		x.prover.SetParameters(params)
	}
}

func (x *Z3ProverAPI) SetOption(name string, value string) string {
	panic(NewProverInteractionFailed(x.uniqueId, "Dynamically setting prover options via Z3 API is currently not supported."))
}

func (x *Z3ProverAPI) Assume(term Term) {
	tryPanicZ3(func() {
		if x.preamblePhaseOver {
			x.prover.Add(x.termConverter.Convert(term).(z3.BoolExpr))
		} else {
			x.preambleAssumes.Add(x.termConverter.Convert(term).(z3.BoolExpr))
		}
	}, func(e *z3.Exception) {
		// The only reason we get an exception here is that we've tried to assume a quantifier with an invalid trigger.
		// When used via API, Z3 completely discards assumptions that contain invalid triggers (whereas it just ignores
		// the invalid trigger when used via stdio). Thus, to make sure our assumption is not discarded, we manually
		// walk through all quantifiers and remove invalid terms inside the trigger.
		cleanTerm := x.CleanTriggers(term)
		x.prover.Add(x.termConverter.Convert(cleanTerm).(z3.BoolExpr))
		x.reporter.Report(silver.NewInternalWarningMessage("Z3 error: " + e.Message()))
	})
}

func (x *Z3ProverAPI) CleanTriggers(term Term) Term {
	x.triggerGenerator.SetCustomIsForbiddenInTrigger(x.triggerGenerator.AdvancedIsForbiddenInTrigger())
	cleanTerm := term.Transform(func(t Term) (Term, bool) {
		if q, ok := t.(*Quantification); ok && len(q.Triggers()) > 0 {
			goodTriggers := []*Trigger{}
			for _, trig := range q.Triggers() {
				if !rt.Exists(trig.P(), func(ptrn Term) bool {
					if _, isVar := ptrn.(*Var); isVar {
						return true
					}
					// `case t => ...` is defined everywhere, so the collected sequence of Booleans is what is tested here.
					return len(Term_ShallowCollect(ptrn, func(t Term) (bool, bool) {
						return x.triggerGenerator.IsForbiddenInTrigger(t), true
					})) > 0
				}) {
					goodTriggers = append(goodTriggers, trig)
				}
			}
			return q.Copy(func(c *QuantificationFields) { c.triggers = goodTriggers }), true
		}
		return nil, false
	}, func(Term) bool { return true }, rt.EmptyPF[Term, Term]())
	return cleanTerm
}

func (x *Z3ProverAPI) Assert(goal Term, timeout rt.Option[int]) bool {
	x.EndPreamblePhase()

	result := false
	tryPanicZ3(func() {
		var res bool
		switch mode := VerifierObj.Config().AssertionMode().Apply(); mode.(type) {
		case *SoftConstraintsT:
			res, _ = x.AssertUsingSoftConstraints(goal, timeout)
		case *PushPopT:
			res, _ = x.AssertUsingPushPop(goal, timeout)
		default:
			panic(rt.NewMatchError(mode))
		}
		result = res
	}, func(e *z3.Exception) {
		cleanGoal := x.CleanTriggers(goal)
		if rt.Equal(cleanGoal, goal) {
			panic(NewExternalToolError("Prover", "Z3 error: "+e.Message()))
		}
		result = x.Assert(cleanGoal, timeout)
	})
	return result
}

func (x *Z3ProverAPI) AssertUsingPushPop(goal Term, timeout rt.Option[int]) (bool, int64) {
	x.EndPreamblePhase()
	x.Push(1, rt.None[int]())
	var checkRes z3.Status
	var startTime, endTime int64
	func() {
		defer x.Pop(1)
		x.SetTimeout(timeout)
		negatedGoal := x.ctx.MkNot(x.termConverter.Convert(goal).(z3.BoolExpr))
		x.prover.Add(negatedGoal)
		startTime = z3CurrentTimeMillis()
		checkRes = x.prover.Check()
		endTime = z3CurrentTimeMillis()
	}()

	result := checkRes == z3.StatusUnsatisfiable

	if !result {
		x.RetrieveAndSaveModel()
		x.RetrieveReasonUnknown()
	}

	return result, endTime - startTime
}

func (x *Z3ProverAPI) Saturate2(data rt.Option[*ProverStateSaturationTimeout]) {
	x.EndPreamblePhase()
	if d, ok := data.Unpack(); ok {
		x.Saturate(d.Timeout(), d.Comment())
	}
}

func (x *Z3ProverAPI) Saturate(timeout int, comment string) {
	x.EndPreamblePhase()
	x.SetTimeout(rt.Some(timeout))
	x.prover.Check()
}

func (x *Z3ProverAPI) RetrieveAndSaveModel() {
	if VerifierObj.Config().Counterexample().ToOption().IsDefined() {
		tryPanicZ3(func() {
			model := x.prover.GetModel()
			x.lastModel = model
		}, func(e *z3.Exception) {
			x.lastModel = nil
		})
	}
}

func (x *Z3ProverAPI) RetrieveReasonUnknown() {
	if VerifierObj.Config().ReportReasonUnknown().Apply() {
		reasonUnknown := x.prover.GetReasonUnknown()
		x.lastReasonUnknown = &reasonUnknown
	}
}

func (x *Z3ProverAPI) AssertUsingSoftConstraints(goal Term, timeout rt.Option[int]) (bool, int64) {
	x.EndPreamblePhase()
	x.SetTimeout(timeout)

	guard := x.Fresh("grd", []Sort{}, Bool)
	guardApp := AppObj.Apply2(guard, []Term{})
	goalImplication := ImpliesObj.Apply(rt.T2[Term, Term](guardApp, NotObj.Apply(goal)))

	x.prover.Add(x.termConverter.ConvertTerm(goalImplication).(z3.BoolExpr))

	startTime := z3CurrentTimeMillis()
	res := x.prover.Check(x.termConverter.ConvertTerm(guardApp).(z3.BoolExpr))
	endTime := z3CurrentTimeMillis()
	result := res == z3.StatusUnsatisfiable
	if !result {
		x.RetrieveAndSaveModel()
	}

	return result, endTime - startTime
}

func (x *Z3ProverAPI) Check(timeout rt.Option[int]) Result {
	x.EndPreamblePhase()
	x.SetTimeout(timeout)

	res := x.prover.Check()

	switch res {
	case z3.StatusSatisfiable:
		return Sat
	case z3.StatusUnsatisfiable:
		return Unsat
	case z3.StatusUnknown:
		return Unknown
	default:
		panic(rt.NewMatchError(res))
	}
}

func (x *Z3ProverAPI) EndPreamblePhase() {
	if !x.preamblePhaseOver {
		x.preamblePhaseOver = true

		// Setting all options again , since otherwise some of them seem to get lost.
		standardOptionPrefix := []string{"(set-option :auto_config false)", "(set-option :type_check true)"}
		for _, bp := range Z3ProverAPIObj.AllParams().Entries() {
			standardOptionPrefix = append(standardOptionPrefix, "(set-option :"+bp.F1+" "+bp.F2+")")
		}

		customOptionPrefix := []string{}
		for _, a := range VerifierObj.Config().ProverConfigArgs().Apply().Entries() {
			customOptionPrefix = append(customOptionPrefix, "(set-option :"+a.F1+" "+a.F2+")")
		}

		all := append([]string{}, standardOptionPrefix...)
		all = append(all, customOptionPrefix...)
		all = append(all, x.emittedPreambleString.ToSeq()...)
		merged := strings.Join(all, "\n")
		parsed := x.ctx.ParseSMTLIB2String(merged,
			x.emittedSortSymbols.ToSeq(), x.emittedSorts.ToSeq(),
			x.emittedFuncSymbols.ToSeq(), x.emittedFuncs.ToSeq())
		x.prover.Add(rt.Up[z3.Expr](parsed)...)
		x.prover.Add(rt.Up[z3.Expr](x.preambleAssumes.ToSeq())...)
		x.preambleAssumes.Clear()
	}
}

func (x *Z3ProverAPI) Statistics() rt.Map[string, string] {
	statistics := x.prover.GetStatistics()
	result := rt.EmptyMap[string, string]()
	for _, e := range statistics.GetEntries() {
		result = result.Updated(e.Key(), e.GetValueString())
	}
	return result
}

func (x *Z3ProverAPI) Comment(str func() string) {
	// ignore
}

func (x *Z3ProverAPI) Fresh(name string, argSorts []Sort, resultSort Sort) Function {
	id := x.identifierFactory.Fresh(name)
	fun := FunObj.Apply2(id, argSorts, resultSort)
	decl := FunctionDeclObj.Apply(fun)

	x.termConverter.Convert4(decl)

	return fun
}

func (x *Z3ProverAPI) Declare(decl Decl) {
	// We convert the declaration into a Z3-level declaration (which is automatically added to Z3's
	// current state) and record it in out collection(s) of emmitted declarations.
	// Special handling for macro declarations if expandMacros is true; in that case,
	// nothing is declared on the Z3 level, and we simply remember the definition ourselves.
	if x.DebugMode() {
		x.allDecls = rt.Append(x.allDecls, decl)
	}
	switch d := decl.(type) {
	case *SortDecl:
		convertedSort := x.termConverter.ConvertSort(d.Sort())
		convertedSortSymbol := x.termConverter.ConvertSortSymbol(d.Sort())
		if convertedSortSymbol.IsDefined() {
			x.emittedSortSymbols.Add(convertedSortSymbol.Get())
			x.emittedSorts.Add(convertedSort)
		}
	case *FunctionDecl:
		converted := x.termConverter.Convert4(d)
		if !x.emittedFuncs.Contains(converted) {
			x.emittedFuncs.Add(converted)
			x.emittedFuncSymbols.Append(x.termConverter.ConvertFuncSymbol(d))
		}
	case *MacroDecl:
		if x.expandMacros {
			x.termConverter.Macros().Put(d.Id().Name(), rt.T2(d.Args(), d.Body()))
		} else {
			converted := x.termConverter.Convert5(d)
			convertedFunc, axiom := converted.F1, converted.F2
			if !x.emittedFuncs.Contains(convertedFunc) {
				x.emittedFuncs.Add(convertedFunc)
				x.emittedFuncSymbols.Append(convertedFunc.GetName())
			}
			if x.preamblePhaseOver {
				x.prover.Add(axiom)
			} else {
				x.preambleAssumes.Add(axiom)
			}
		}
	case *SortWrapperDecl:
		converted := x.termConverter.Convert6(d)
		if !x.emittedFuncs.Contains(converted) {
			x.emittedFuncs.Add(converted)
			x.emittedFuncSymbols.Append(x.termConverter.ConvertSortWrapperSymbol(d))
		}
	default:
		panic(rt.NewMatchError(decl))
	}
}

func (x *Z3ProverAPI) GetAllDecls() []Decl { return x.allDecls }

func (x *Z3ProverAPI) GetModel() *silver.Model {
	entries := rt.EmptyMap[string, silver.ModelEntry]()
	for _, constDecl := range x.lastModel.GetConstDecls() {
		constInterp := x.lastModel.GetConstInterp(constDecl)
		constName := constDecl.GetName().String()
		var constInterpString string
		if rn, isRatNum := constInterp.(*z3.RatNum); isRatNum {
			constInterpString = "(/ " + rn.GetBigIntNumerator().String() + " " + rn.GetBigIntDenominator().String() + ")"
		} else {
			constInterpString = constInterp.String()
		}
		entry := parseModelValue(constInterpString)
		entries = entries.Updated(constName, entry)
	}
	for _, funcDecl := range x.lastModel.GetFuncDecls() {
		funcInterp := x.lastModel.GetFuncInterp(funcDecl)
		options := rt.EmptyMap[[]silver.ValueEntry, silver.ValueEntry]()
		for _, entry := range funcInterp.GetEntries() {
			args := make([]silver.ValueEntry, len(entry.GetArgs()))
			for i, arg := range entry.GetArgs() {
				args[i] = parseModelValue(arg.String())
			}
			value := parseModelValue(entry.GetValue().String())
			options = options.Updated(args, value)
		}
		els := parseModelValue(funcInterp.GetElse().String())
		entries = entries.Updated(funcDecl.GetName().String(), silver.NewMapEntry(options, els))
	}
	return silver.NewModel(entries)
}

func (x *Z3ProverAPI) HasModel() bool           { return x.lastModel != nil }
func (x *Z3ProverAPI) IsModelValid() bool       { return x.lastModel != nil }
func (x *Z3ProverAPI) GetReasonUnknown() *string { return x.lastReasonUnknown }

func (x *Z3ProverAPI) ClearLastAssert() {
	x.lastReasonUnknown = nil
	x.lastModel = nil
}

func (x *Z3ProverAPI) SetTimeout(timeout rt.Option[int]) {
	effectiveTimeout := timeout.GetOrElse(func() int { return VerifierObj.Config().ProverTimeout() })

	/* [2015-07-27 Malte] Setting the timeout unnecessarily often seems to
	 * worsen performance, if only a bit. For the current test suite of
	 * 199 Silver files, the total verification time increased from 60s
	 * to 70s if 'set-option' is emitted every time.
	 */
	if x.lastTimeout != effectiveTimeout {
		x.lastTimeout = effectiveTimeout

		if !VerifierObj.Config().ProverEnableTimeBounds().Apply() {
			x.ctx.UpdateParamValue("rlimit", rt.Str(effectiveTimeout*VerifierObj.Config().Z3ResourcesPerMillisecond().Apply()))
		} else {
			x.ctx.UpdateParamValue("timeout", rt.Str(effectiveTimeout))
		}
	}
}

func (x *Z3ProverAPI) Name() string                    { return Z3ProverAPIObj.Name() }
func (x *Z3ProverAPI) MinVersion() *Version            { return Z3ProverAPIObj.MinVersion() }
func (x *Z3ProverAPI) MaxVersion() rt.Option[*Version] { return Z3ProverAPIObj.MaxVersion() }
func (x *Z3ProverAPI) StaticPreamble() string          { return Z3ProverAPIObj.StaticPreamble() }
func (x *Z3ProverAPI) RandomizeSeedsOptions() []string {
	return []string{Z3ProverAPIObj.RandomizeSeedsSetting()}
}

// parseBoolZ3 is Scala's vl.toBoolean for a user-provided prover config argument.
func parseBoolZ3(s string) bool {
	if strings.EqualFold(s, "true") {
		return true
	}
	if strings.EqualFold(s, "false") {
		return false
	}
	panic(rt.NewIllegalArgumentException("For input string: \"" + s + "\""))
}

// parseFloatZ3 is Scala's vl.toDouble for a user-provided prover config argument.
func parseFloatZ3(s string) float64 {
	f, err := strconv.ParseFloat(strings.TrimSpace(s), 64)
	if err != nil {
		panic(&configNumberFormatException{rt.NewThrowable("java.lang.NumberFormatException", "For input string: \""+s+"\"")})
	}
	return f
}

// z3RandNext is scala.util.Random.nextInt(bound).
func z3RandNext(bound int) int {
	return rand.Intn(bound)
}

// z3CurrentTimeMillis is java.lang.System.currentTimeMillis().
func z3CurrentTimeMillis() int64 {
	return time.Now().UnixMilli()
}

// tryPanicZ3 is Scala's try { body } catch { case e: Z3Exception => handler(e) }.
func tryPanicZ3(body func(), handler func(e *z3.Exception)) {
	defer func() {
		if r := recover(); r != nil {
			if e, ok := r.(*z3.Exception); ok {
				handler(e)
				return
			}
			panic(r)
		}
	}()
	body()
}

// parseModelValue is fastparse.parse(s, ModelParser.value(_)).get.value.
func parseModelValue(s string) silver.ValueEntry {
	r := fastparse.Parse(s, silver.ModelParser.Value(), silver.FastParserCompanion.Whitespace(), false, 0)
	if r.IsSuccess() {
		return r.Value()
	}
	msg := strings.TrimSuffix(strings.TrimPrefix(r.Failure().String(), "Parsed.Failure("), ")")
	panic(rt.NewException("Parse Error, " + msg))
}
