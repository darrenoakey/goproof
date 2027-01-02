// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/termination/TerminationPlugin.scala

package silver

import (
	"fmt"
	"strings"
	"unicode/utf16"

	"gobra-direct/viper/deps/fastparse"
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
)

// TerminationPlugin is the class TerminationPlugin(@unused reporter: Reporter, @unused logger: Logger, config: SilFrontendConfig, fp: FastParser)
// extends SilverPlugin with ParserPluginTemplate.
type TerminationPlugin struct {
	SilverPluginBase
 sourceDefault *sourceDefaultPluginOwner
	ParserPluginTemplateBase
	reporter          Reporter
	config            SilFrontendConfig
	fp                *FastParser
	decreasesClauses  []PDecreasesClause
	pAstProvider      rt.Lazy[*PAstProviderT]
	extractDecreases  rt.Lazy[Strategy[Node, SimpleContext[Node]]]
	checkDecreasesTup rt.Lazy[*StrategyVisitor[Node, SimpleContext[Node]]]
}

func NewTerminationPlugin(reporter Reporter, logger *logging.Logger, config SilFrontendConfig, fp *FastParser) *TerminationPlugin {
	x := &TerminationPlugin{reporter: reporter, config: config, fp: fp, decreasesClauses: nil}
	x.InitSelf(x)
	return x
}
func (x *TerminationPlugin) Fp() *FastParser           { return x.fp }
func (x *TerminationPlugin) Config() SilFrontendConfig { return x.config }

// deactivated is private def deactivated: Boolean = config != null && config.disableTerminationPlugin.toOption.getOrElse(false).
func (x *TerminationPlugin) deactivated() bool {
	return x.config != nil && x.config.DisableTerminationPlugin().ToOption().GetOrElse(func() bool { return false })
}

// Decreases is def decreases[$: P]: P[PSpecification[PDecreasesKeyword.type]] =
// P((P(PDecreasesKeyword) ~ (decreasesWildcard | decreasesStar | decreasesTuple)) map (PSpecification.apply _).tupled).pos.
//
// Parser for decreases clauses with following possibilities.
//
//	decreases (exp (, exp)*)? (if exp)?
//	or
//	decreases _ (if exp)?
//	or
//	decreases *
func (x *TerminationPlugin) Decreases() fastparse.P[*PSpecification] {
	b := x.fp.Base()
	return b.pos(fastparse.Def("decreases", func() fastparse.P[PosFunc[*PSpecification]] {
		return fastparse.Map(fastparse.Seq2(
			fastparse.Def("decreases", func() fastparse.P[*PReserved] { return b.reservedKw(PDecreasesKeyword) }),
			fastparse.Alt(fpUp[PExp](x.DecreasesWildcard()), fpUp[PExp](x.DecreasesStar()), fpUp[PExp](x.DecreasesTuple()))), func(t rt.Tuple2[*PReserved, PExp]) PosFunc[*PSpecification] {
			return func(pos Pos) *PSpecification { return NewPSpecification(t.F1, t.F2, pos) }
		})
	}))
}

// DecreasesTuple is def decreasesTuple[$: P]: P[PDecreasesTuple] =
// P((NoCut(exp).delimited(PSym.Comma) ~~~ condition.lw.?) map (PDecreasesTuple.apply _).tupled).pos.
func (x *TerminationPlugin) DecreasesTuple() fastparse.P[*PDecreasesTuple] {
	b := x.fp.Base()
	return b.pos(fastparse.Def("decreasesTuple", func() fastparse.P[PosFunc[*PDecreasesTuple]] {
		tuple := NewExtendedParsing(func() fastparse.P[PExp] { return fastparse.NoCut(b.Exp()) }).Delimited(func() fastparse.P[*PReserved] { return b.reservedSym(Comma) },
			0, fastparse.MaxRep, -1, b.LineCol(), b.File_())
		return fastparse.Map(fastparse.Seq2NW(tuple, fastparse.Opt(fpLw(x.Condition()))), func(t rt.Tuple2[*PDelimited[PExp, *PReserved], rt.Option[rt.Tuple2[*PReserved, PExp]]]) PosFunc[*PDecreasesTuple] {
			return func(pos Pos) *PDecreasesTuple { return NewPDecreasesTuple(t.F1, t.F2, pos) }
		})
	}))
}

// DecreasesWildcard is def decreasesWildcard[$: P]: P[PDecreasesWildcard] =
// P((P(PWildcardSym) ~~~ condition.lw.?) map (PDecreasesWildcard.apply _).tupled).pos.
func (x *TerminationPlugin) DecreasesWildcard() fastparse.P[*PDecreasesWildcard] {
	b := x.fp.Base()
	return b.pos(fastparse.Def("decreasesWildcard", func() fastparse.P[PosFunc[*PDecreasesWildcard]] {
		return fastparse.Map(fastparse.Seq2NW(
			fastparse.Def("decreasesWildcard", func() fastparse.P[*PReserved] { return b.reservedSym(PWildcardSym) }), fastparse.Opt(fpLw(x.Condition()))), func(t rt.Tuple2[*PReserved, rt.Option[rt.Tuple2[*PReserved, PExp]]]) PosFunc[*PDecreasesWildcard] {
			return func(pos Pos) *PDecreasesWildcard { return NewPDecreasesWildcard(t.F1, t.F2, pos) }
		})
	}))
}

// DecreasesStar is def decreasesStar[$: P]: P[PDecreasesStar] = P(P(PSym.Star) map (PDecreasesStar(_) _)).pos.
func (x *TerminationPlugin) DecreasesStar() fastparse.P[*PDecreasesStar] {
	b := x.fp.Base()
	return b.pos(fastparse.Def("decreasesStar", func() fastparse.P[PosFunc[*PDecreasesStar]] {
		return fastparse.Map(fastparse.Def("decreasesStar", func() fastparse.P[*PReserved] { return b.reservedSym(StarObj) }), func(kw *PReserved) PosFunc[*PDecreasesStar] {
			return func(pos Pos) *PDecreasesStar { return NewPDecreasesStar(kw, pos) }
		})
	}))
}

// Condition is def condition[$: P]: P[(PReserved[PIfKeyword.type], PExp)] = P(P(PIfKeyword) ~ exp).
func (x *TerminationPlugin) Condition() fastparse.P[rt.Tuple2[*PReserved, PExp]] {
	b := x.fp.Base()
	return fastparse.Def("condition", func() fastparse.P[rt.Tuple2[*PReserved, PExp]] {
		return fastparse.Seq2(fastparse.Def("condition", func() fastparse.P[*PReserved] { return b.reservedKw(PIfKeyword) }), b.Exp())
	})
}

// BeforeParse is override def beforeParse(input: String, isImported: Boolean): String: add extensions to the parser.
func (x *TerminationPlugin) BeforeParse(input string, isImported bool) string {
	// Add new keyword
	x.fp.ParserExtension().AddNewKeywords(rt.SetOf[PKeyword](PDecreasesKeyword))
	// Add new parser to the precondition
	x.fp.ParserExtension().AddNewPreCondition(x.Decreases())
	// Add new parser to the postcondition
	x.fp.ParserExtension().AddNewPostCondition(x.Decreases())
	// Add new parser to the invariants
	x.fp.ParserExtension().AddNewInvariantCondition(x.Decreases())
	return input
}

// BeforeResolve is override def beforeResolve(input: PProgram): PProgram: transform predicate accesses in decreases clauses to predicate instances.
func (x *TerminationPlugin) BeforeResolve(input *PProgram) *PProgram {
	isPredicateName := func(name string) bool {
		return rt.Exists(input.Predicates(), func(p *PPredicate) bool { return p.Idndef().Name() == name })
	}
	// Transform predicate accesses to predicate instances
	// (which are not used in the unfolding to predicate instances)
	transformPredicateInstances := StrategyBuilder.Slim[PNode](func(n PNode) (PNode, bool) {
		switch pc := n.(type) {
		case *PCall:
			idnUse, args := pc.CallableIdnref(), pc.CallArgs()
			if pc.TypeAnnotated().IsEmpty() && isPredicateName(idnUse.Name()) {
				// PCall represents the predicate access before the translation into the AST
				return NewPPredicateInstance(PReservedObj.Implied(PMarkerSymbol), PIdnRef_Retype[*PPredicate](idnUse), args, pc.Pos()), true
			}
		case *PAccPred:
			if pc2, ok := pc.Amount().Inner().First().(*PCall); ok && pc2.TypeAnnotated().IsEmpty() && isPredicateName(pc2.CallableIdnref().Name()) {
				idnUse, args := pc2.CallableIdnref(), pc2.CallArgs()
				return NewPPredicateInstance(PReservedObj.Implied(PMarkerSymbol), PIdnRef_Retype[*PPredicate](idnUse), args, pc2.Pos()), true
			}
		}
		// case d => d
		return n, true
	}, Traverse.TopDown()).RecurseFunc(func(n PNode) ([]any, bool) {
		switch v := n.(type) {
		case *PUnfolding: // ignore predicate access when it is used for unfolding
			return []any{v.Exp()}, true
		case *PApplying: // ignore predicate access when it is in a magic wand
			return []any{v.Exp()}, true
		case *PCurPerm: // ignore predicate access when it is in perm
			// (However, anyways not supported in decreases clauses)
			return []any{}, true
		}
		return nil, false
	})

	// Apply the predicate access to instance transformation only to decreases clauses.
	newProgram := StrategyBuilder.Slim[PNode](func(n PNode) (PNode, bool) {
		switch d := n.(type) {
		case *PDecreasesTuple:
			transformedDt := transformPredicateInstances.Execute(d).(*PDecreasesTuple)
			x.decreasesClauses = rt.Append[PDecreasesClause](x.decreasesClauses, transformedDt)
			return transformedDt, true
		case PDecreasesClause:
			x.decreasesClauses = rt.Append(x.decreasesClauses, d)
			return d, true
		}
		// case d => d
		return n, true
	}, Traverse.TopDown()).RecurseFunc(func(n PNode) ([]any, bool) { // decreases clauses can only appear in functions/methods pres, posts and methods bodies
		switch m := n.(type) {
		case *PFunction:
			return []any{m.Pres(), m.Posts()}, true
		case *PMethod:
			return []any{m.Pres(), m.Posts(), m.Body()}, true
		default:
			// members added by plugins may contain functions or methods
			if m, ok := n.(PMember); ok {
				if _, isExtender := m.(PExtender); !isExtender {
					return []any{}, true
				}
			}
		}
		return nil, false
	}).Execute(input).(*PProgram)
	return newProgram
}

// constrainsWellfoundednessUnexpectedly is private def constrainsWellfoundednessUnexpectedly(ax: PAxiom, wfTypeName: Option[String]): Seq[PType].
func (x *TerminationPlugin) constrainsWellfoundednessUnexpectedly(ax *PAxiom, wfTypeName rt.Option[string]) []PType {
	// def isWellFoundedFunctionCall(c: PCall): Boolean
	isWellFoundedFunctionCall := func(c *PCall) bool {
		if !c.IsDomainFunction() {
			return false
		}
		if !(c.CallableIdnref().Name() == "decreases" || c.CallableIdnref().Name() == "bounded") {
			return false
		}
		if df, ok := c.FuncDecl().Unpack(); ok {
			switch df := df.(type) {
			case *PDomainFunction:
				return df.Domain().Idndef().Name() == TerminationPluginConstants.WellFoundedOrderDomainName()
			}
		}
		return false
	}

	// def isNotExpectedConstrainedType(t: PType): Boolean
	isNotExpectedConstrainedType := func(t PType) bool {
		if !t.IsValidOrUndeclared() {
			return false
		}
		if wfTypeName.IsEmpty() {
			return true
		}
		var typeNames []string
		switch v := t.(type) {
		case *PPrimitiv[*PermObjT]:
			// case PPrimitiv(PReserved(PKw.Perm)) => Seq("Rational", "Perm")
			typeNames = []string{"Rational", "Perm"}
		case *PPrimitiv[*IntObjT]:
			// case PPrimitiv(k) => Seq(k.rs.keyword)
			typeNames = []string{rt.As[PKeyword](v.Name().Rs()).Keyword()}
		case *PPrimitiv[*RationalObjT]:
			typeNames = []string{rt.As[PKeyword](v.Name().Rs()).Keyword()}
		case *PPrimitiv[*BoolObjT]:
			typeNames = []string{rt.As[PKeyword](v.Name().Rs()).Keyword()}
		case *PPrimitiv[*RefObjT]:
			typeNames = []string{rt.As[PKeyword](v.Name().Rs()).Keyword()}
		case *PPrimitiv[*PPredicateInstanceKeywordT]:
			typeNames = []string{rt.As[PKeyword](v.Name().Rs()).Keyword()}
		case *PSeqType:
			typeNames = []string{rt.As[PKeyword](v.Seq().Rs()).Keyword()}
		case *PSetType:
			typeNames = []string{rt.As[PKeyword](v.Set().Rs()).Keyword()}
		case *PMultisetType:
			typeNames = []string{rt.As[PKeyword](v.Multiset().Rs()).Keyword()}
		case *PMapType:
			typeNames = []string{rt.As[PKeyword](v.Map().Rs()).Keyword()}
		case *PDomainType:
			if v.Domain().Name() == "PredicateInstance" {
				typeNames = []string{"PredicateInstances"}
			} else {
				typeNames = []string{v.Domain().Name()}
			}
		case PGenericType:
			typeNames = []string{v.GenericName()}
		default:
			panic(rt.NewMatchError(t))
		}
		return !rt.Exists(typeNames, func(tn string) bool { return wfTypeName.Get() == tn })
	}

	// ax.exp.shallowCollect { case c: PCall if ... => c.domainSubstitution.get.get("T").get }
	return PNode_ShallowCollect(ax.Exp(), func(n PNode) (PType, bool) {
		c, ok := n.(*PCall)
		if !ok || !isWellFoundedFunctionCall(c) || c.DomainSubstitution().IsEmpty() {
			return nil, false
		}
		if !c.DomainSubstitution().Get().Contains2("T") {
			return nil, false
		}
		t := c.DomainSubstitution().Get().Get("T").Get()
		if !isNotExpectedConstrainedType(t) {
			return nil, false
		}
		return t, true
	})
}

// BeforeTranslate is override def beforeTranslate(input: PProgram): PProgram.
func (x *TerminationPlugin) BeforeTranslate(input *PProgram) *PProgram {
	if x.deactivated() {
		return input
	}

	usesPredicate := false
	allClauseTypes := rt.SetOf[PType]()
	for _, dc := range x.decreasesClauses {
		// case PDecreasesTuple(exps, _) => exps.toSeq.flatMap(_ match { case _: PPredicateInstance => usesPredicate = true; None; case e => Some(e.typ) })
		if dt, ok := dc.(*PDecreasesTuple); ok {
			for _, e := range dt.Tuple().ToSeq() {
				if _, isPI := e.(*PPredicateInstance); isPI {
					usesPredicate = true
					continue
				}
				allClauseTypes = allClauseTypes.Plus(e.Typ())
			}
		}
		// case _ => Seq()
	}
	presentDomains := rt.SetOf[string]()
	for _, d := range input.Domains() {
		presentDomains = presentDomains.Plus(d.Idndef().Name())
	}
	wfName := TerminationPluginConstants.WellFoundedOrderDomainName()

	// Check if the program contains any domains that define decreasing and bounded functions that do *not* have the expected names.
	for _, d := range input.Domains() {
		name := d.Idndef().Name()
		typeName := rt.None[string]()
		if strings.HasSuffix(name, wfName) {
			typeName = rt.Some(strings.TrimSuffix(name, wfName))
		}
		wronglyConstrainedTypes := rt.FlatMap(d.Axioms(), func(a *PAxiom) []PType { return x.constrainsWellfoundednessUnexpectedly(a, typeName) })
		x.reporter.Report(NewWarningsDuringTypechecking(rt.Map1(wronglyConstrainedTypes, func(t PType) *TypecheckerWarning {
			return NewTypecheckerWarning(fmt.Sprintf("Domain %s constrains well-foundedness functions for type %s and should be named <Type>%s instead.", d.Idndef().Name(), rt.Str(t), wfName), d.Pos().F1)
		})))
	}

	predImport := rt.None[string]()
	if usesPredicate && !presentDomains.Contains("PredicateInstances"+wfName) {
		predImport = rt.Some("import <decreases/predicate_instance.vpr>")
	}
	var importStmts rt.Set[string]
	for _, t := range allClauseTypes.ToSeq() {
		_, isMultiset := t.(*PMultisetType)
		_, isSeq := t.(*PSeqType)
		_, isSet := t.(*PSetType)
		path := ""
		switch {
		case rt.Equal(t, TypeHelper.Int()) && !presentDomains.Contains("Int"+wfName):
			path = "int"
		case rt.Equal(t, TypeHelper.Ref()) && !presentDomains.Contains("Ref"+wfName):
			path = "ref"
		case rt.Equal(t, TypeHelper.Bool()) && !presentDomains.Contains("Bool"+wfName):
			path = "bool"
		case rt.Equal(t, TypeHelper.Perm()) && !presentDomains.Contains("Rational"+wfName) && !presentDomains.Contains("Perm"+wfName):
			path = "perm"
		case isMultiset && !presentDomains.Contains("MultiSet"+wfName):
			path = "multiset"
		case isSeq && !presentDomains.Contains("Seq"+wfName):
			path = "seq"
		case isSet && !presentDomains.Contains("Set"+wfName):
			path = "set"
		case !presentDomains.Contains(wfName):
			path = "declaration"
		}
		if path != "" {
			importStmts = importStmts.Plus("import <decreases/" + path + ".vpr>")
		}
	}
	if path, ok := predImport.Unpack(); ok {
		importStmts = importStmts.Plus(path)
	}
	if !importStmts.IsEmpty() {
		// val importOnlyProgram = importStmts.mkString("\n")
		importOnlyProgram := rt.MkString(importStmts.ToSeq(), "", "\n", "")
		// val importPProgram = PAstProvider.generateViperPAst(importOnlyProgram).get.filterMembers(_.isInstanceOf[PDomain])
		importPProgram := x.PAstProvider().GenerateViperPAst(importOnlyProgram).Get().FilterMembers(func(m PMember) bool { _, ok := m.(*PDomain); return ok })
		// val inputFiltered = input.filterMembers(m => !(m.isInstanceOf[PDomain] && m.asInstanceOf[PDomain].idndef.name == WellFoundedOrderDomainName))
		inputFiltered := input.FilterMembers(func(m PMember) bool {
			if d, ok := m.(*PDomain); ok {
				return !(d.Idndef().Name() == wfName)
			}
			return true
		})
		// val mergedProgram = PProgram(inputFiltered.imported :+ importPProgram, inputFiltered.members)(input.pos, input.localErrors, input.offsets, input.rawProgram)
		mergedProgram := NewPProgram(rt.Append(inputFiltered.Imported(), importPProgram), inputFiltered.Members(), input.Pos(), input.LocalErrors(), input.Offsets(), input.RawProgram())
		return x.SilverPluginBase.BeforeTranslate(mergedProgram)
	}
	return x.SilverPluginBase.BeforeTranslate(input)
}

// PAstProviderT is the nested object PAstProvider extends ViperPAstProvider(NoopReporter, SilentLogger().get).
type PAstProviderT struct {
	ViperPAstProvider
 sourceBinding *sourceTerminationPAstBinding
}

func newPAstProviderT() *PAstProviderT {
	x := &PAstProviderT{}
	x.ViperPAstProvider.initViperPAstProvider(x, NoopReporter, SilentLogger.Apply().Get(), false)
	return x
}
func (x *TerminationPlugin) PAstProvider() *PAstProviderT { if x.sourceDefault!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified native source PAstProvider getter"})};return x.pAstProvider.Get(newPAstProviderT) }

// GenerateViperPAst is def generateViperPAst(code: String): Option[PProgram].
func (x *PAstProviderT) GenerateViperPAst(code string) rt.Option[*PProgram] {
 if x.sourceBinding!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified native source PAstProvider generate"})}
	code_id := fmt.Sprintf("%d", int16(codeHashCode(code)))
	x.SetCode(code)
	x.Execute([]string{"--ignoreFile", code_id}, rt.None[FileLoader]())

	if len(x.DefaultFrontendBase.errors_) == 0 {
		return rt.Some(rt.As[*PProgram](x.DefaultFrontendBase.semanticAnalysisResult_.Get()))
	}
	return rt.None[*PProgram]()
}

// SetCode is def setCode(code: String): Unit.
func (x *PAstProviderT) SetCode(code string) {
 if x.sourceBinding!=nil{if !x.sourceSetCode(code){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAstProvider setCode"})};return}
	x.DefaultFrontendBase.input_ = rt.Some(code)
}

// Reset3 is override def reset(input: Path): Unit.
func (x *PAstProviderT) Reset3(input *rt.Path) {
 if x.sourceBinding!=nil{if !x.sourceResetRetainedInput(input){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAstProvider reset"})};return}
	if frontendStateLt(x.State(), DefaultStates.Initialized()) {
		panic(rt.NewRuntimeException("The translator has not been initialized."))
	}
	x.SetState(DefaultStates.InputSet())
	x.DefaultFrontendBase.inputFile_ = rt.Some(input)

	/** must be set by [[setCode]] */
	// _input = None
	x.DefaultFrontendBase.errors_ = nil
	x.DefaultFrontendBase.parsingResult_ = rt.None[any]()
	x.DefaultFrontendBase.semanticAnalysisResult_ = rt.None[any]()
	x.DefaultFrontendBase.verificationResult_ = rt.None[VerificationResult]()
	x.DefaultFrontendBase.program_ = rt.None[*Program]()
	x.ResetMessages()
}

// BeforeVerify is override def beforeVerify(input: Program): Program: remove decreases clauses from the AST and add them as information to the AST nodes.
func (x *TerminationPlugin) BeforeVerify(input *Program) *Program {
 if x.sourceDefault!=nil{v,k:=sourceTerminationBeforeVerify(x,input,sourcePrettyRenderDecreases);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Termination beforeVerify selected extraction/Trafo"})};return v}
	// Prevent potentially unsafe (mutually) recursive function calls in function postcondtions
	// for all functions that don't have a decreases clause
	if !x.deactivated() {
		var functionCycles rt.Lazy[rt.Map[string, rt.Set[string]]]
		cycles := func() rt.Map[string, rt.Set[string]] {
			return Functions.FindFunctionCyclesViaOptimized(input, func(f *Function) []Exp { return f.Body().ToSeq() })
		}
		for _, f := range input.Functions() {
			hasDecreasesClause := rt.Exists(rt.Concat(f.Pres(), f.Posts()), func(p Exp) bool {
				return len(Node_ShallowCollect(p, func(n Node) (DecreasesClause, bool) {
					if dc, ok := n.(DecreasesClause); ok {
						return dc, true
					}
					return nil, false
				})) > 0
			})
			if !hasDecreasesClause {
				funcCycles := rt.None[rt.Set[string]]()
				if v, ok := functionCycles.Get(cycles).Lookup(f.Name()); ok {
					funcCycles = rt.Some(v)
				}
				var problematicFuncApps []*FuncApp
				for _, p := range f.Posts() {
					problematicFuncApps = append(problematicFuncApps, Node_ShallowCollect(p, func(n Node) (*FuncApp, bool) {
						fa, ok := n.(*FuncApp)
						if !ok {
							return nil, false
						}
						// case fa: FuncApp if fa.func(input) == f => fa
						if rt.Equal(fa.Func()(input), f) {
							return fa, true
						}
						// case fa: FuncApp if funcCycles.isDefined && funcCycles.get.contains(fa.funcname) => fa
						if funcCycles.IsDefined() && funcCycles.Get().Contains(fa.Funcname()) {
							return fa, true
						}
						return nil, false
					})...)
				}
				problematicFuncAppSet := rt.SetOf(problematicFuncApps...)
				for _, fa := range problematicFuncAppSet.ToSeq() {
					calledFunc := fa.Func()(input).(*Function)
					if rt.Equal(calledFunc, f) {
						if rt.Equal(fa.Args(), rt.Map1(f.formalArgs, func(a *LocalVarDecl) Exp { return a.LocalVar() })) {
							x.ReportError(NewConsistencyError(fmt.Sprintf("Function %s has a self-reference in its postcondition and must be proven to be well-founded. Use \"result\" instead to refer to the result of the function.", f.Name()), fa.Pos()))
						} else {
							x.ReportError(NewConsistencyError(fmt.Sprintf("Function %s has a self-reference in its postcondition and must be proven to be well-founded. Add a \"decreases\" clause to prove well-foundedness.", f.Name()), fa.Pos()))
						}
					} else {
						x.ReportError(NewConsistencyError(fmt.Sprintf("Function %s has a call to mutually-recursive function %s in its postcondition and must be proven to be well-founded. Add a \"decreases\" clause to prove well-foundedness.", f.Name(), calledFunc.Name()), fa.Pos()))
					}
				}
			}
		}
	}

	// extract all decreases clauses from the program
	newProgram := x.extractDecreasesClauses().Execute(input).(*Program)

	if x.deactivated() {
		// if decreases checks are deactivated, only remove the decreases clauses from the program
		return newProgram
	}
	trafo := NewTrafo(newProgram, x.ReportError, x.config != nil && x.config.RespectFunctionPrePermAmounts().Apply())

	finalProgram := trafo.GetTransformedProgram()
	return finalProgram
}

// MapEntityVerificationResult is override def mapEntityVerificationResult(entity: Entity, input: VerificationResult): VerificationResult.
func (x *TerminationPlugin) MapEntityVerificationResult(entity Entity, input VerificationResult) VerificationResult {
	return x.translateVerificationResult(input)
}

// MapVerificationResult is override def mapVerificationResult(@unused program: Program, input: VerificationResult): VerificationResult:
// call the error transformation on possibly termination related errors.
func (x *TerminationPlugin) MapVerificationResult(program *Program, input VerificationResult) VerificationResult {
	return x.translateVerificationResult(input)
}

// translateVerificationResult is private def translateVerificationResult(input: VerificationResult): VerificationResult.
func (x *TerminationPlugin) translateVerificationResult(input VerificationResult) VerificationResult {
 if x.sourceDefault!=nil{v,k:=sourceTerminationMapVerificationResult(x,input);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Termination result map"})};return v}
	if x.deactivated() {
		return input // if decreases checks are deactivated no verification result mapping is required.
	}

	switch v := input.(type) {
	case *SuccessT:
		return input
	case *Failure:
		return NewFailure(rt.Map1(v.Errors(), func(e AbstractError) AbstractError {
			// case a@AssertFailed(Assert(_), _, _) => a.transformedError()
			if a, ok := e.(*AssertFailed); ok {
				if _, isAssert := a.OffendingNode().(*Assert); isAssert {
					return a.TransformedError()
				}
			}
			// case e => e
			return e
		}))
	default:
		panic(rt.NewMatchError(input))
	}
}

// ReportError is override def reportError(error: AbstractError): Unit.
func (x *TerminationPlugin) ReportError(error_ AbstractError) {
	x.SilverPluginBase.ReportError(error_)
}

// extractDecreasesClauses is private lazy val extractDecreasesClauses: Strategy[Node, SimpleContext[Node]].
//
// Extracts all the decreases clauses from the program (i.e. functions, methods and loops in methods body)
// and appends them to the corresponding AST node as DecreasesSpecification (Info).
func (x *TerminationPlugin) extractDecreasesClauses() Strategy[Node, SimpleContext[Node]] {
 if x.sourceDefault!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source Termination extractDecreasesClauses native API held"})}
	return x.extractDecreases.Get(func() Strategy[Node, SimpleContext[Node]] {
		return ViperStrategyObj.Slim(func(n Node) (Node, bool) {
			switch node := n.(type) {
			case *Function:
				f := node
				// decrease spec might occur as part of precondition, postcondition or both:
				pres, preDecreasesSpecification := x.extractDecreasesClausesFromExps(f.Pres())
				posts, postDecreasesSpecification := x.extractDecreasesClausesFromExps(f.Posts())

				// remove decrease spec from function:
				newFunction := NewFunction(f.Name(), f.formalArgs, f.Typ(), pres, posts, f.Body(), f.Pos(), f.Info(), f.ErrT())

				// add it again as info nodes:
				for _, dc := range []rt.Option[*DecreasesSpecification]{preDecreasesSpecification, postDecreasesSpecification} {
					if d, ok := dc.Unpack(); ok {
						newFunction = d.AppendToFunction(newFunction)
					}
				}
				return newFunction, true
			case *Method:
				m := node
				// decrease spec might occur as part of precondition, postcondition or both:
				pres, preDecreasesSpecification := x.extractDecreasesClausesFromExps(m.Pres())
				posts, postDecreasesSpecification := x.extractDecreasesClausesFromExps(m.Posts())

				// remove decrease spec from method:
				newMethod := NewMethod(m.Name(), m.formalArgs, m.FormalReturns(), pres, posts, m.Body(), m.Pos(), m.Info(), m.ErrT())

				// add it again as info nodes:
				for _, dc := range []rt.Option[*DecreasesSpecification]{preDecreasesSpecification, postDecreasesSpecification} {
					if d, ok := dc.Unpack(); ok {
						newMethod = d.AppendToMethod(newMethod)
					}
				}
				return newMethod, true
			case *While:
				w := node
				invs, decreasesSpecification := x.extractDecreasesClausesFromExps(w.Invs())

				var newWhile *While
				if !rt.Equal(invs, w.Invs()) {
					newWhile = NewWhile(w.Cond(), invs, w.Body(), w.Pos(), w.Info(), w.ErrT())
				} else {
					newWhile = w
				}

				if dc, ok := decreasesSpecification.Unpack(); ok {
					return dc.AppendToWhile(newWhile), true
				}
				return newWhile, true
			}
			return nil, false
		}, Traverse.TopDown()).RecurseFunc(func(n Node) ([]any, bool) {
			switch p := n.(type) {
			case *Program:
				// case Program(_, _, functions, _, methods, _) => Seq(functions, methods)
				return []any{p.Functions(), p.Methods()}, true
			case *Method:
				// case method: Method => Seq(method.body)
				return []any{p.Body()}, true
			}
			return nil, false
		})
	})
}

// extractDecreasesClausesFromExps is private def extractDecreasesClausesFromExps(exps: Seq[Exp]): (Seq[Exp], Option[DecreasesSpecification]).
//
// Extracts decreases clauses from the sequence of expressions.
// Only one of each decreases clause type are extracted.
// If more exist, then a consistency error is issued.
//
// @param exps sequence of expression from which decreases clauses should be extracted.
// @return exps without decreases clauses and a decreases specification containing decreases clauses from exps.
func (x *TerminationPlugin) extractDecreasesClausesFromExps(exps []Exp) ([]Exp, rt.Option[*DecreasesSpecification]) {
	decreases, pres := rt.Partition(exps, func(p Exp) bool { _, ok := p.(DecreasesClause); return ok })

	tuples := rt.Collect(decreases, func(p Exp) (*DecreasesTuple, bool) { t, ok := p.(*DecreasesTuple); return t, ok })
	// check if decreases tuple is legal
	for _, t := range tuples {
		for _, e := range t.TupleExpressions() {
			x.checkDecreasesTuple().Execute(e)
		}
	}
	if len(tuples) > 1 {
		x.ReportError(NewConsistencyError("Multiple decreases tuple.", tuples[0].Pos()))
	}
	wildcards := rt.Collect(decreases, func(p Exp) (*DecreasesWildcard, bool) { w, ok := p.(*DecreasesWildcard); return w, ok })
	if len(wildcards) > 1 {
		x.ReportError(NewConsistencyError("Multiple decreases wildcard.", wildcards[0].Pos()))
	}
	stars := rt.Collect(decreases, func(p Exp) (*DecreasesStar, bool) { s, ok := p.(*DecreasesStar); return s, ok })
	if len(stars) > 1 {
		x.ReportError(NewConsistencyError("Multiple decreases star.", stars[0].Pos()))
	}

	if len(tuples) > 0 || len(wildcards) > 0 || len(stars) > 0 {
		return pres, rt.Some(NewDecreasesSpecification(rt.HeadOption(tuples), rt.HeadOption(wildcards), rt.HeadOption(stars)))
	}
	return exps, rt.None[*DecreasesSpecification]()
}

// checkDecreasesTuple is private lazy val checkDecreasesTuple = StrategyBuilder.SlimVisitor[Node]({...}).recurseFunc({...}).
//
// Detects expressions which are not allowed as termination measure,
// i.e. which are part of the decreases tuple.
// And reports consistency errors for them.
// (Should only be applied to the tuple expression itself and not the decreases clause)
func (x *TerminationPlugin) checkDecreasesTuple() *StrategyVisitor[Node, SimpleContext[Node]] {
 if x.sourceDefault!=nil{result,k:=sourceTerminationTupleStrategy(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source Termination tuple visitor owner"})};return result}
	return x.checkDecreasesTup.Get(func() *StrategyVisitor[Node, SimpleContext[Node]] {
		return StrategyBuilder.SlimVisitor[Node](func(n Node) (struct{}, bool) {
			switch e := n.(type) {
			case *MagicWand:
				x.ReportError(NewConsistencyError("Magic wand expressions are not allowed as termination measure.", e.Pos()))
			case *InhaleExhaleExp:
				x.ReportError(NewConsistencyError("Inhale Exhale expressions are not allowed as termination measure.", e.Pos()))
			}
			return struct{}{}, true
		}).RecurseFunc(func(n Node) ([]any, bool) {
			switch e := n.(type) {
			case *CondExp:
				// case CondExp(_, e1, e2) => Seq(e1, e2)
				return []any{e.Thn(), e.Els()}, true
			case *Applying:
				// case Applying(_, exp) => Seq(exp)
				return []any{e.Body()}, true
			case *Unfolding:
				// case Unfolding(_, exp) => Seq(exp)
				return []any{e.Body()}, true
			case *CurrentPerm:
				// case CurrentPerm(_) => Nil
				return []any{}, true
			}
			return nil, false
		})
	})
}

// TerminationPluginConstantsT is the object TerminationPluginConstants.
type TerminationPluginConstantsT struct{ _ byte }

var TerminationPluginConstants = &TerminationPluginConstantsT{}

// WellFoundedOrderDomainName is val WellFoundedOrderDomainName = "WellFoundedOrder".
func (*TerminationPluginConstantsT) WellFoundedOrderDomainName() string { return "WellFoundedOrder" }

// codeHashCode is Scala's String.hashCode (the JDK's h*31 + c polynomial, int32 arithmetic); the result is cast to Short by the caller.
func codeHashCode(s string) int32 {
	var h int32
	for _, c := range utf16.Encode([]rune(s)) {
		h = 31*h + int32(c)
	}
	return h
}
