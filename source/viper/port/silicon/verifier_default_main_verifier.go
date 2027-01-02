// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Silicon src/main/scala/verifier/DefaultMainVerifier.scala

package silicon

import (
	"fmt"
	"math/rand/v2"
	"regexp"
	"strings"
	"time"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

/* TODO: Extract a suitable MainVerifier interface, probably including
 *         - def verificationPoolManager: VerificationPoolManager)
 *         - def uniqueIdCounter: String)
 */

type MainVerifier interface {
	Verifier
	Is_MainVerifier()
	NextUniqueVerifierId() string
	VerificationPoolManager() VerificationPoolManager
	RootSymbExLogger() SymbExLogger[MemberSymbExLogger]
	CreateWorkerVerifier() WorkerVerifier
}

// DefaultMainVerifier is class DefaultMainVerifier(config, reporter, rootSymbExLogger) extends BaseVerifier(config, "00")
// with MainVerifier with DefaultFunctionVerificationUnitProvider with DefaultPredicateVerificationUnitProvider.
type DefaultMainVerifier interface {
	BaseVerifier
	MainVerifier
	DefaultFunctionVerificationUnitProvider
	DefaultPredicateVerificationUnitProvider
	Is_DefaultMainVerifier()

	PreambleReader() PreambleReader[string, string]
	SequencesContributor() *DefaultSequencesContributor
	SetsContributor() *DefaultSetsContributor
	MultisetsContributor() *DefaultMultisetsContributor
	MapsContributor() *DefaultMapsContributor
	DomainsContributor() *DefaultDomainsContributor
	FieldValueFunctionsContributor() *DefaultFieldValueFunctionsContributor
	PredSnapGenerator() *PredicateSnapGenerator
	HeapFunctionsContributor() *MaskHeapFunctionsContributor
	PredicateAndWandSnapFunctionsContributor() *DefaultPredicateAndWandSnapFunctionsContributor
	MagicWandSnapFunctionsContributor() *MagicWandSnapFunctionsContributor
	VerificationPoolManager_() VerificationPoolManager
	AxiomsAfterAnalysis() []Term
	PostConditionAxioms() []Term
	AllProvers() AllProvers
	VerifyMember(v Verifier, member silver.Member, doVerify func(Verifier, silver.Member) []VerificationResult) []VerificationResult
	Verify(originalProgram *silver.Program, cfgs []*silver.SilverCfg, inputFile rt.Option[string]) []VerificationResult
	AfterVerification(verificationResults []VerificationResult, program *silver.Program, inputFile rt.Option[string])
}

// DefaultMainVerifierBase holds the state and behaviour of class DefaultMainVerifier.
type DefaultMainVerifierBase struct {
 sourceMain *sourceMainVerifierOwner
	BaseVerifierBase

	reporter         silver.Reporter
	rootSymbExLogger SymbExLogger[MemberSymbExLogger]
	debugMode        bool
	uniqueIdCounter  *Counter

	preambleReader                           PreambleReader[string, string]
	sequencesContributor                     *DefaultSequencesContributor
	setsContributor                          *DefaultSetsContributor
	multisetsContributor                     *DefaultMultisetsContributor
	mapsContributor                          *DefaultMapsContributor
	domainsContributor                       *DefaultDomainsContributor
	fieldValueFunctionsContributor           *DefaultFieldValueFunctionsContributor
	predSnapGenerator                        *PredicateSnapGenerator
	heapFunctionsContributor                 *MaskHeapFunctionsContributor
	predicateAndWandSnapFunctionsContributor *DefaultPredicateAndWandSnapFunctionsContributor
	magicWandSnapFunctionsContributor        *MagicWandSnapFunctionsContributor

	verificationPoolManager_ rt.Lazy[VerificationPoolManager]
	statefulSubcomponents_   rt.Lazy[[]silver.StatefulComponent]

	// Nested Scala objects, which are initialised on first use
	defaultAllProvers         rt.Lazy[*DefaultAllProversT]
	defaultFunctionsSupporter rt.Lazy[*DefaultFunctionsSupporterT]
	predicateSupporter        rt.Lazy[*PredicateSupporterObjT]

	analysisOrder               []PreambleContributor[Sort, any, any]
	sortDeclarationOrder        []PreambleContributor[Sort, any, any]
	sortWrapperDeclarationOrder []PreambleContributor[Sort, any, any]
	symbolDeclarationOrder      []PreambleContributor[Sort, any, any]
	axiomDeclarationOrder       []PreambleContributor[Sort, any, any]
}

// DefaultMainVerifierImpl is the instantiable class DefaultMainVerifier.
type DefaultMainVerifierImpl struct {
	DefaultMainVerifierBase
}

func NewDefaultMainVerifier(config *Config, reporter silver.Reporter, rootSymbExLogger SymbExLogger[MemberSymbExLogger]) DefaultMainVerifier {
	x := &DefaultMainVerifierImpl{}
	x.InitSelf(x)
	x.InitDefaultMainVerifier(config, reporter, rootSymbExLogger)
	return x
}

// InitDefaultMainVerifier is the constructor body. As in Scala, it calls the overridable member functionsSupporter;
// a subclass overriding that member has to be able to answer it before calling this function.
func (b *DefaultMainVerifierBase) InitDefaultMainVerifier(config *Config, reporter silver.Reporter, rootSymbExLogger SymbExLogger[MemberSymbExLogger]) { b.requireOrdinarySourceMain();
	b.reporter = reporter
	b.rootSymbExLogger = rootSymbExLogger
	b.InitBaseVerifier(config, "00")

	VerifierObj.SetConfig(config)

	b.debugMode = config.EnableDebugging().Apply()

	b.uniqueIdCounter = NewCounter(1)

	b.preambleReader = NewSMTLib2PreambleReader()

	b.sequencesContributor = NewDefaultSequencesContributor(b.DomainTranslator(), config)
	b.setsContributor = NewDefaultSetsContributor(b.DomainTranslator(), config)
	b.multisetsContributor = NewDefaultMultisetsContributor(b.DomainTranslator(), config)
	b.mapsContributor = NewDefaultMapsContributor(b.DomainTranslator(), config)
	b.domainsContributor = NewDefaultDomainsContributor(b.SymbolConverter(), b.DomainTranslator())
	b.fieldValueFunctionsContributor = NewDefaultFieldValueFunctionsContributor(b.preambleReader, b.SymbolConverter(), b.TermConverter(), config)
	b.predSnapGenerator = NewPredicateSnapGenerator(b.SymbolConverter(), b.SnapshotSupporter())
	b.heapFunctionsContributor = NewMaskHeapFunctionsContributor(b.preambleReader, b.SymbolConverter(), b.TermConverter(), config)
	b.predicateAndWandSnapFunctionsContributor = NewDefaultPredicateAndWandSnapFunctionsContributor(b.preambleReader, b.TermConverter(), b.predSnapGenerator, config)
	b.magicWandSnapFunctionsContributor = NewMagicWandSnapFunctionsContributor(b.preambleReader)

	/* Prover preamble: After program analysis */

	fieldValueFunctionsContributor := &defaultMainVerifierFvfContributor{b.fieldValueFunctionsContributor}

	b.analysisOrder = []PreambleContributor[Sort, any, any]{
		b.sequencesContributor,
		b.setsContributor,
		b.multisetsContributor,
		b.mapsContributor,
		b.domainsContributor,
		fieldValueFunctionsContributor,
		b.heapFunctionsContributor,
		b.predicateAndWandSnapFunctionsContributor,
		b.magicWandSnapFunctionsContributor,
		b.self().FunctionsSupporter(),
		b.self().PredicateSupporter(),
	}

	b.sortDeclarationOrder = []PreambleContributor[Sort, any, any]{
		b.sequencesContributor,
		b.setsContributor,
		b.multisetsContributor,
		b.mapsContributor,
		b.domainsContributor,
		fieldValueFunctionsContributor,
		b.heapFunctionsContributor,
		b.predicateAndWandSnapFunctionsContributor,
		b.magicWandSnapFunctionsContributor,
		b.self().FunctionsSupporter(),
		b.self().PredicateSupporter(),
	}

	b.sortWrapperDeclarationOrder = []PreambleContributor[Sort, any, any]{
		b.sequencesContributor,
		b.setsContributor,
		b.multisetsContributor,
		b.mapsContributor,
		b.domainsContributor,
		fieldValueFunctionsContributor,
		b.heapFunctionsContributor,
		b.predicateAndWandSnapFunctionsContributor,
		b.magicWandSnapFunctionsContributor,
		b.self().FunctionsSupporter(),
		b.self().PredicateSupporter(),
	}

	b.symbolDeclarationOrder = []PreambleContributor[Sort, any, any]{
		/* Sequences depend on multisets ($Multiset.fromSeq, which is
		 * additionally axiomatised in the sequences axioms).
		 * Multisets depend on sets ($Multiset.fromSet).
		 * Maps depend on sets (Map_domain, Map_range, Map_cardinality).
		 */
		b.setsContributor,
		b.multisetsContributor,
		b.sequencesContributor,
		b.mapsContributor,
		b.domainsContributor,
		fieldValueFunctionsContributor,
		b.heapFunctionsContributor,
		b.predicateAndWandSnapFunctionsContributor,
		b.magicWandSnapFunctionsContributor,
		b.self().FunctionsSupporter(),
		b.self().PredicateSupporter(),
	}

	b.axiomDeclarationOrder = []PreambleContributor[Sort, any, any]{
		b.sequencesContributor,
		b.setsContributor,
		b.multisetsContributor,
		b.mapsContributor,
		b.domainsContributor,
		fieldValueFunctionsContributor,
		b.heapFunctionsContributor,
		b.predicateAndWandSnapFunctionsContributor,
		b.magicWandSnapFunctionsContributor,
		b.self().FunctionsSupporter(),
		b.self().PredicateSupporter(),
	}
}

// defaultMainVerifierFvfContributor views the field value functions contributor, whose sorts are FieldValueFunctions,
// as a contributor of Sorts (in Scala, PreambleContributor is covariant in its sorts).
type defaultMainVerifierFvfContributor struct {
	*DefaultFieldValueFunctionsContributor
}

func (c *defaultMainVerifierFvfContributor) SortsAfterAnalysis() []Sort {
	return rt.Up[Sort](c.DefaultFieldValueFunctionsContributor.SortsAfterAnalysis())
}

func (*DefaultMainVerifierBase) Is_MainVerifier()                             {}
func (*DefaultMainVerifierBase) Is_DefaultMainVerifier()                      {}
func (*DefaultMainVerifierBase) Is_VerifierComponent()                        {}
func (*DefaultMainVerifierBase) Is_DefaultFunctionVerificationUnitProvider()  {}
func (*DefaultMainVerifierBase) Is_DefaultPredicateVerificationUnitProvider() {}

func (b *DefaultMainVerifierBase) self() DefaultMainVerifier {
	return b.Self().(DefaultMainVerifier)
}

func (b *DefaultMainVerifierBase) Reporter() silver.Reporter { b.requireSourceMainGetter("Reporter"); return b.reporter }
func (b *DefaultMainVerifierBase) RootSymbExLogger() SymbExLogger[MemberSymbExLogger] { b.requireSourceMainGetter("RootSymbExLogger");
	return b.rootSymbExLogger
}
func (b *DefaultMainVerifierBase) DebugMode() bool { b.requireSourceMainGetter("DebugMode"); return b.debugMode }

// FunctionsSupporter is the member of the mixin DefaultFunctionVerificationUnitProvider.
func (b *DefaultMainVerifierBase) FunctionsSupporter() FunctionsSupporter {
 if b.sourceMain!=nil{x,k:=sourceMainFunctionsSupporter(b);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected main FunctionsSupporter module held"})};return x}
	return b.defaultFunctionsSupporter.Get(func() *DefaultFunctionsSupporterT {
		return NewDefaultFunctionsSupporterT(b.self())
	})
}

// PredicateSupporter is the object predicateSupporter of the mixin DefaultPredicateVerificationUnitProvider.
func (b *DefaultMainVerifierBase) PredicateSupporter() PredicateVerificationUnit {
 if b.sourceMain!=nil{x,k:=sourceMainPredicateSupporter(b);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected main PredicateSupporter module held"})};return x}
	return b.predicateSupporter.Get(func() *PredicateSupporterObjT {
		return NewPredicateSupporterObj(b.self())
	})
}

func (b *DefaultMainVerifierBase) NextUniqueVerifierId() string { if b.sourceMain!=nil{text,k:=sourceMainNextVerifierID(b);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected MainVerifier unique id held"})};return text};b.requireOrdinarySourceMain();
	return fmt.Sprintf("%02d", b.uniqueIdCounter.Next())
}

func (b *DefaultMainVerifierBase) OpenSymbExLogger(member silver.Member) { b.requireOrdinarySourceMain();
	self := b.self()
	self.SetSymbExLog(self.RootSymbExLogger().OpenMemberScope(member, self.Decider().Pcs()))
}

func (b *DefaultMainVerifierBase) CreateWorkerVerifier() WorkerVerifier { if b.sourceMain!=nil{x,k:=sourceMainCreateWorker(b);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected MainVerifier worker constructor held"})};return x};b.requireOrdinarySourceMain();
	self := b.self()
	return NewWorkerVerifier(self, self.NextUniqueVerifierId(), self.Reporter(), self.DebugMode())
}

func (b *DefaultMainVerifierBase) PreambleReader() PreambleReader[string, string] { b.requireSourceMainGetter("PreambleReader");
	return b.preambleReader
}

func (b *DefaultMainVerifierBase) SequencesContributor() *DefaultSequencesContributor { b.requireSourceMainGetter("SequencesContributor");
	return b.sequencesContributor
}
func (b *DefaultMainVerifierBase) SetsContributor() *DefaultSetsContributor { b.requireSourceMainGetter("SetsContributor"); return b.setsContributor }
func (b *DefaultMainVerifierBase) MultisetsContributor() *DefaultMultisetsContributor { b.requireSourceMainGetter("MultisetsContributor");
	return b.multisetsContributor
}
func (b *DefaultMainVerifierBase) MapsContributor() *DefaultMapsContributor { b.requireSourceMainGetter("MapsContributor"); return b.mapsContributor }
func (b *DefaultMainVerifierBase) DomainsContributor() *DefaultDomainsContributor { b.requireSourceMainGetter("DomainsContributor");
	return b.domainsContributor
}
func (b *DefaultMainVerifierBase) FieldValueFunctionsContributor() *DefaultFieldValueFunctionsContributor { b.requireSourceMainGetter("FieldValueFunctionsContributor");
	return b.fieldValueFunctionsContributor
}
func (b *DefaultMainVerifierBase) PredSnapGenerator() *PredicateSnapGenerator { b.requireSourceMainGetter("PredSnapGenerator");
	return b.predSnapGenerator
}
func (b *DefaultMainVerifierBase) HeapFunctionsContributor() *MaskHeapFunctionsContributor { b.requireSourceMainGetter("HeapFunctionsContributor");
	return b.heapFunctionsContributor
}
func (b *DefaultMainVerifierBase) PredicateAndWandSnapFunctionsContributor() *DefaultPredicateAndWandSnapFunctionsContributor { b.requireSourceMainGetter("PredicateAndWandSnapFunctionsContributor");
	return b.predicateAndWandSnapFunctionsContributor
}
func (b *DefaultMainVerifierBase) MagicWandSnapFunctionsContributor() *MagicWandSnapFunctionsContributor { b.requireSourceMainGetter("MagicWandSnapFunctionsContributor");
	return b.magicWandSnapFunctionsContributor
}

func (b *DefaultMainVerifierBase) VerificationPoolManager_() VerificationPoolManager { if b.sourceMain!=nil{x,k:=sourceMainVerificationPool(b);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected MainVerifier pool Lazy held"})};return x};b.requireOrdinarySourceMain();
	return b.verificationPoolManager_.Get(func() VerificationPoolManager {
		return NewDefaultVerificationPoolManager(b.self())
	})
}

func (b *DefaultMainVerifierBase) VerificationPoolManager() VerificationPoolManager { if b.sourceMain!=nil{return b.self().VerificationPoolManager_()};b.requireOrdinarySourceMain();
	return b.self().VerificationPoolManager_()
}

func (b *DefaultMainVerifierBase) statefulSubcomponents() []silver.StatefulComponent { b.requireOrdinarySourceMain();
	return b.statefulSubcomponents_.Get(func() []silver.StatefulComponent {
		return []silver.StatefulComponent{
			b.uniqueIdCounter,
			b.sequencesContributor, b.setsContributor, b.multisetsContributor, b.mapsContributor, b.domainsContributor,
			b.fieldValueFunctionsContributor,
			b.predSnapGenerator, b.predicateAndWandSnapFunctionsContributor,
			b.heapFunctionsContributor,
			MaskHeapSupporter,
			b.magicWandSnapFunctionsContributor,
			b.self().FunctionsSupporter(), b.self().PredicateSupporter(),
			b.self().VerificationPoolManager(),
			MultiRunRecorders, /* In lieu of a better place, include MultiRunRecorders singleton here */
		}
	})
}

/* Lifetime */

func (b *DefaultMainVerifierBase) Start() { if b.sourceMain!=nil{if !sourceMainVerifierLifecycle(b,"Start"){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected MainVerifier lifecycle held"})};return};b.requireOrdinarySourceMain();
	b.BaseVerifierBase.Start()
	for _, c := range b.statefulSubcomponents() {
		c.Start()
	}
}

func (b *DefaultMainVerifierBase) Reset() { b.requireOrdinarySourceMain();
	b.BaseVerifierBase.Reset()
	for _, c := range b.statefulSubcomponents() {
		c.Reset()
	}
}

func (b *DefaultMainVerifierBase) Stop() { if b.sourceMain!=nil{if !sourceMainVerifierLifecycle(b,"Stop"){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected MainVerifier lifecycle held"})};return};b.requireOrdinarySourceMain();
	b.BaseVerifierBase.Stop()
	for _, c := range b.statefulSubcomponents() {
		c.Stop()
	}
}

func (b *DefaultMainVerifierBase) AxiomsAfterAnalysis() []Term { b.requireOrdinarySourceMain();
	return b.domainsContributor.AxiomsAfterAnalysis()
}

func (b *DefaultMainVerifierBase) PostConditionAxioms() []Term { b.requireOrdinarySourceMain();
	return b.self().FunctionsSupporter().GetPostConditionAxioms()
}

/* Verifier orchestration */

func (b *DefaultMainVerifierBase) AllProvers() AllProvers { if b.sourceMain!=nil{return b.DefaultAllProvers()};b.requireOrdinarySourceMain();return b.DefaultAllProvers() }

// DefaultAllProversT is the nested object DefaultAllProvers extends AllProvers; there is one instance per main verifier.
type DefaultAllProversT struct {
	AllProversBase
}

func (b *DefaultMainVerifierBase) DefaultAllProvers() *DefaultAllProversT { if b.sourceMain!=nil{x,k:=sourceMainAllProversModule(b);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected AllProvers module held"})};return x};b.requireOrdinarySourceMain();
	return b.defaultAllProvers.Get(func() *DefaultAllProversT {
		x := &DefaultAllProversT{}
		x.InitSelf(x)
		x.InitAllProvers(b.self())
		return x
	})
}

type AllProvers interface {
	ProverLike
	Is_AllProvers()
}

// AllProversBase holds the concrete members of the trait AllProvers, which is nested in DefaultMainVerifier.
type AllProversBase struct {
 sourceAggregate *sourceAggregateOwner
	ProverLikeBase
	mainVerifier DefaultMainVerifier // the enclosing instance
}

func (p *AllProversBase) InitAllProvers(mainVerifier DefaultMainVerifier) {
 if p.sourceAggregate!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected AllProvers native reinit held"})};if m,k:=mainVerifier.(*DefaultMainVerifierImpl);k&&m.sourceMain!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected main native AllProvers ctor held"})}
	p.mainVerifier = mainVerifier
	p.ProverLikeInit()
}

func (*AllProversBase) Is_AllProvers() {}

func (p *AllProversBase) Emit(content string) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};if !sourceAggregateEmit(p.sourceAggregate,content){sourceAggregateUnavailable()};return}
	p.mainVerifier.Decider().Prover().Emit(content)
	p.mainVerifier.VerificationPoolManager_().PooledVerifiers().Emit(content)
}

func (p *AllProversBase) Emit2(contents []string) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};sourceAggregateUnavailable()}
	p.mainVerifier.Decider().Prover().Emit2(contents)
	p.mainVerifier.VerificationPoolManager_().PooledVerifiers().Emit2(contents)
}

func (p *AllProversBase) Assume(term Term) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};if !sourceAggregateAssume(p.sourceAggregate,term){sourceAggregateUnavailable()};return}
	p.mainVerifier.Decider().Prover().Assume(term)
	p.mainVerifier.VerificationPoolManager_().PooledVerifiers().Assume(term)
}

func (p *AllProversBase) Declare(decl Decl) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};if !sourceAggregateDeclare(p.sourceAggregate,decl){sourceAggregateUnavailable()};return}
	p.mainVerifier.Decider().Prover().Declare(decl)
	p.mainVerifier.VerificationPoolManager_().PooledVerifiers().Declare(decl)
}

func (p *AllProversBase) Comment(content func() string) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};if content==nil||!sourceAggregateComment(p.sourceAggregate,func()(string,bool){return content(),true}){sourceAggregateUnavailable()};return}
	var lazyC rt.Lazy[string]
	c := func() string { return lazyC.Get(content) }
	p.mainVerifier.Decider().Prover().Comment(c)
	p.mainVerifier.VerificationPoolManager_().PooledVerifiers().Comment(c)
}

func (p *AllProversBase) Saturate(timeout int, comment string) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};if int(int32(timeout))!=timeout||!sourceAggregateSaturateDirect(p.sourceAggregate,int32(timeout),comment){sourceAggregateUnavailable()};return}
	p.mainVerifier.Decider().Prover().Saturate(timeout, comment)
	p.mainVerifier.VerificationPoolManager_().PooledVerifiers().Saturate(timeout, comment)
}

func (p *AllProversBase) Saturate2(data rt.Option[*ProverStateSaturationTimeout]) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};sourceAggregateUnavailable()}
	p.mainVerifier.Decider().Prover().Saturate2(data)
	p.mainVerifier.VerificationPoolManager_().PooledVerifiers().Saturate2(data)
}

func (p *AllProversBase) EmitSettings(contents []string) {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};sourceAggregateUnavailable()}
	p.mainVerifier.Decider().Prover().EmitSettings(contents)
	p.mainVerifier.VerificationPoolManager_().PooledVerifiers().EmitSettings(contents)
}

func (p *AllProversBase) SetOption(name string, value string) string {
 if p.sourceAggregate!=nil{if !sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase){sourceAggregateUnavailable()};old,k:=sourceAggregateSetOption(p.sourceAggregate,name,value);if !k{sourceAggregateUnavailable()};return old.text}
	p.mainVerifier.Decider().Prover().SetOption(name, value)
	return p.mainVerifier.VerificationPoolManager_().PooledVerifiers().SetOption(name, value)
}

/* Program verification */

// VerifyMember verifies `member` using the verifier `v` by invoking `doVerify(v, member)`. This is a hook for subclasses
// that need to set up and tear down per-member state around the verification of each member.
func (b *DefaultMainVerifierBase) VerifyMember(v Verifier, member silver.Member, doVerify func(Verifier, silver.Member) []VerificationResult) []VerificationResult { b.requireOrdinarySourceMain();
	return doVerify(v, member)
}

func (b *DefaultMainVerifierBase) Verify(originalProgram *silver.Program, cfgs []*silver.SilverCfg, inputFile rt.Option[string]) []VerificationResult { b.requireOrdinarySourceMain();
	self := b.self()
	config := b.Config()
	reporter := self.Reporter()
	logger := b.Logger()

	/** Trigger computation is currently not thread-safe; hence, all triggers are computed
	 * up-front, before the program is verified in parallel.
	 * This is done bottom-up to ensure that nested quantifiers are transformed as well
	 * (top-down should also work, but the default of 'innermost' won't).
	 * See also [[viper.silicon.utils.ast.autoTrigger]].
	 */
	program := rt.As[*silver.Program](originalProgram.Transform(func(n silver.Node) (silver.Node, bool) {
		if forall, ok := n.(*silver.Forall); ok && forall.IsPure() {
			res := Ast.AutoTrigger(forall, forall.AutoTrigger())
			if len(res.Triggers()) == 0 {
				reporter.Report(silver.NewWarningsDuringVerification([]*silver.VerifierWarning{
					silver.NewVerifierWarning("No triggers provided or inferred for quantifier.", res.Pos())}))
			}
			reporter.Report(silver.NewQuantifierChosenTriggersMessage(res, res.Triggers(), forall.Triggers()))
			return res, true
		}
		if exists, ok := n.(*silver.Exists); ok {
			res := Ast.AutoTrigger(exists, exists.AutoTrigger())
			if len(res.Triggers()) == 0 {
				reporter.Report(silver.NewWarningsDuringVerification([]*silver.VerifierWarning{
					silver.NewVerifierWarning("No triggers provided or inferred for quantifier.", res.Pos())}))
			}
			reporter.Report(silver.NewQuantifierChosenTriggersMessage(res, res.Triggers(), exists.Triggers()))
			return res, true
		}
		return nil, false
	}, silver.Traverse.BottomUp()))

	// TODO: Autotrigger for cfgs.

	if config.ConditionalizePermissions().Apply() {
		program = NewConditionalPermissionRewriter().Rewrite(program, !config.RespectFunctionPrePermAmounts().Apply())
	}

	if config.PrintTranslatedProgram().Apply() {
		fmt.Println(rt.Str(program))
	}

	b.predSnapGenerator.Setup(program) // TODO: Why did Nadja put this here?

	allProvers := self.AllProvers()
	dashes := func() string { return strings.Repeat("-", 60) }

	allProvers.Comment(func() string { return "Started: " + time.Now().Format("2006-01-02 15:04:05") /*bookkeeper.formattedStartTime*/ })
	allProvers.Comment(func() string { return "Silicon.version: " + SiliconObj.Version() })
	allProvers.Comment(func() string {
		return "Input file: " + inputFile.GetOrElse(func() string { return "<unknown>" })
	})
	allProvers.Comment(func() string { return "Verifier id: " + b.UniqueId() })
	allProvers.Comment(dashes)
	allProvers.Comment(func() string { return "Begin preamble" })

	allProvers.Comment(func() string { return strings.Repeat("/", 10) + " Static preamble" })
	b.emitStaticPreamble(allProvers)

	functionData, predicateData := b.analyzeProgramAndEmitPreambleContributions(program, allProvers) // TODO: Add support for cfgs.

	allProvers.Comment(func() string { return "End preamble" })
	allProvers.Comment(dashes)

	allProvers.Saturate2(config.ProverSaturationTimeouts().AfterPrelude())

	/* TODO: A workaround for Silver issue #94. toList must be before flatMap.
	 *       Otherwise Set will be used internally and some error messages will be lost.
	 */
	functionVerificationResults := rt.FlatMap(self.FunctionsSupporter().Units(), func(function *silver.Function) []VerificationResult {
		startTime := time.Now().UnixMilli()
		results := rt.TryCatch(func() []VerificationResult {
			return self.VerifyMember(self, function, func(v1 Verifier, f silver.Member) []VerificationResult {
				return rt.FlatMap(
					v1.(DefaultFunctionVerificationUnitProvider).FunctionsSupporter().Verify2(
						b.createInitialState(f, program, functionData, predicateData), f.(*silver.Function)),
					b.extractAllVerificationResults)
			})
		}, func(error) ([]VerificationResult, bool) {
			logger.Error(fmt.Sprintf("An exception was thrown while verifying function `%s`.", function.Name()))
			return nil, false
		}, nil)
		elapsed := time.Now().UnixMilli() - startTime
		reporter.Report(silver.VerificationResultMessageObj.Apply2("silicon", function, elapsed, ReportingPkg.CondenseToViperResult(results)))
		logger.Debug(fmt.Sprintf("Silicon finished verification of function `%s` in %s seconds with the following result: %s",
			function.Name(), silver.FormatPkg.FormatMillisReadably(elapsed), rt.Str(ReportingPkg.CondenseToViperResult(results))))
		return b.setErrorScope(results, function)
	})

	predicateVerificationResults := rt.FlatMap(self.PredicateSupporter().Units(), func(predicate *silver.Predicate) []VerificationResult {
		startTime := time.Now().UnixMilli()
		results := rt.TryCatch(func() []VerificationResult {
			return self.VerifyMember(self, predicate, func(v1 Verifier, p silver.Member) []VerificationResult {
				return rt.FlatMap(
					v1.(DefaultPredicateVerificationUnitProvider).PredicateSupporter().Verify(
						b.createInitialState(p, program, functionData, predicateData), p.(*silver.Predicate)),
					b.extractAllVerificationResults)
			})
		}, func(error) ([]VerificationResult, bool) {
			logger.Error(fmt.Sprintf("An exception was thrown while verifying predicate `%s`.", predicate.Name()))
			return nil, false
		}, nil)
		elapsed := time.Now().UnixMilli() - startTime
		reporter.Report(silver.VerificationResultMessageObj.Apply2("silicon", predicate, elapsed, ReportingPkg.CondenseToViperResult(results)))
		logger.Debug(fmt.Sprintf("Silicon finished verification of predicate `%s` in %s seconds with the following result: %s",
			predicate.Name(), silver.FormatPkg.FormatMillisReadably(elapsed), rt.Str(ReportingPkg.CondenseToViperResult(results))))
		return b.setErrorScope(results, predicate)
	})

	b.self().Decider().Prover().Stop()

	poolManager := self.VerificationPoolManager_()

	poolManager.PooledVerifiers().Comment(dashes)
	poolManager.PooledVerifiers().Comment(func() string { return "Begin function- and predicate-related preamble" })
	self.PredicateSupporter().DeclareSortsAfterVerification(poolManager.PooledVerifiers())
	self.FunctionsSupporter().DeclareSortsAfterVerification(poolManager.PooledVerifiers())
	self.PredicateSupporter().DeclareSymbolsAfterVerification(poolManager.PooledVerifiers())
	self.FunctionsSupporter().DeclareSymbolsAfterVerification(poolManager.PooledVerifiers())
	self.PredicateSupporter().EmitAxiomsAfterVerification(poolManager.PooledVerifiers())
	self.FunctionsSupporter().EmitAxiomsAfterVerification(poolManager.PooledVerifiers())
	poolManager.PooledVerifiers().Comment(func() string { return "End function- and predicate-related preamble" })
	poolManager.PooledVerifiers().Comment(dashes)

	verificationTaskFutures := rt.Concat(
		rt.Map1(rt.FilterNot(program.Methods(), b.excludeMethod), func(method *silver.Method) concurrencyFuture[[]VerificationResult] {
			s := b.createInitialState(method, program, functionData, predicateData).Copy(func(c *StateFields) {
				c.parallelizeBranches = VerifierObj.Config().ParallelizeBranches().Apply()
			}) /* [BRANCH-PARALLELISATION] */

			return poolManager.QueueVerificationTask(func(v WorkerVerifier) []VerificationResult {
				startTime := time.Now().UnixMilli()
				results := rt.TryCatch(func() []VerificationResult {
					return self.VerifyMember(v, method, func(v1 Verifier, m silver.Member) []VerificationResult {
						return rt.FlatMap(v1.(WorkerVerifier).MethodSupporter().Verify2(s, m.(*silver.Method)), b.extractAllVerificationResults)
					})
				}, func(error) ([]VerificationResult, bool) {
					logger.Error(fmt.Sprintf("An exception was thrown while verifying method `%s`.", method.Name()))
					return nil, false
				}, nil)
				elapsed := time.Now().UnixMilli() - startTime

				reporter.Report(silver.VerificationResultMessageObj.Apply2("silicon", method, elapsed, ReportingPkg.CondenseToViperResult(results)))
				logger.Debug(fmt.Sprintf("Silicon finished verification of method `%s` in %s seconds with the following result: %s",
					method.Name(), silver.FormatPkg.FormatMillisReadably(elapsed), rt.Str(ReportingPkg.CondenseToViperResult(results))))

				return b.setErrorScope(results, method)
			})
		}),
		rt.Map1(cfgs, func(cfg *silver.SilverCfg) concurrencyFuture[[]VerificationResult] {
			s := b.createInitialState2(cfg, program, functionData, predicateData).Copy(func(c *StateFields) {
				c.parallelizeBranches = true
			}) /* [BRANCH-PARALLELISATION] */

			return poolManager.QueueVerificationTask(func(v WorkerVerifier) []VerificationResult {
				startTime := time.Now().UnixMilli()

				results := rt.TryCatch(func() []VerificationResult {
					return rt.FlatMap(v.CfgSupporter().Verify(s, cfg), b.extractAllVerificationResults)
				}, func(error) ([]VerificationResult, bool) {
					logger.Error("An exception was thrown while verifying a cfg.")
					return nil, false
				}, nil)
				elapsed := time.Now().UnixMilli() - startTime

				reporter.Report(silver.VerificationResultMessageObj.Apply("silicon" /*, cfg*/, elapsed, ReportingPkg.CondenseToViperResult(results)))
				logger.Debug(fmt.Sprintf("Silicon finished verification of method `CFG` in %s seconds with the following result: %s",
					silver.FormatPkg.FormatMillisReadably(elapsed), rt.Str(ReportingPkg.CondenseToViperResult(results))))

				return results
			})
		}))

	methodVerificationResults := rt.FlatMap(verificationTaskFutures, func(f concurrencyFuture[[]VerificationResult]) []VerificationResult {
		return f.Get()
	})

	if config.IdeModeAdvanced().Apply() {
		reporter.Report(silver.NewExecutionTraceReport(
			rt.Up[any](self.RootSymbExLogger().Logs()),
			rt.Up[any](self.AxiomsAfterAnalysis()),
			rt.Up[any](self.PostConditionAxioms())))
	}
	reporter.Report(silver.NewVerificationTerminationMessage())

	verificationResults := rt.Concat(functionVerificationResults,
		predicateVerificationResults,
		methodVerificationResults)

	if VerifierObj.Config().EnableDebugging().Apply() {
		debugger := NewSiliconDebugger(verificationResults, b.IdentifierFactory(), reporter, silver.FrontendStateCache.Resolver(), silver.FrontendStateCache.Pprogram(), silver.FrontendStateCache.Translator(), self)
		debugger.StartDebugger()
	}

	self.AfterVerification(verificationResults, program, inputFile)

	return verificationResults
}

func (b *DefaultMainVerifierBase) AfterVerification(verificationResults []VerificationResult, program *silver.Program, inputFile rt.Option[string]) { b.requireOrdinarySourceMain();
}

func (b *DefaultMainVerifierBase) createInitialState(member silver.Member,
	program *silver.Program,
	functionData rt.Map[string, *FunctionData],
	predicateData rt.Map[string, *PredicateData]) *State { b.requireOrdinarySourceMain();
	reporter := b.self().Reporter()

	quantifiedFields := InsertionOrderedSetObj_Apply4(silver.QuantifiedPermissions.QuantifiedFields(member, program).ToSeq())
	quantifiedPredicates := InsertionOrderedSetObj_Apply4(silver.QuantifiedPermissions.QuantifiedPredicates(member, program).ToSeq())
	quantifiedMagicWands := InsertionOrderedSetObj_Apply4(rt.Map1(silver.QuantifiedPermissions.QuantifiedMagicWands(member, program).ToSeq(),
		func(wand *silver.MagicWand) *MagicWandIdentifier { return MagicWandIdentifierObj.Apply(wand, program) }))
	resourceTriggers := InsertionOrderedSetObj_Apply4(rt.Map1(silver.QuantifiedPermissions.ResourceTriggers(member, program).ToSeq(),
		func(r silver.Resource) any {
			if wand, ok := r.(*silver.MagicWand); ok {
				return MagicWandIdentifierObj.Apply(wand, program)
			}
			return r
		}))

	var mce bool
	if mode, ok := AnnotationSupporter.GetExhaleMode(member, reporter).Unpack(); ok {
		switch {
		case rt.Equal(mode, MoreComplete):
			mce = true
		case rt.Equal(mode, Greedy) || rt.Equal(mode, MoreCompleteOnDemand):
			if VerifierObj.Config().Counterexample().IsSupplied() {
				reporter.Report(silver.NewAnnotationWarning(fmt.Sprintf("Member %s has exhaleMode annotation that may interfere with counterexample generation.", member.Name())))
			}
			mce = false
		default:
			panic(rt.NewMatchError(mode))
		}
	} else {
		mce = rt.Equal(VerifierObj.Config().ExhaleMode(), MoreComplete)
	}
	var mceQP bool
	if mode, ok := AnnotationSupporter.GetExhaleModeQP(member, reporter).Unpack(); ok {
		switch {
		case rt.Equal(mode, MoreComplete):
			mceQP = true
		case rt.Equal(mode, Greedy) || rt.Equal(mode, MoreCompleteOnDemand):
			mceQP = false
		default:
			panic(rt.NewMatchError(mode))
		}
	} else {
		mceQP = rt.Equal(VerifierObj.Config().ExhaleModeQP(), MoreComplete)
	}
	moreJoinsAnnotated := AnnotationSupporter.GetJoinMode(member, reporter)
	moreJoins := JoinMode.Off()
	if _, ok := member.(*silver.Method); ok {
		moreJoins = moreJoinsAnnotated.GetOrElse(func() *rt.EnumValue {
			return VerifierObj.Config().MoreJoins().GetOrElse(func() *rt.EnumValue { return JoinMode.Off() })
		})
	}

	// case ast.CurrentPerm(la: ast.LocationAccess) => la.loc(program)
	currentPermLocation := func(n silver.Node) (silver.Location, bool) {
		if cp, ok := n.(*silver.CurrentPerm); ok {
			if la, ok := cp.Res().(silver.LocationAccess); ok {
				return la.Loc2(program), true
			}
		}
		return nil, false
	}
	whenExhalingLocations := func(e silver.Exp) []silver.Location {
		return rt.Collect(e.WhenExhaling().Iterator(), currentPermLocation)
	}
	whenInhalingLocations := func(e silver.Exp) []silver.Location {
		return rt.Collect(e.WhenInhaling().Iterator(), currentPermLocation)
	}

	methodPermCache := rt.NewMutMap[string, *InsertionOrderedSet[silver.Location]]()
	permResources := InsertionOrderedSetObj_Empty[silver.Location]()
	if VerifierObj.Config().UnsafeWildcardOptimization().Apply() {
		if m, ok := member.(*silver.Method); ok && m.Body().IsDefined() {
			bodyResources := rt.Collect(m.Body().Get().Iterator(), func(n silver.Node) (*InsertionOrderedSet[silver.Location], bool) {
				if loc, ok := currentPermLocation(n); ok {
					return InsertionOrderedSetObj_Apply2(loc), true
				}
				if call, ok := n.(*silver.MethodCall); ok {
					name := call.MethodName()
					if methodPermCache.Contains(name) {
						return methodPermCache.Apply(name), true
					}
					calledMethod := program.FindMethod(name)
					preResources := rt.FlatMap(calledMethod.Pres(), whenExhalingLocations)
					postResources := rt.FlatMap(calledMethod.Posts(), whenInhalingLocations)
					all := InsertionOrderedSetObj_Apply4(rt.Concat(preResources, postResources))
					methodPermCache.Put(name, all)
					return all, true
				}
				return nil, false
			})
			preResources := rt.FlatMap(m.Pres(), whenInhalingLocations)
			postResources := rt.FlatMap(m.Posts(), whenExhalingLocations)
			permResources = InsertionOrderedSetObj_Apply4(rt.Concat(
				rt.FlatMap(bodyResources, func(ls *InsertionOrderedSet[silver.Location]) []silver.Location { return ls.Iterator() }),
				preResources,
				postResources))
		}
	}

	f := defaultMainVerifierStateDefaults()
	f.program = program
	f.currentBlock = rt.None[rt.Tuple2[string, int]]()
	f.functionData = functionData
	f.predicateData = predicateData
	f.qpFields = quantifiedFields
	f.qpPredicates = quantifiedPredicates
	f.qpMagicWands = quantifiedMagicWands
	f.permLocations = permResources
	f.predicateSnapMap = b.predSnapGenerator.SnapMap()
	f.predicateFormalVarMap = b.predSnapGenerator.FormalVarMap()
	f.currentMember = rt.Some(member)
	f.heapDependentTriggers = resourceTriggers
	f.moreCompleteExhale = mce
	f.moreCompleteExhaleQP = mceQP
	f.moreJoins = moreJoins
	return newStateFrom(f)
}

// createInitialState2 is the overload for CFGs; as upstream, its first argument is unused.
func (b *DefaultMainVerifierBase) createInitialState2(_ *silver.SilverCfg,
	program *silver.Program,
	functionData rt.Map[string, *FunctionData],
	predicateData rt.Map[string, *PredicateData]) *State { b.requireOrdinarySourceMain();
	quantifiedFields := InsertionOrderedSetObj_Apply4(program.Fields())
	quantifiedPredicates := InsertionOrderedSetObj_Apply4(program.Predicates())
	quantifiedMagicWands := InsertionOrderedSetObj_Apply[*MagicWandIdentifier]() // TODO: Implement support for quantified magic wands.

	f := defaultMainVerifierStateDefaults()
	f.program = program
	f.currentMember = rt.None[silver.Member]()
	f.currentBlock = rt.None[rt.Tuple2[string, int]]()
	f.functionData = functionData
	f.predicateData = predicateData
	f.qpFields = quantifiedFields
	f.qpPredicates = quantifiedPredicates
	f.qpMagicWands = quantifiedMagicWands
	f.predicateSnapMap = b.predSnapGenerator.SnapMap()
	f.predicateFormalVarMap = b.predSnapGenerator.FormalVarMap()
	f.moreCompleteExhale = rt.Equal(VerifierObj.Config().ExhaleMode(), MoreComplete)
	f.moreCompleteExhaleQP = rt.Equal(VerifierObj.Config().ExhaleModeQP(), MoreComplete)
	f.moreJoins = VerifierObj.Config().MoreJoins().Apply()
	return newStateFrom(f)
}

// defaultMainVerifierStateDefaults spells out the default arguments of State(...), which the two createInitialState
// overloads rely on. The parameters without a default (program, currentMember, currentBlock, predicateData,
// functionData) are left for the caller to set.
func defaultMainVerifierStateDefaults() StateFields {
	permissionScalingFactorExp := rt.None[silver.Exp]()
	if VerifierObj.Config().EnableDebugging().Apply() {
		permissionScalingFactorExp = rt.Some[silver.Exp](silver.NewFullPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos))
	}
	return StateFields{
		g:                            StoreObj.Apply(),
		h:                            HeapObj.Apply(),
		oldHeaps:                     rt.EmptyMap[string, Heap](),
		debugOldHeaps:                rt.EmptyMap[string, *HeapRecord](),
		temporaryHeapRecord:          rt.None[rt.Tuple4[string, HeapCause, PathConditionStack, rt.Map[string, *IntermediateHeapRecord]]](),
		parallelizeBranches:          false,
		recordVisited:                false,
		visited:                      nil,
		methodCfg:                    nil,
		invariantContexts:            nil,
		constrainableARPs:            InsertionOrderedSetObj_Empty[*Var](),
		quantifiedVariables:          nil,
		packagingWandSnapshots:       nil,
		retrying:                     false,
		underJoin:                    false,
		functionRecorder:             NoopFunctionRecorder,
		conservingSnapshotGeneration: false,
		recordPossibleTriggers:       false,
		possibleTriggers:             rt.EmptyMap[silver.Exp, Term](),
		triggerExp:                   false,
		partiallyConsumedHeap:        rt.None[Heap](),
		permissionScalingFactor:      FullPerm,
		permissionScalingFactorExp:   permissionScalingFactorExp,
		isEvalInOld:                  false,
		reserveHeaps:                 nil,
		reserveCfgs:                  nil,
		exhaleExt:                    false,
		isInPackage:                  false,
		ssCache:                      StateSsCache{},
		assertReadAccessOnly:         false,
		qpFields:                     InsertionOrderedSetObj_Empty[*silver.Field](),
		qpPredicates:                 InsertionOrderedSetObj_Empty[*silver.Predicate](),
		qpMagicWands:                 InsertionOrderedSetObj_Empty[*MagicWandIdentifier](),
		permLocations:                InsertionOrderedSetObj_Empty[silver.Location](),
		smCache:                      SnapshotMapCacheObj.Empty(),
		pmCache:                      StatePmCache{},
		smDomainNeeded:               false,
		qpTag:                        rt.None[int](),
		predicateSnapMap:             rt.EmptyMap[string, Sort](),
		predicateFormalVarMap:        rt.EmptyMap[string, []*Var](),
		retryLevel:                   0,
		heapDependentTriggers:        InsertionOrderedSetObj_Empty[any](),
		moreCompleteExhale:           false,
		moreCompleteExhaleQP:         false,
		moreJoins:                    JoinMode.Off(),
	}
}

func (b *DefaultMainVerifierBase) excludeMethod(method *silver.Method) bool { b.requireOrdinarySourceMain();
	return !defaultMainVerifierMatches(method.Name(), b.Config().IncludeMethods().Apply()) ||
		defaultMainVerifierMatches(method.Name(), b.Config().ExcludeMethods().Apply())
}

// defaultMainVerifierMatches is Java's String.matches: the regular expression has to match the entire string.
func defaultMainVerifierMatches(s string, regex string) bool {
	return regexp.MustCompile(`\A(?:` + regex + `)\z`).MatchString(s)
}

/* Prover preamble: Static preamble */

func (b *DefaultMainVerifierBase) emitStaticPreamble(sink ProverLike) { b.requireOrdinarySourceMain();
	config := b.Config()
	prover := b.self().Decider().Prover()

	sink.Comment(func() string { return "\n; " + prover.StaticPreamble() })
	b.preambleReader.EmitPreamble2(prover.StaticPreamble(), sink, true)

	if config.ProverRandomizeSeeds().Apply() {
		// config.proverRandomizeSeeds.name
		sink.Comment(func() string { return "\n; Randomise seeds [--proverRandomizeSeeds]" })
		options := rt.Map1(prover.RandomizeSeedsOptions(), func(key string) string {
			return fmt.Sprintf("(set-option :%s %d)", key, rand.IntN(10000))
		})

		b.preambleReader.EmitPreamble(options, sink, true)
	}

	proverConfigArgs := config.ProverConfigArgs().Apply().Entries()
	smt2ConfigOptions := rt.Map1(proverConfigArgs, func(kv rt.Tuple2[string, string]) string {
		return fmt.Sprintf("(set-option :%s %s)", kv.F1, kv.F2)
	})

	if len(smt2ConfigOptions) > 0 {
		// One can pass options to the prover. This allows to check whether they have been received.
		msg := fmt.Sprintf("Additional prover configuration options are '%s'",
			rt.MkString(rt.Map1(proverConfigArgs, func(kv rt.Tuple2[string, string]) string { return kv.F1 + " -> " + kv.F2 }), "", ", ", ""))
		b.self().Reporter().Report(silver.NewConfigurationConfirmation(msg))
		b.Logger().Info(msg)
		b.preambleReader.EmitPreamble(smt2ConfigOptions, sink, true)
	}

	sink.Comment(func() string { return "\n; /preamble.smt2" })
	b.preambleReader.EmitPreamble2("/preamble.smt2", sink, false)
}

/* Prover preamble: After program analysis */

func (b *DefaultMainVerifierBase) analyzeProgramAndEmitPreambleContributions(program *silver.Program, sink ProverLike) (rt.Map[string, *FunctionData], rt.Map[string, *PredicateData]) { b.requireOrdinarySourceMain();
	for _, component := range b.analysisOrder {
		component.Analyze(program)
	}
	predicateData := b.self().PredicateSupporter().Data()
	functionData := b.self().FunctionsSupporter().FunctionData()
	b.self().FunctionsSupporter().SetPredicateData(predicateData)

	sink.Comment(func() string { return strings.Repeat("/", 10) + " Sorts" })
	for _, component := range b.sortDeclarationOrder {
		component.DeclareSortsAfterAnalysis(sink)
	}

	sink.Comment(func() string { return strings.Repeat("/", 10) + " Sort wrappers" })
	b.emitSortWrappers([]Sort{Int, Bool, Ref, Perm}, sink)

	for _, component := range b.sortWrapperDeclarationOrder {
		b.emitSortWrappers(component.SortsAfterAnalysis(), sink)
	}

	backendTypes := rt.NewBuffer[*silver.BackendType]()
	silver.Node_Visit(program, func(n silver.Node) (bool, bool) {
		if t, ok := any(n).(*silver.BackendType); ok {
			backendTypes.Append(t)
			return true, true
		}
		return false, false
	})
	// Both the LinkedHashSet of backend types and its image under toSort are free of duplicates
	b.emitSortWrappers(rt.Distinct(rt.Map1(rt.Distinct(backendTypes.ToSeq()), func(t *silver.BackendType) Sort {
		return b.SymbolConverter().ToSort(t)
	})), sink)

	sink.Comment(func() string { return strings.Repeat("/", 10) + " Symbols" })
	for _, component := range b.symbolDeclarationOrder {
		component.DeclareSymbolsAfterAnalysis(sink)
	}

	sink.Comment(func() string { return strings.Repeat("/", 10) + " Uniqueness assumptions from domains" })
	b.domainsContributor.EmitUniquenessAssumptionsAfterAnalysis(sink)

	/* Note: The triggers of the axioms of snapshot functions (FVFs and PSFs) mention the
	 * corresponding sort wrappers. These axioms therefore need to be emitted after the sort
	 * wrappers have been declared.
	 */

	sink.Comment(func() string { return strings.Repeat("/", 10) + " Axioms" })
	for _, component := range b.axiomDeclarationOrder {
		component.EmitAxiomsAfterAnalysis(sink)
	}

	return functionData, predicateData
}

func (b *DefaultMainVerifierBase) emitSortWrappers(ss []Sort, sink ProverLike) { b.requireOrdinarySourceMain();
	if len(ss) > 0 {
		sink.Comment(func() string { return "Declaring additional sort wrappers" })

		for _, sort := range ss {
			toSnapWrapper := SortWrapperDeclObj.Apply(rt.T2[Sort, Sort](sort, Snap))
			fromSnapWrapper := SortWrapperDeclObj.Apply(rt.T2[Sort, Sort](Snap, sort))

			sink.Declare(toSnapWrapper)
			sink.Declare(fromSnapWrapper)

			sanitizedSortString := b.TermConverter().ConvertSanitized(sort)
			sortString := b.TermConverter().Convert2(sort)

			if strings.Contains(sanitizedSortString, "$T$") {
				// Ensure that sanitizedSortString does not contain the key which we substitute with sortString,
				// because otherwise, we can have $T$ -> ....$S$.... -> ....<sortString>...., which is not what we want.
				i := 0
				for strings.Contains(sanitizedSortString, fmt.Sprintf("$T$%d$", i)) {
					i++
				}

				b.preambleReader.EmitParametricPreamble("/sortwrappers.smt2",
					rt.MapOf(rt.T2("$T$", fmt.Sprintf("$T$%d$", i)),
						rt.T2("$S$", sanitizedSortString),
						rt.T2(fmt.Sprintf("$T$%d$", i), sortString)),
					sink)
			} else {
				b.preambleReader.EmitParametricPreamble("/sortwrappers.smt2",
					rt.MapOf(rt.T2("$S$", sanitizedSortString),
						rt.T2("$T$", sortString)),
					sink)
			}
		}
	}
}

func (b *DefaultMainVerifierBase) setErrorScope(results []VerificationResult, scope silver.Member) []VerificationResult { b.requireOrdinarySourceMain();
	for _, r := range results {
		if f, ok := r.(*Failure); ok {
			f.Message().SetScope(rt.Some(scope))
		}
	}
	return results
}

// extractAllVerificationResults: In case Silicon encounters an expected error (i.e. `ErrorMessage.isExpected`), Silicon continues (until at most
// config.numberOfErrorsToReport() have been encountered (per member)).
// This function combines the verification result with verification results stored in its `previous` field.
func (b *DefaultMainVerifierBase) extractAllVerificationResults(res VerificationResult) []VerificationResult { b.requireOrdinarySourceMain();
	return rt.Prepend(res, res.Previous())
}
