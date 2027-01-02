// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/verifier/BaseVerifier.scala

package silicon

import (
	"strings"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// BaseVerifier is abstract class BaseVerifier(val config: Config, val uniqueId: String)
// extends utils.NoOpStatefulComponent with Verifier with DefaultDeciderProvider.
/** `uniqueId` is expected to meet the following requirements:
  *   1. unique across all instances of BaseVerifier
  *   2. usable in directory or file names
  *   3. usable in prover symbol names
  */
type BaseVerifier interface {
	NoOpStatefulComponent
	Verifier
	DefaultDeciderProvider
	Is_BaseVerifier()
	Config() *Config
	SetSymbExLog(logger MemberSymbExLogger)
	DomainTranslator() *DefaultDomainsTranslator
}

// BaseVerifierBase holds the state and behaviour of the abstract class BaseVerifier. The main chain (the one holding
// rt.SelfHolder) is NoOpStatefulComponentBase; DefaultDeciderProviderBase has a SelfHolder of its own and is therefore a
// named field with delegating methods.
type BaseVerifierBase struct {
 sourceBase *sourceBaseVerifierOwner
	NoOpStatefulComponentBase
	VerifierBase
	deciderProvider DefaultDeciderProviderBase

	config   *Config
	uniqueId string

	logger            *logging.Logger
	currentSymbExLog  rt.Option[MemberSymbExLogger]
	counters          *rt.MutMap[any, *Counter]
	heapSupporter     HeapSupportRules
	stateFormatter    *DefaultStateFormatter
	symbolConverter   SymbolConverter
	termConverter     *TermToSMTLib2Converter
	domainTranslator  *DefaultDomainsTranslator
	identifierFactory *DefaultIdentifierFactory
	chunkFactory      ChunkFactory
	triggerGenerator  *TriggerGenerator
	axiomRewriter     *AxiomRewriter

	quantifierSupporter *DefaultQuantifierSupporter
	snapshotSupporter   SnapshotSupporter

	defaultStateConsolidator_           rt.Lazy[StateConsolidationRules]
	minimalStateConsolidator_           rt.Lazy[StateConsolidationRules]
	retryingStateConsolidator_          rt.Lazy[StateConsolidationRules]
	retryingFailOnlyStateConsolidator_  rt.Lazy[StateConsolidationRules]
	lastRetryStateConsolidator_         rt.Lazy[StateConsolidationRules]
	lastRetryFailOnlyStateConsolidator_ rt.Lazy[StateConsolidationRules]
	minimalRetryingStateConsolidator_   rt.Lazy[StateConsolidationRules]
	moreComplexExhaleStateConsolidator_ rt.Lazy[StateConsolidationRules]
	maskHeapStateConsolidator_          rt.Lazy[StateConsolidationRules]

	statefulSubcomponents []silver.StatefulComponent
}

// InitBaseVerifier is the constructor body. InitSelf has to be called before. As in Scala, the body calls the overridable
// member decider; a subclass overriding that member has to be able to answer it before calling this function.
func (b *BaseVerifierBase) InitBaseVerifier(config *Config, uniqueId string) { b.requireOrdinarySourceBase();
	self := b.Self().(BaseVerifier)
	b.InitVerifier(self)
	b.deciderProvider.InitDefaultDeciderProvider(self)

	b.config = config
	b.uniqueId = uniqueId

	// Instantiable Go structs of extended classes are called <class>Impl
	className := strings.TrimSuffix(rt.JavaClassName("viper.silicon.verifier", self), "Impl")
	b.logger = logging.Wrap(logging.GetLogger(className + "-" + uniqueId))

	b.currentSymbExLog = rt.None[MemberSymbExLogger]()

	b.counters = rt.NewMutMap[any, *Counter]()

	if config.MaskHeapMode().Apply() {
		b.heapSupporter = MaskHeapSupporter
	} else {
		b.heapSupporter = DefaultHeapSupporter
	}

	//  /*protected*/ val bookkeeper = new Bookkeeper(config, uniqueId)
	b.stateFormatter = NewDefaultStateFormatter()
	b.symbolConverter = NewDefaultSymbolConverter()
	b.termConverter = NewTermToSMTLib2Converter( /*bookkeeper*/ )
	b.domainTranslator = NewDefaultDomainsTranslator()
	b.identifierFactory = NewDefaultIdentifierFactory(uniqueId)
	b.chunkFactory = NewDefaultChunkFactory()
	b.triggerGenerator = NewTriggerGenerator()
	b.axiomRewriter = NewAxiomRewriter(NewCounter(0) /*, bookkeeper.logfiles(s"axiomRewriter")*/, b.triggerGenerator)
	b.quantifierSupporter = NewDefaultQuantifierSupporter(b.triggerGenerator)
	if config.MaskHeapMode().Apply() {
		b.snapshotSupporter = NewMaskHeapSnapshotSupporter(b.symbolConverter)
	} else {
		b.snapshotSupporter = NewDefaultSnapshotSupporter(b.symbolConverter)
	}

	b.statefulSubcomponents = []silver.StatefulComponent{
		//    bookkeeper,
		self.Decider().(AbstractDecider),
		b.termConverter,
		b.identifierFactory,
	}
}

func (*BaseVerifierBase) Is_BaseVerifier()           {}
func (*BaseVerifierBase) Is_VerifierComponent()      {}
func (*BaseVerifierBase) Is_DefaultDeciderProvider() {}

// Decider is the member of DefaultDeciderProvider, with the result type of its root declaration Verifier.decider.
func (b *BaseVerifierBase) Decider() Decider { b.requireSourceBaseIfMarked(); return b.deciderProvider.Decider() }

func (b *BaseVerifierBase) Config() *Config { b.requireSourceBaseIfMarked(); return b.config }

func (b *BaseVerifierBase) UniqueId() string { b.requireSourceBaseIfMarked(); return b.uniqueId }

func (b *BaseVerifierBase) Logger() *logging.Logger { b.requireSourceBaseIfMarked(); return b.logger }

func (b *BaseVerifierBase) SymbExLog() MemberSymbExLogger { b.requireOrdinarySourceBase();
	return b.currentSymbExLog.GetOrElse(func() MemberSymbExLogger { return NoopMemberSymbExLog })
}

// SetSymbExLog is the protected setter symbExLog_=.
func (b *BaseVerifierBase) SetSymbExLog(logger MemberSymbExLogger) { b.requireOrdinarySourceBase();
	b.currentSymbExLog = rt.Some(logger)
}

func (b *BaseVerifierBase) HeapSupporter() HeapSupportRules { if b.sourceBase!=nil{if !sourceBaseVerifierKnown(b)||b.sourceBase.heap!=b.heapSupporter{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source BaseVerifier heap supporter owner"})}}; return b.heapSupporter }

func (b *BaseVerifierBase) Counter(id any) *Counter { b.requireOrdinarySourceBase();
	return b.counters.GetOrElseUpdate(id, func() *Counter { return NewCounter(0) })
}

func (b *BaseVerifierBase) StateFormatter() StateFormatter              { b.requireSourceBaseIfMarked(); return b.stateFormatter }
func (b *BaseVerifierBase) SymbolConverter() SymbolConverter            { b.requireSourceBaseConstructionGetter("SymbolConverter"); return b.symbolConverter }
func (b *BaseVerifierBase) TermConverter() *TermToSMTLib2Converter      { b.requireSourceBaseIfMarked(); return b.termConverter }
func (b *BaseVerifierBase) DomainTranslator() *DefaultDomainsTranslator { b.requireSourceBaseIfMarked(); return b.domainTranslator }
func (b *BaseVerifierBase) IdentifierFactory() IdentifierFactory        { b.requireSourceBaseIfMarked(); return b.identifierFactory }
func (b *BaseVerifierBase) ChunkFactory() ChunkFactory                  { b.requireSourceBaseIfMarked(); return b.chunkFactory }
func (b *BaseVerifierBase) TriggerGenerator() *TriggerGenerator         { b.requireSourceBaseConstructionGetter("TriggerGenerator"); return b.triggerGenerator }
func (b *BaseVerifierBase) AxiomRewriter() *AxiomRewriter               { b.requireSourceBaseIfMarked(); return b.axiomRewriter }
func (b *BaseVerifierBase) QuantifierSupporter() QuantifierSupporter    { b.requireSourceBaseIfMarked(); return b.quantifierSupporter }
func (b *BaseVerifierBase) SnapshotSupporter() SnapshotSupporter        { b.requireSourceBaseIfMarked(); return b.snapshotSupporter }

func (b *BaseVerifierBase) defaultStateConsolidator() StateConsolidationRules { b.requireOrdinarySourceBase();
	return b.defaultStateConsolidator_.Get(func() StateConsolidationRules { return NewDefaultStateConsolidator(b.config) })
}

func (b *BaseVerifierBase) minimalStateConsolidator() StateConsolidationRules { b.requireOrdinarySourceBase();
	return b.minimalStateConsolidator_.Get(func() StateConsolidationRules { return NewMinimalStateConsolidator() })
}

func (b *BaseVerifierBase) retryingStateConsolidator() StateConsolidationRules { b.requireOrdinarySourceBase();
	return b.retryingStateConsolidator_.Get(func() StateConsolidationRules { return NewRetryingStateConsolidator(b.config) })
}

func (b *BaseVerifierBase) retryingFailOnlyStateConsolidator() StateConsolidationRules { b.requireOrdinarySourceBase();
	return b.retryingFailOnlyStateConsolidator_.Get(func() StateConsolidationRules { return NewRetryingFailOnlyStateConsolidator(b.config) })
}

func (b *BaseVerifierBase) lastRetryStateConsolidator() StateConsolidationRules { b.requireOrdinarySourceBase();
	return b.lastRetryStateConsolidator_.Get(func() StateConsolidationRules { return NewLastRetryStateConsolidator(b.config) })
}

func (b *BaseVerifierBase) lastRetryFailOnlyStateConsolidator() StateConsolidationRules { b.requireOrdinarySourceBase();
	return b.lastRetryFailOnlyStateConsolidator_.Get(func() StateConsolidationRules { return NewLastRetryFailOnlyStateConsolidator(b.config) })
}

func (b *BaseVerifierBase) minimalRetryingStateConsolidator() StateConsolidationRules { b.requireOrdinarySourceBase();
	return b.minimalRetryingStateConsolidator_.Get(func() StateConsolidationRules { return NewMinimalRetryingStateConsolidator(b.config) })
}

func (b *BaseVerifierBase) moreComplexExhaleStateConsolidator() StateConsolidationRules { b.requireOrdinarySourceBase();
	return b.moreComplexExhaleStateConsolidator_.Get(func() StateConsolidationRules { return NewMoreComplexExhaleStateConsolidator(b.config) })
}

func (b *BaseVerifierBase) maskHeapStateConsolidator() StateConsolidationRules { b.requireOrdinarySourceBase();
	return b.maskHeapStateConsolidator_.Get(func() StateConsolidationRules { return NewMaskHeapStateConsolidator() })
}

func (b *BaseVerifierBase) StateConsolidator(s *State) StateConsolidationRules { b.requireOrdinarySourceBase();
	var mode *rt.EnumValue
	if member, ok := s.CurrentMember().Unpack(); ok {
		mode = AnnotationSupporter.GetStateConsolidationMode(member, b.Self().(BaseVerifier).Reporter()).
			GetOrElse(func() *rt.EnumValue { return b.config.StateConsolidationMode().Apply() })
	} else {
		mode = b.config.StateConsolidationMode().Apply()
	}

	switch {
	case b.config.MaskHeapMode().Apply():
		return b.maskHeapStateConsolidator()
	case rt.Equal(mode, StateConsolidationMode.Minimal()):
		return b.minimalStateConsolidator()
	case rt.Equal(mode, StateConsolidationMode.Default()):
		return b.defaultStateConsolidator()
	case rt.Equal(mode, StateConsolidationMode.Retrying()):
		return b.retryingStateConsolidator()
	case rt.Equal(mode, StateConsolidationMode.MinimalRetrying()):
		return b.minimalRetryingStateConsolidator()
	case rt.Equal(mode, StateConsolidationMode.MoreCompleteExhale()):
		return b.moreComplexExhaleStateConsolidator()
	case rt.Equal(mode, StateConsolidationMode.LastRetry()):
		return b.lastRetryStateConsolidator()
	case rt.Equal(mode, StateConsolidationMode.RetryingFailOnly()):
		return b.retryingFailOnlyStateConsolidator()
	case rt.Equal(mode, StateConsolidationMode.LastRetryFailOnly()):
		return b.lastRetryFailOnlyStateConsolidator()
	}
	panic(rt.NewMatchError(mode))
}

/* Lifetime */

func (b *BaseVerifierBase) Start() {
 if b.sourceBase!=nil{if !sourceBaseVerifierLifecycle(b,"Start"){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected BaseVerifier lifecycle held"})};return}
	b.NoOpStatefulComponentBase.Start()
	for _, c := range b.statefulSubcomponents {
		c.Start()
	}
}

func (b *BaseVerifierBase) Reset() { b.requireOrdinarySourceBase();
	b.NoOpStatefulComponentBase.Reset()
	for _, c := range b.statefulSubcomponents {
		c.Reset()
	}
	b.ErrorsReportedSoFar().Set(0)
	b.counters.Clear()
}

func (b *BaseVerifierBase) Stop() {
 if b.sourceBase!=nil{if !sourceBaseVerifierLifecycle(b,"Stop"){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected BaseVerifier lifecycle held"})};return}
	b.NoOpStatefulComponentBase.Stop()
	for _, c := range b.statefulSubcomponents {
		c.Stop()
	}
}
