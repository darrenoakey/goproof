// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/frontend/ViperAstProvider.scala

package silver

import (
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)

// Config is class Config(args: Seq[String]) extends SilFrontendConfig(args, "ViperAstProviderConfig") { verify() }.
type Config struct {
	*SilFrontendConfigBase
}

func NewConfig(args []string) *Config {
	c := &Config{SilFrontendConfigBase: NewSilFrontendConfigBase(args, "ViperAstProviderConfig")}
	c.InitSelf(c)
	c.Verify()
	return c
}

// AstProvidingVerifier is class AstProvidingVerifier(rep: Reporter) extends Verifier.
type AstProvidingVerifier struct {
	config_ *Config
    sourceConfig *sourceSilFrontendConfig
	rep     Reporter
}

func NewAstProvidingVerifier(rep Reporter) *AstProvidingVerifier {
	return &AstProvidingVerifier{rep: rep}
}

func (x *AstProvidingVerifier) Config() *Config { return x.config_ }

func (*AstProvidingVerifier) Is_Verifier()                            {}
func (*AstProvidingVerifier) Name() string                            { return "Viper AST Constructor" }
func (*AstProvidingVerifier) Version() string                         { return "" }
func (*AstProvidingVerifier) BuildVersion() string                    { return "" }
func (*AstProvidingVerifier) Copyright() string                       { return "(c) Copyright ETH Zurich 2012 - 2020" }
func (x *AstProvidingVerifier) Signature() string                     { return x.Name() }
func (*AstProvidingVerifier) DebugInfo(info []rt.Tuple2[string, any]) {}
func (*AstProvidingVerifier) Dependencies() []Dependency {
	return nil
}
func (*AstProvidingVerifier) Start() {}
func (*AstProvidingVerifier) Stop()  {}
func (*AstProvidingVerifier) Verify(program *Program) VerificationResult {
	return Success
}
func (x *AstProvidingVerifier) ParseCommandLine(args []string) {
	x.config_ = NewConfig(args)
}
func (x *AstProvidingVerifier) Reporter() Reporter { return x.rep }

// ViperAstProvider is class ViperAstProvider(reporter, logger, disablePlugins) extends SilFrontend.
type ViperAstProvider struct {
	SilFrontendBase
	disablePlugins   bool
	instance         *AstProvidingVerifier
	noPluginsManager *SilverPluginManager
	phasesOverride   []*Phase
    sourcePhaseOverride sourcewriterlist.List[*Phase]
}

// NewViperAstProvider is the constructor. A nil logger stands for the default argument
// ViperStdOutLogger("ViperAstProvider", "INFO").get.
func NewViperAstProvider(reporter Reporter, logger *logging.Logger, disablePlugins bool) *ViperAstProvider {
	x := &ViperAstProvider{}
	x.initViperAstProvider(x, reporter, logger, disablePlugins)
	return x
}

// initViperAstProvider constructs the base in place, using the most-derived frontend for virtual calls.
func (x *ViperAstProvider) initViperAstProvider(self SilFrontend, reporter Reporter, logger *logging.Logger, disablePlugins bool) {
    x.initViperAstProviderMode(self,reporter,logger,disablePlugins,false)
}
// Source subclass initializes actual original frontend once in place,
// with most-derived Self, not replacing an already created parser.
func(x *ViperAstProvider)InitScopedSourceViperAstProvider(self SilFrontend,reporter Reporter,logger *logging.Logger,disablePlugins bool,witness ...*ScopedSourcePluginReflection){
    x.initViperAstProviderMode(self,reporter,logger,disablePlugins,true,witness...)
}
func(x *ViperAstProvider)initViperAstProviderMode(self SilFrontend,reporter Reporter,logger *logging.Logger,disablePlugins,sourceMode bool,witness ...*sourcePluginReflection){
	x.disablePlugins = disablePlugins
	x.InitSelf(self)
	if logger == nil {
		logger = ViperStdOutLogger.Apply("ViperAstProvider", "INFO").Get()
	}
	// constructor parameters are set before the initialisation of the traits, which uses the logger
	x.FrontendBase.logger = logger
    x.initSilFrontend(self,reporter,sourceMode,witness...)
	// Verification phase omitted
	// override val phases: Seq[Phase] = Seq(Parsing, SemanticAnalysis, Translation, ConsistencyCheck)
    if sourceMode{
        x.sourcePhaseOverride=sourcewriterlist.Literal(x.Parsing(),x.SemanticAnalysis(),x.Translation(),x.ConsistencyCheck())
        x.phasesOverride=x.sourcePhaseOverride.Values()
    }else{
        x.sourcePhaseOverride=sourcewriterlist.List[*Phase]{}
        x.phasesOverride = []*Phase{x.parsingPhase, x.semanticAnalysisPhase, x.translationPhase, x.consistencyCheckPhase}
    }
    if sourceMode{x.noPluginsManager=sourceNewEmptyPluginManager(sourceoption.None[string](),reporter,x.Logger(),x.Config(),x.Fp())}else{
	x.noPluginsManager = SilverPluginManagerObj.Apply(rt.None[string](), reporter, x.Logger(), x.Config(), x.Fp())
    }
}

// Phases is the override val phases of ViperAstProvider.
func (x *ViperAstProvider) Phases() []*Phase {
	if x.phasesOverride != nil {
		return x.phasesOverride
	}
	return x.DefaultPhasesBase.Phases()
}

// Result is the override def result: VerificationResult.
func (x *ViperAstProvider) Result() VerificationResult {
    if x.sourceState!=nil{return x.sourceAstProviderResult()}
	if len(x.Errors_()) == 0 && x.Program_().IsDefined() {
		if !(x.State().Id() >= DefaultStates.ConsistencyCheck().Id()) {
			panic(rt.NewIllegalArgumentException("requirement failed"))
		}
		return Success
	}
	return NewFailure(x.Errors_())
}

// Finish is the override def finish(): Unit.
func (x *ViperAstProvider) Finish() {
	switch r := x.Self().(SilFrontend).Result().(type) {
	case *SuccessT:
		x.Reporter().Report(NewAstConstructionSuccessMessage(Time(x.GetTime())))
	case *Failure:
		x.Reporter().Report(NewAstConstructionFailureMessage(Time(x.GetTime()), r))
	}
}

// CreateVerifier is the override def createVerifier(fullCmd: String): Verifier.
func (x *ViperAstProvider) CreateVerifier(fullCmd string) Verifier {
	x.instance = NewAstProvidingVerifier(x.Reporter())
	return x.instance
}

// ConfigureVerifier is the override def configureVerifier(args: Seq[String]): SilFrontendConfig.
func (x *ViperAstProvider) ConfigureVerifier(args []string) SilFrontendConfig {
	x.instance.ParseCommandLine(args)
	return x.instance.Config()
}

// Reset3 is the override def reset(input: Path): Unit.
func (x *ViperAstProvider) Reset3(input *rt.Path) {
	x.SilFrontendBase.Reset3(input)
	if x.Config_() != nil {
        if x.fp_!=nil&&x.fp_.sourceParserMode{x.noPluginsManager=sourceNewEmptyPluginManager(sourceoption.None[string](),x.Reporter(),x.Logger(),x.Config(),x.Fp())}else{
		x.noPluginsManager = SilverPluginManagerObj.Apply(rt.None[string](), x.Reporter(), x.Logger(), x.Config(), x.Fp())
        }
	}
}

// Plugins is the override def plugins: SilverPluginManager.
func (x *ViperAstProvider) Plugins() *SilverPluginManager {
	if x.disablePlugins {
		return x.noPluginsManager
	}
	return x.SilFrontendBase.Plugins()
}

// DoParsing is the abstract member of DefaultFrontend.
func (x *ViperAstProvider) DoParsing(input string) DefaultFrontend_Result {
	return x.SilFrontendBase.DoParsing(input)
}

// DoSemanticAnalysis is the abstract member of DefaultFrontend.
func (x *ViperAstProvider) DoSemanticAnalysis(input any) DefaultFrontend_Result {
	return x.SilFrontendBase.DoSemanticAnalysis(rt.As[*PProgram](input))
}

// DoTranslation is the abstract member of DefaultFrontend.
func (x *ViperAstProvider) DoTranslation(input any) DefaultFrontend_Result {
	return x.SilFrontendBase.DoTranslation(rt.As[*PProgram](input))
}

// DoConsistencyCheck is the abstract member of DefaultFrontend.
func (x *ViperAstProvider) DoConsistencyCheck(input *Program) DefaultFrontend_Result {
	return x.SilFrontendBase.DoConsistencyCheck(input)
}

func (x *ViperAstProvider) Reporter() Reporter              { return x.SilFrontendBase.Reporter() }
func (x *ViperAstProvider) Logger() *logging.Logger         { return x.FrontendBase.Logger() }
func (x *ViperAstProvider) DisablePlugins() bool            { return x.disablePlugins }
func (x *ViperAstProvider) Instance() *AstProvidingVerifier { return x.instance }
func (*ViperAstProvider) Is_SilFrontend()                   {}
