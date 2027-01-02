// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/frontend/ViperPAstProvider.scala

package silver

import (
	"gobra-direct/viper/deps/logging"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourceoption"
	"gobra-direct/viper/rt"
)

// ViperPAstProvider_Config is class Config(args: Seq[String]) extends SilFrontendConfig(args, "ViperPAstProviderConfig") { verify() }.
type ViperPAstProvider_Config struct {
	*SilFrontendConfigBase
}

func NewViperPAstProvider_Config(args []string) *ViperPAstProvider_Config {
	c := &ViperPAstProvider_Config{SilFrontendConfigBase: NewSilFrontendConfigBase(args, "ViperPAstProviderConfig")}
	c.InitSelf(c)
	c.Verify()
	return c
}

// PAstProvidingVerifier is class PAstProvidingVerifier(rep: Reporter) extends Verifier.
type PAstProvidingVerifier struct {
	config_ *ViperPAstProvider_Config
 sourceConfig *sourceSilFrontendConfig
	rep     Reporter
}

func NewPAstProvidingVerifier(rep Reporter) *PAstProvidingVerifier {
	return &PAstProvidingVerifier{rep: rep}
}

func (x *PAstProvidingVerifier) Config() *ViperPAstProvider_Config { return x.config_ }

func (*PAstProvidingVerifier) Is_Verifier()                            {}
func (*PAstProvidingVerifier) Name() string                            { return "Viper PAST Constructor" }
func (*PAstProvidingVerifier) Version() string                         { return "" }
func (*PAstProvidingVerifier) BuildVersion() string                    { return "" }
func (*PAstProvidingVerifier) Copyright() string                       { return "(c) Copyright ETH Zurich 2012 - 2023" }
func (x *PAstProvidingVerifier) Signature() string                     { return x.Name() }
func (*PAstProvidingVerifier) DebugInfo(info []rt.Tuple2[string, any]) {}
func (*PAstProvidingVerifier) Dependencies() []Dependency {
	return nil
}
func (*PAstProvidingVerifier) Start() {}
func (*PAstProvidingVerifier) Stop()  {}
func (*PAstProvidingVerifier) Verify(program *Program) VerificationResult {
	return Success
}
func (x *PAstProvidingVerifier) ParseCommandLine(args []string) {
	x.config_ = NewViperPAstProvider_Config(args)
}
func (x *PAstProvidingVerifier) Reporter() Reporter { return x.rep }

// ViperPAstProvider is class ViperPAstProvider(reporter, logger, disablePlugins) extends SilFrontend.
type ViperPAstProvider struct {
	SilFrontendBase
	disablePlugins   bool
	instance         *PAstProvidingVerifier
	noPluginsManager *SilverPluginManager
	phasesOverride   []*Phase
 sourcePhaseOverride sourcewriterlist.List[*Phase]
}

// NewViperPAstProvider is the constructor. A nil logger stands for the default argument
// ViperStdOutLogger("ViperPAstProvider", "INFO").get.
func NewViperPAstProvider(reporter Reporter, logger *logging.Logger, disablePlugins bool) *ViperPAstProvider {
	x := &ViperPAstProvider{}
	x.initViperPAstProvider(x, reporter, logger, disablePlugins)
	return x
}

// initViperPAstProvider constructs the base in place, using the most-derived frontend for virtual calls.
func (x *ViperPAstProvider) initViperPAstProvider(self SilFrontend, reporter Reporter, logger *logging.Logger, disablePlugins bool) {
 x.initViperPAstProviderMode(self,reporter,logger,disablePlugins,false)
}
func(x *ViperPAstProvider)initViperPAstProviderMode(self SilFrontend,reporter Reporter,logger *logging.Logger,disablePlugins,sourceMode bool,witness ...*sourcePluginReflection){
	x.disablePlugins = disablePlugins
	x.InitSelf(self)
	if logger == nil {
		logger = ViperStdOutLogger.Apply("ViperPAstProvider", "INFO").Get()
	}
	// constructor parameters are set before the initialisation of the traits, which uses the logger
	x.FrontendBase.logger = logger
	x.initSilFrontend(self,reporter,sourceMode,witness...)
	// All phases after semantic analysis omitted: override val phases = Seq(Parsing, SemanticAnalysis)
	if sourceMode{
        x.sourcePhaseOverride=sourcewriterlist.Literal(x.Parsing(),x.SemanticAnalysis())
        x.phasesOverride=x.sourcePhaseOverride.Values()
        x.noPluginsManager=sourceNewEmptyPluginManager(sourceoption.None[string](),reporter,x.Logger(),x.Config(),x.Fp())
    }else{
        x.phasesOverride = []*Phase{x.parsingPhase, x.semanticAnalysisPhase}
        x.noPluginsManager = SilverPluginManagerObj.Apply(rt.None[string](), reporter, x.Logger(), x.Config(), x.Fp())
    }
}

// Phases is the override val phases of ViperPAstProvider.
func (x *ViperPAstProvider) Phases() []*Phase {
	if x.phasesOverride != nil {
		return x.phasesOverride
	}
	return x.DefaultPhasesBase.Phases()
}

// Result is the override def result: VerificationResult.
func (x *ViperPAstProvider) Result() VerificationResult {
 if x.sourceState!=nil{return x.sourcePAstProviderResult()}
	if len(x.Errors_()) == 0 {
		if !(x.State().Id() >= DefaultStates.SemanticAnalysis().Id()) {
			panic(rt.NewIllegalArgumentException("requirement failed"))
		}
		return Success
	}
	return NewFailure(x.Errors_())
}

// CreateVerifier is the override def createVerifier(fullCmd: String): Verifier.
func (x *ViperPAstProvider) CreateVerifier(fullCmd string) Verifier {
	x.instance = NewPAstProvidingVerifier(x.Reporter())
	return x.instance
}

// ConfigureVerifier is the override def configureVerifier(args: Seq[String]): SilFrontendConfig.
func (x *ViperPAstProvider) ConfigureVerifier(args []string) SilFrontendConfig {
	x.instance.ParseCommandLine(args)
	return x.instance.Config()
}

// Reset3 is the override def reset(input: Path): Unit.
func (x *ViperPAstProvider) Reset3(input *rt.Path) {
 if x.sourceState!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ViperPAstProvider generic disk reset"})}
	x.SilFrontendBase.Reset3(input)
	if x.Config_() != nil {
		x.noPluginsManager = SilverPluginManagerObj.Apply(rt.None[string](), x.Reporter(), x.Logger(), x.Config(), x.Fp())
	}
}

// Plugins is the override def plugins: SilverPluginManager.
func (x *ViperPAstProvider) Plugins() *SilverPluginManager {
	if x.disablePlugins {
		return x.noPluginsManager
	}
	return x.SilFrontendBase.Plugins()
}

// DoParsing is the abstract member of DefaultFrontend.
func (x *ViperPAstProvider) DoParsing(input string) DefaultFrontend_Result {
	return x.SilFrontendBase.DoParsing(input)
}

// DoSemanticAnalysis is the abstract member of DefaultFrontend.
func (x *ViperPAstProvider) DoSemanticAnalysis(input any) DefaultFrontend_Result {
	return x.SilFrontendBase.DoSemanticAnalysis(rt.As[*PProgram](input))
}

// DoTranslation is the abstract member of DefaultFrontend.
func (x *ViperPAstProvider) DoTranslation(input any) DefaultFrontend_Result {
	return x.SilFrontendBase.DoTranslation(rt.As[*PProgram](input))
}

// DoConsistencyCheck is the abstract member of DefaultFrontend.
func (x *ViperPAstProvider) DoConsistencyCheck(input *Program) DefaultFrontend_Result {
	return x.SilFrontendBase.DoConsistencyCheck(input)
}

func (x *ViperPAstProvider) Reporter() Reporter               { return x.SilFrontendBase.Reporter() }
func (x *ViperPAstProvider) Logger() *logging.Logger          { return x.FrontendBase.Logger() }
func (x *ViperPAstProvider) DisablePlugins() bool             { return x.disablePlugins }
func (x *ViperPAstProvider) Instance() *PAstProvidingVerifier { return x.instance }
func (*ViperPAstProvider) Is_SilFrontend()                    {}
