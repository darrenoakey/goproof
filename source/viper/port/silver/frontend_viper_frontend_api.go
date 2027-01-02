// Source: Silver src/main/scala/viper/silver/frontend/ViperFrontendAPI.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// ViperFrontendAPI can be mixed into SilFrontends to make them easily usable by actual Viper frontends
// that do not use Viper's parser, type checker, etc., but instead directly consistency-check and verify a
// Viper AST. Compared to working directly with an instance of Verifier, SilFrontend manages plugins
// automatically.
// To use it:
//   - create an instance f of a specific SilFrontend with ViperFrontendAPI mixed in
//   - call f.initialize(args), where args are the command line arguments without any file name.
//   - (potentially repeatedly) call f.verify(p), where p is the program to verify
//   - call f.stop() when done
//
// Plugin usage must be managed via command line arguments.
// Existing implementations are SiliconFrontendAPI and CarbonFrontendAPI
type ViperFrontendAPI interface {
	SilFrontend
	Is_ViperFrontendAPI()
	// initialized is the private var initialized.
	initialized() bool
	setInitialized(v bool)
	// DummyInputFilename is the val dummyInputFilename.
	DummyInputFilename() string
	// Initialize is def initialize(args: Seq[String]): Unit.
	Initialize(args []string)
	// SetStartingState is the protected def setStartingState().
	SetStartingState()
	// Verify is def verify(p: Program): VerificationResult.
	Verify(p *Program) VerificationResult
	// Stop is def stop(): Unit.
	Stop()
}

// ViperFrontendAPIMixin holds the state and behaviour of the trait ViperFrontendAPI.
type ViperFrontendAPIMixin struct {
	initializedFlag bool
}

func (m *ViperFrontendAPIMixin) Is_ViperFrontendAPI() {}

// initialized is the private var initialized.
func (m *ViperFrontendAPIMixin) initialized() bool { return m.initializedFlag }

// setInitialized sets the private var initialized.
func (m *ViperFrontendAPIMixin) setInitialized(v bool) { m.initializedFlag = v }

// DummyInputFilename is the val dummyInputFilename.
func (*ViperFrontendAPIMixin) DummyInputFilename() string {
	return "dummy-file-to-prevent-cli-parser-from-complaining-about-missing-file-name.silver"
}

// ViperFrontendAPI_Phases is the override val phases = Seq(ConsistencyCheck, Verification).
func ViperFrontendAPI_Phases(self ViperFrontendAPI) []*Phase {
	return []*Phase{self.ConsistencyCheck(), self.Verification()}
}

// ViperFrontendAPI_SetStartingState is the protected def setStartingState() = { _state = DefaultStates.ConsistencyCheck }.
func ViperFrontendAPI_SetStartingState(self ViperFrontendAPI) {
	self.SetState(DefaultStates.ConsistencyCheck())
}

// ViperFrontendAPI_Verify is def verify(p: Program): VerificationResult.
func ViperFrontendAPI_Verify(self ViperFrontendAPI, p *Program) VerificationResult {
	if !self.initialized() {
		panic(rt.NewIllegalStateException("Not initialized"))
	}
	self.SetStartingState()
	self.SetProgram_(p)
	self.RunAllPhases()
	return self.Result()
}

// ViperFrontendAPI_Initialize is def initialize(args: Seq[String]): Unit.
func ViperFrontendAPI_Initialize(self ViperFrontendAPI, args []string) {
	// create verifier
	// parse args on frontend, set on verifier
	v := self.CreateVerifier(joinWithSpace(args))
	self.SetVerifier(v)
	self.SetVerifier_(rt.Some(v))
	self.ParseCommandLine(append(append([]string{}, args...), "--ignoreFile", self.DummyInputFilename()))
	self.ResetPlugins()
	self.setInitialized(true)
}

// ViperFrontendAPI_Stop is def stop(): Unit.
func ViperFrontendAPI_Stop(self ViperFrontendAPI) {
	if !self.initialized() {
		panic(rt.NewIllegalStateException("Not initialized"))
	}
	if v, ok := self.Verifier_().Unpack(); ok {
		v.Stop()
	}
}

// MinimalViperFrontendAPI is the version of ViperFrontendAPI that skips the consistency check phase.
type MinimalViperFrontendAPI interface {
	ViperFrontendAPI
	Is_MinimalViperFrontendAPI()
}

// MinimalViperFrontendAPI_Phases is the override val phases = Seq(Verification).
func MinimalViperFrontendAPI_Phases(self MinimalViperFrontendAPI) []*Phase {
	return []*Phase{self.Verification()}
}

// MinimalViperFrontendAPI_SetStartingState is the override protected def setStartingState() = { _state = DefaultStates.ConsistencyCheck }.
func MinimalViperFrontendAPI_SetStartingState(self MinimalViperFrontendAPI) {
	self.SetState(DefaultStates.ConsistencyCheck())
}
