// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/verifier/Verifier.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// Verifier is an abstract class for verifiers of Viper programs.
//
// The lifetime of a verifier is as follows.  After the object has been created, `commandLineArgs` is called
// at most once to set the command line arguments.  Similarly for `debugInfo` which is also called
// at most once, either before or after `commandLineArgs`.
// Afterwards, one or more calls to `verify` follow.
//
// RFC: [Malte] If we made this an abstract class, then `commandLineArgs` and `debugInfo` could
//
//	be constructor arguments and we wouldn't have to impose a protocol on clients.
//
// RFC: [Malte] If we renamed method `verify` to something more generic, e.g., `handle`,
//
//	then this trait could be generalised from `Verifier` to `SilProgramHandler` or
//	`SilTool`.
//
// RFC: [Malte] In order to facilitate creating verifier instances by reflection, e.g.,
//
//	by a frontend that has an option such as "--backend viper.silicon.Silicon",
//	telling it to run the specified backend, we should prescribe a standard
//	constructor, e.g., Verifier().
type Verifier interface {
	LifetimeComponent
	Is_Verifier()

	// Name is the name of this verifier (all-lowercase, to be used to uniquely identify this verifier).
	Name() string

	// Version returns the version of the verifier. This should be the main version only, e.g., "1.0.1"
	// or "1.0.1-SNAPSHOT".
	Version() string

	// BuildVersion returns the version of the verifier, including any information that could help identifying
	// the build, e.g., the code revision. This version is intended to be used for debugging.
	BuildVersion() string

	// Copyright returns the copyright string of this verifier, e.g., "(c) 2013 Name"
	Copyright() string

	// Signature returns the signature of the verifier.
	Signature() string

	// DebugInfo sets some debug information from the calling part of the system.
	//
	// Key-value pairs of information that could help during debugging. For example,
	// the full command line that was used to (indirectly, for instance, via a translator) start the
	// verifier.
	DebugInfo(info []rt.Tuple2[string, any])

	// Dependencies returns the dependencies.  A dependency could be any library or stand-alone
	// tool that this verifier relies on, either directly or indirectly.  Typically only other
	// tools in the verification tool-chain are included here which can easily influence the
	// verification outcome.
	Dependencies() []Dependency

	// ParseCommandLine sets the command-line arguments to be used in this verifier.
	// Is expected to be called before `start`.
	ParseCommandLine(args []string)

	// Start starts the verifier. Afterwards, a series of calls to `verify` is expected,
	// finally followed by a call to `stop`.
	// Is expected to be preceded by a call to `parseCommandLine`.
	Start()

	// Verify verifies a given Viper program and returns a sequence of ''verification errors''.
	// Is expected to be preceded by a call to `start`.
	//
	// program: The program to be verified.
	// returns: The verification result.
	Verify(program *Program) VerificationResult

	// Stop stops the verifier. The behaviour of subsequent calls to `start` or `verify`
	// is unspecified.
	Stop()

	Reporter() Reporter
}

// Verifier_Signature returns the signature of the verifier: name and version.
func Verifier_Signature(self Verifier) string {
	return fmt.Sprintf("%s %s", self.Name(), self.Version())
}

// NoVerifier is an empty verifier that can be used as a placeholder for tests if the verification never actually gets called.
type NoVerifier struct {
	reporter Reporter
}

func NewNoVerifier() *NoVerifier {
	return &NoVerifier{reporter: NoopReporter}
}

func (*NoVerifier) Is_Verifier() {}

func (*NoVerifier) Name() string         { return "noverifier" }
func (*NoVerifier) Version() string      { return "0.0.0" }
func (*NoVerifier) BuildVersion() string { return "" }
func (*NoVerifier) Copyright() string    { return "" }
func (v *NoVerifier) Signature() string  { return Verifier_Signature(v) }
func (*NoVerifier) Dependencies() []Dependency {
	return nil
}
func (v *NoVerifier) Reporter() Reporter { return v.reporter }

func (*NoVerifier) DebugInfo(info []rt.Tuple2[string, any]) {}
func (*NoVerifier) ParseCommandLine(args []string)          {}

func (*NoVerifier) Start() {}

// Verify is not implemented and should never be called.
func (*NoVerifier) Verify(program *Program) VerificationResult {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

func (*NoVerifier) Stop() {}

// Dependency is a description of a dependency of a verifier.
type Dependency interface {
	Is_Dependency()
	// Name is the name of the dependency.
	Name() string
	// Version is the version of this dependency.
	Version() string
	// Location is the location of this dependency.  Typically a path.
	Location() string
}

// DefaultDependency is the default dependency.
type DefaultDependency struct {
 sourceDependency *sourceDefaultDependencyOwner
	name     string
	version  string
	location string
}

func NewDefaultDependency(name string, version string, location string) *DefaultDependency {
	return &DefaultDependency{name:name,version:version,location:location}
}

func (*DefaultDependency) Is_Dependency()     {}
func (d *DefaultDependency) Name() string     { if d.sourceDependency!=nil{d.requireSourceDependency()};return d.name }
func (d *DefaultDependency) Version() string  { if d.sourceDependency!=nil{d.requireSourceDependency()};return d.version }
func (d *DefaultDependency) Location() string { if d.sourceDependency!=nil{d.requireSourceDependency()};return d.location }
func (*DefaultDependency) ProductPrefix() string {
	return "DefaultDependency"
}
func (d *DefaultDependency) ProductElements() []any {
 if d.sourceDependency!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source DefaultDependency product held"})}
	return []any{d.name, d.version, d.location}
}
