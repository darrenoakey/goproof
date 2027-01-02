// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/decider/Z3ProverStdIO.scala

package silicon

import (
	"strconv"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// Z3ProverStdIOObjT is the companion object viper.silicon.decider.Z3ProverStdIO.
type Z3ProverStdIOObjT struct{ _ byte;sourceModule *sourceStdIOProverModule }

var Z3ProverStdIOObj = &Z3ProverStdIOObjT{}

func (o *Z3ProverStdIOObjT) Name() string { sourceStdIOProverModuleNativeGuard(o.sourceModule); return "Z3" }

func (o *Z3ProverStdIOObjT) MinVersion() *Version { sourceStdIOProverModuleNativeGuard(o.sourceModule); return NewVersion("4.5.0") }

func (o *Z3ProverStdIOObjT) MaxVersion() rt.Option[*Version] { sourceStdIOProverModuleNativeGuard(o.sourceModule); return rt.None[*Version]() }

// Some(Version("4.5.0")) /* X.Y.Z if that is the *last supported* version */

func (o *Z3ProverStdIOObjT) ExeEnvironmentalVariable() string { sourceStdIOProverModuleNativeGuard(o.sourceModule); return "Z3_EXE" }

func (o *Z3ProverStdIOObjT) Dependencies() []*silver.DefaultDependency { sourceStdIOProverModuleNativeGuard(o.sourceModule);
	return []*silver.DefaultDependency{
		silver.NewDefaultDependency("Z3", Z3ProverStdIOObj.MinVersion().Version(), "https://github.com/Z3Prover/z3"),
	}
}

func (o *Z3ProverStdIOObjT) StaticPreamble() string { sourceStdIOProverModuleNativeGuard(o.sourceModule); return "/z3config.smt2" }

func (o *Z3ProverStdIOObjT) StartUpArgs() []string { sourceStdIOProverModuleNativeGuard(o.sourceModule); return []string{"-smt2", "-in"} }

func (o *Z3ProverStdIOObjT) RandomizeSeedsOptions() []string { sourceStdIOProverModuleNativeGuard(o.sourceModule);
	return []string{"sat.random_seed", "nlsat.seed", "fp.spacer.random_seed", "smt.random_seed", "sls.random_seed"}
}

type Z3ProverStdIO interface {
	ProverStdIO
	Is_Z3ProverStdIO()
}

// Z3ProverStdIOBase holds the state and the concrete members of the class Z3ProverStdIO.
type Z3ProverStdIOBase struct {
	ProverStdIOBase
	name                     string
	minVersion               *Version
	maxVersion               rt.Option[*Version]
	exeEnvironmentalVariable string
	dependencies             []*silver.DefaultDependency
	staticPreamble           string
	startUpArgs              []string
	randomizeSeedsOptions    []string
}

// InitZ3ProverStdIO is the constructor of the class Z3ProverStdIO.
func (b *Z3ProverStdIOBase) InitZ3ProverStdIO(uniqueId string, termConverter *TermToSMTLib2Converter, identifierFactory IdentifierFactory, reporter silver.Reporter) { b.requireOrdinaryStdIO();
 sourceStdIOProverModuleNativeGuard(Z3ProverStdIOObj.sourceModule)
	b.InitProverStdIO(uniqueId, termConverter, identifierFactory, reporter)
	b.name = Z3ProverStdIOObj.Name()
	b.minVersion = Z3ProverStdIOObj.MinVersion()
	b.maxVersion = Z3ProverStdIOObj.MaxVersion()
	b.exeEnvironmentalVariable = Z3ProverStdIOObj.ExeEnvironmentalVariable()
	b.dependencies = Z3ProverStdIOObj.Dependencies()
	b.staticPreamble = Z3ProverStdIOObj.StaticPreamble()
	b.startUpArgs = Z3ProverStdIOObj.StartUpArgs()
	b.randomizeSeedsOptions = Z3ProverStdIOObj.RandomizeSeedsOptions()
}

func (*Z3ProverStdIOBase) Is_Prover() {}

func (*Z3ProverStdIOBase) Is_Z3ProverStdIO() {}

func (b *Z3ProverStdIOBase) Name() string { b.requireOrdinaryStdIO(); return b.name }

func (b *Z3ProverStdIOBase) MinVersion() *Version { b.requireOrdinaryStdIO(); return b.minVersion }

func (b *Z3ProverStdIOBase) MaxVersion() rt.Option[*Version] { b.requireOrdinaryStdIO(); return b.maxVersion }

func (b *Z3ProverStdIOBase) ExeEnvironmentalVariable() string { b.requireOrdinaryStdIO(); return b.exeEnvironmentalVariable }

func (b *Z3ProverStdIOBase) Dependencies() []*silver.DefaultDependency { b.requireOrdinaryStdIO(); return b.dependencies }

func (b *Z3ProverStdIOBase) StaticPreamble() string { b.requireOrdinaryStdIO(); return b.staticPreamble }

func (b *Z3ProverStdIOBase) StartUpArgs() []string { b.requireOrdinaryStdIO(); return b.startUpArgs }

func (b *Z3ProverStdIOBase) RandomizeSeedsOptions() []string { b.requireOrdinaryStdIO(); return b.randomizeSeedsOptions }

func (b *Z3ProverStdIOBase) SetTimeout(timeout rt.Option[int]) { b.requireOrdinaryStdIO();
	effectiveTimeout := timeout.GetOrElse(func() int { return VerifierObj.Config().ProverTimeout() })

	/* [2015-07-27 Malte] Setting the timeout unnecessarily often seems to
	 * worsen performance, if only a bit. For the current test suite of
	 * 199 Silver files, the total verification time increased from 60s
	 * to 70s if 'set-option' is emitted every time.
	 */
	if b.LastTimeout() != effectiveTimeout {
		b.SetLastTimeout(effectiveTimeout)

		if !VerifierObj.Config().ProverEnableTimeBounds().Apply() {
			b.WriteLine("(set-option :rlimit " + itoaZ3(effectiveTimeout*VerifierObj.Config().Z3ResourcesPerMillisecond().Apply()) + ")")
		} else {
			b.WriteLine("(set-option :timeout " + itoaZ3(effectiveTimeout) + ")")
		}
		b.ReadSuccess()
	}
}

func (b *Z3ProverStdIOBase) GetProverPath() *rt.Path { b.requireOrdinaryStdIO();
	return rt.NewPath(VerifierObj.Config().Z3Exe())
}

func (b *Z3ProverStdIOBase) EmitSettings(contents []string) { b.requireOrdinaryStdIO();
	self := b.Self().(Z3ProverStdIO)
	self.Emit2(contents)
	if VerifierObj.Config().DisableNL().GetOrElse(func() bool { return false }) {
		self.Comment(func() string { return "We disable non-linear integer arithmetic" })
		b.WriteLine("(set-option :smt.arith.nl false)")
		b.ReadSuccess()
	}
}

type Z3ProverStdIOImpl struct {
	Z3ProverStdIOBase
}

func NewZ3ProverStdIO(uniqueId string, termConverter *TermToSMTLib2Converter, identifierFactory IdentifierFactory, reporter silver.Reporter) *Z3ProverStdIOImpl {
	x := &Z3ProverStdIOImpl{}
	x.InitSelf(x)
	x.InitZ3ProverStdIO(uniqueId, termConverter, identifierFactory, reporter)
	return x
}

// itoaZ3 renders an int as Scala's string interpolation does.
func itoaZ3(n int) string { return strconv.Itoa(n) }
