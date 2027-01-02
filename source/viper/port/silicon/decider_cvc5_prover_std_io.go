// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Silicon src/main/scala/decider/CVC5ProverStdIO.scala

package silicon

import (
	"strconv"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// Cvc5ProverStdIOObjT is the companion object viper.silicon.decider.Cvc5ProverStdIO.
type Cvc5ProverStdIOObjT struct{ _ byte;sourceModule *sourceStdIOProverModule }

var Cvc5ProverStdIOObj = &Cvc5ProverStdIOObjT{}

func (o *Cvc5ProverStdIOObjT) Name() string { sourceStdIOProverModuleNativeGuard(o.sourceModule); return "cvc5" }

func (o *Cvc5ProverStdIOObjT) MinVersion() *Version { sourceStdIOProverModuleNativeGuard(o.sourceModule); return NewVersion("1.0.0") }

func (o *Cvc5ProverStdIOObjT) MaxVersion() rt.Option[*Version] { sourceStdIOProverModuleNativeGuard(o.sourceModule); return rt.None[*Version]() }

func (o *Cvc5ProverStdIOObjT) ExeEnvironmentalVariable() string { sourceStdIOProverModuleNativeGuard(o.sourceModule); return "CVC5_EXE" }

func (o *Cvc5ProverStdIOObjT) Dependencies() []*silver.DefaultDependency { sourceStdIOProverModuleNativeGuard(o.sourceModule);
	return []*silver.DefaultDependency{
		silver.NewDefaultDependency("cvc5", Cvc5ProverStdIOObj.MinVersion().Version(), "https://github.com/cvc5/cvc5"),
	}
}

func (o *Cvc5ProverStdIOObjT) StaticPreamble() string { sourceStdIOProverModuleNativeGuard(o.sourceModule); return "/cvc5config.smt2" }

func (o *Cvc5ProverStdIOObjT) StartUpArgs() []string { sourceStdIOProverModuleNativeGuard(o.sourceModule); return []string{"--lang=smt2.6"} }

func (o *Cvc5ProverStdIOObjT) RandomizeSeedsOptions() []string { sourceStdIOProverModuleNativeGuard(o.sourceModule);
	return []string{"seed", "sat-random-seed"}
}

// Cvc5ProverStdIO is the class viper.silicon.decider.Cvc5ProverStdIO.
type Cvc5ProverStdIO struct {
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

// InitCvc5ProverStdIO is the constructor body of the class Cvc5ProverStdIO.
func (b *Cvc5ProverStdIO) InitCvc5ProverStdIO(uniqueId string, termConverter *TermToSMTLib2Converter, identifierFactory IdentifierFactory, reporter silver.Reporter) {
 sourceStdIOProverModuleNativeGuard(Cvc5ProverStdIOObj.sourceModule)
	b.InitProverStdIO(uniqueId, termConverter, identifierFactory, reporter)
	b.name = Cvc5ProverStdIOObj.Name()
	b.minVersion = Cvc5ProverStdIOObj.MinVersion()
	b.maxVersion = Cvc5ProverStdIOObj.MaxVersion()
	b.exeEnvironmentalVariable = Cvc5ProverStdIOObj.ExeEnvironmentalVariable()
	b.dependencies = Cvc5ProverStdIOObj.Dependencies()
	b.staticPreamble = Cvc5ProverStdIOObj.StaticPreamble()
	b.startUpArgs = Cvc5ProverStdIOObj.StartUpArgs()
	b.randomizeSeedsOptions = Cvc5ProverStdIOObj.RandomizeSeedsOptions()
}

func (b *Cvc5ProverStdIO) Name() string { return b.name }

func (b *Cvc5ProverStdIO) MinVersion() *Version { return b.minVersion }

func (b *Cvc5ProverStdIO) MaxVersion() rt.Option[*Version] { return b.maxVersion }

func (b *Cvc5ProverStdIO) ExeEnvironmentalVariable() string { return b.exeEnvironmentalVariable }

func (b *Cvc5ProverStdIO) Dependencies() []*silver.DefaultDependency { return b.dependencies }

func (b *Cvc5ProverStdIO) StaticPreamble() string { return b.staticPreamble }

func (b *Cvc5ProverStdIO) StartUpArgs() []string { return b.startUpArgs }

func (b *Cvc5ProverStdIO) RandomizeSeedsOptions() []string { return b.randomizeSeedsOptions }

func (b *Cvc5ProverStdIO) SetTimeout(timeout rt.Option[int]) {
	effectiveTimeout := timeout.GetOrElse(func() int { return VerifierObj.Config().ProverTimeout() })

	if b.LastTimeout() != effectiveTimeout {
		b.SetLastTimeout(effectiveTimeout)

		if !VerifierObj.Config().ProverEnableTimeBounds().Apply() {
			b.WriteLine("(set-option :reproducible-resource-limit " + strconv.Itoa(effectiveTimeout*VerifierObj.Config().Cvc5ResourcesPerMillisecond().Apply()) + ")")
		} else {
			b.WriteLine("(set-option :tlimit-per " + strconv.Itoa(effectiveTimeout) + ")")
		}
		b.ReadSuccess()
	}
}

func (b *Cvc5ProverStdIO) GetProverPath() *rt.Path {
	return rt.NewPath(VerifierObj.Config().Cvc5Exe())
}

func (b *Cvc5ProverStdIO) EmitSettings(contents []string) {
	self := b.Self().(ProverStdIO)
	self.Emit2(contents)
}

func NewCvc5ProverStdIO(uniqueId string, termConverter *TermToSMTLib2Converter, identifierFactory IdentifierFactory, reporter silver.Reporter) *Cvc5ProverStdIO {
	x := &Cvc5ProverStdIO{}
	x.InitSelf(x)
	x.InitCvc5ProverStdIO(uniqueId, termConverter, identifierFactory, reporter)
	return x
}
