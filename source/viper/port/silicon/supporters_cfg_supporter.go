// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/CfgSupporter.scala

package silicon

import (
	"fmt"
	"reflect"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// CfgVerificationUnit is trait CfgVerificationUnit extends VerificationUnit[SilverCfg].
type CfgVerificationUnit interface {
	VerificationUnit[*silver.SilverCfg]
	Is_CfgVerificationUnit()
}

// DefaultCfgVerificationUnitProvider is trait DefaultCfgVerificationUnitProvider
// extends VerifierComponent { v: Verifier => }.
type DefaultCfgVerificationUnitProvider interface {
	VerifierComponent
	Is_DefaultCfgVerificationUnitProvider()
	Logger() *logging.Logger
	Decider() Decider
	CfgSupporter() *CfgSupporterT
}

// CfgSupporterT is the object cfgSupporter extends CfgVerificationUnit with StatefulComponent.
type CfgSupporterT struct {
 sourceCfg *sourceCfgSupporterOwner
	rt.SelfHolder
	verifier Verifier
	units_   []*silver.SilverCfg
}

func NewCfgSupporterT(v Verifier) *CfgSupporterT {
	x := &CfgSupporterT{verifier: v}
	x.InitSelf(x)
	return x
}

func (*CfgSupporterT) Is_CfgVerificationUnit() {}
func (*CfgSupporterT) Is_VerificationUnit()    {}
func (*CfgSupporterT) Is_StatefulComponent()   {}

func (x *CfgSupporterT) Analyze(program *silver.Program) { x.requireOrdinarySourceCfgSupporter();
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

func (x *CfgSupporterT) Units() []*silver.SilverCfg { x.requireOrdinarySourceCfgSupporter(); return x.units_ }

func (x *CfgSupporterT) Verify(sInit *State, cfg *silver.SilverCfg) []VerificationResult { x.requireOrdinarySourceCfgSupporter();
	v := x.verifier
	v.Logger().Debug("\n\n" + "----------" + " CFG " + "----------" + "\n")
	// Scala: "%s CFG %s".format("-" * 10, "-" * 10)
	v.Decider().Prover().Comment(func() string { return fmt.Sprintf("%s CFG %s", "----------", "----------") })

	//      SymbExLogger.insertMember(method, null, v.decider.pcs) TODO: Enable this.

	g := StoreObj.Apply()

	s := sInit.Copy(func(c *StateFields) {
		c.g = g
		c.h = v.HeapSupporter().GetEmptyHeap(sInit.Program(), v, true)
		c.oldHeaps = rt.EmptyMap[string, Heap]()
		c.methodCfg = cfg
	}) // TODO: ???

	if VerifierObj.Config().PrintMethodCFGs().Apply() {
		content := cfg.ToDot()
		f := rt.NewPath(fmt.Sprintf("%s/CFG%d.dot", VerifierObj.Config().TempDirectory().Apply(), systemIdentityHashCode(cfg)))
		ioToFile(content, f)
	}

	result := ExecutionFlowController.Locally(s, v, func(s3 *State, v3 Verifier) VerificationResult {
		return Executor.Exec(s3, cfg, v3, func(s4 *State, v4 Verifier) VerificationResult {
			return NewSuccess()
		})
	})

	return []VerificationResult{result}
}

/* Lifetime */

func (x *CfgSupporterT) Start() {}

func (x *CfgSupporterT) Reset() {
 if x.sourceCfg!=nil{if !sourceCfgSupporterReset(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected CfgSupporter reset held"})};return}
	x.units_ = []*silver.SilverCfg{}
}

func (x *CfgSupporterT) Stop() {}

// systemIdentityHashCode is System.identityHashCode for the CFG filename.
func systemIdentityHashCode(o any) int {
	p := reflect.ValueOf(o).Pointer()
	return int(int32(uint32(p)^uint32(uint64(p)>>32)) & 0x7fffffff)
}

// ioToFile is viper.silicon.common.io.toFile.
func ioToFile(content string, f *rt.Path) {
	IoPkg.ToFile(content, f)
}
