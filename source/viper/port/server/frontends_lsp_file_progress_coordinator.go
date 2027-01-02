// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/file/ProgressCoordinator.scala

package server

import (
	"fmt"

	"gobra-direct/viper/rt"
)

type ProgressCoordinator struct {
	coordinator       *ClientCoordinator
	nofPredicates     int
	nofFunctions      int
	nofMethods        int
	currentFunctions  int
	currentMethods    int
	currentPredicates int
}

func NewProgressCoordinator(coordinator *ClientCoordinator, nofPredicates int, nofFunctions int, nofMethods int) *ProgressCoordinator {
	return &ProgressCoordinator{coordinator: coordinator, nofPredicates: nofPredicates, nofFunctions: nofFunctions, nofMethods: nofMethods}
}
func (p *ProgressCoordinator) NofPredicates() int         { return p.nofPredicates }
func (p *ProgressCoordinator) NofFunctions() int          { return p.nofFunctions }
func (p *ProgressCoordinator) NofMethods() int            { return p.nofMethods }
func (p *ProgressCoordinator) CurrentFunctions() int      { return p.currentFunctions }
func (p *ProgressCoordinator) SetCurrentFunctions(v int)  { p.currentFunctions = v }
func (p *ProgressCoordinator) CurrentMethods() int        { return p.currentMethods }
func (p *ProgressCoordinator) SetCurrentMethods(v int)    { p.currentMethods = v }
func (p *ProgressCoordinator) CurrentPredicates() int     { return p.currentPredicates }
func (p *ProgressCoordinator) SetCurrentPredicates(v int) { p.currentPredicates = v }

func (p *ProgressCoordinator) UpdateProgress(output *BackendOutput) {
	rt.TryCatch(func() struct{} {
		switch output.Typ() {
		case BackendOutputType.MethodVerified():
			p.currentMethods += 1
		case BackendOutputType.FunctionVerified():
			p.currentFunctions += 1
		case BackendOutputType.PredicateVerified():
			p.currentPredicates += 1
		default:
			panic(rt.NewMatchError(output.Typ()))
		}
		return struct{}{}
	}, func(e error) (struct{}, bool) {
		p.coordinator.Logger().Debug(fmt.Sprintf("Error updating progress: %s", rt.Str(e)))
		return struct{}{}, true
	}, nil)
}

func (p *ProgressCoordinator) ToPercent() float64 {
	total := p.nofFunctions + p.nofMethods + p.nofPredicates
	current := p.currentFunctions + p.currentMethods + p.currentPredicates
	// Integer division, as in the source: only the result is widened to Double.
	return float64(100 * current / total)
}
