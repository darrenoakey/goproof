// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2023 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/core/VerificationWorker.scala

package server

import "gobra-direct/viper/silver"

// VerificationWorker.scala: ViperEnvelope companion and case-class data.
type ViperEnvelope struct {m silver.Message}
func NewViperEnvelope(m silver.Message)*ViperEnvelope{return &ViperEnvelope{m}}
func (*ViperEnvelope) Is_Envelope(){}
func (e *ViperEnvelope) M()silver.Message{return e.m}
func (*ViperEnvelope) ProductPrefix()string{return "ViperEnvelope"}
func (e *ViperEnvelope) ProductElements()[]any{return []any{e.m}}

