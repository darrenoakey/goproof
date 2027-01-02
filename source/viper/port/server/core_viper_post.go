// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/core/ViperPost.scala

package server

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type ViperPost interface {
	Post[silver.Message]
	Is_ViperPost()
}

type ViperPostBase struct{}
func (ViperPostBase) Is_ViperPost() {}
func (ViperPostBase) Is_Post() {}
func (ViperPostBase) Unpack(e Envelope) silver.Message {
	switch m := e.(type) {
	case *ViperEnvelope:
		return m.M()
	default:
		panic(rt.NewMatchError(e))
	}
}
func (ViperPostBase) Pack(m silver.Message) Envelope { return NewViperEnvelope(m) }
