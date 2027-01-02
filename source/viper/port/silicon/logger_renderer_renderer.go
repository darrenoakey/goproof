// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/renderer/Renderer.scala

package silicon

// Renderer renders member logs into an output type T.
type Renderer[S, T any] interface {
	Is_Renderer()
	RenderMember(s S) T
	Render(memberList []S) T
}

